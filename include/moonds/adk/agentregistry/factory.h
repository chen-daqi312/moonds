// Port of agentregistry/factory.go: options and egress-client selection for
// remote agents (A2A) and MCP toolsets built from registry entries.
#pragma once

#include <cctype>
#include <functional>
#include <map>
#include <memory>
#include <string>
#include <vector>

#include "moonds/adk/base.h"

namespace moonds {
namespace adk {
namespace agentregistry {

using Header = std::map<std::string, std::string>;

struct HttpRequest {
  std::string Method = "GET";
  std::string URL;
  Header Headers;
};
struct HttpResponse {
  int StatusCode = 0;
  std::string Body;
};

// http.RoundTripper
struct RoundTripper {
  virtual ~RoundTripper() = default;
  virtual Result<HttpResponse> RoundTrip(const HttpRequest& req) = 0;
};

// http.DefaultTransport: the process-wide base transport. This port does no
// network I/O by itself; it answers 501 so a missing transport is visible.
struct DefaultTransportImpl : RoundTripper {
  Result<HttpResponse> RoundTrip(const HttpRequest&) override {
    return Result<HttpResponse>::Ok(HttpResponse{501, ""});
  }
};
inline std::shared_ptr<RoundTripper> DefaultTransport() {
  static auto t = std::make_shared<DefaultTransportImpl>();
  return t;
}

// http.Client: a nil Transport means DefaultTransport.
struct HttpClient {
  std::shared_ptr<RoundTripper> Transport;
  Result<HttpResponse> Do(const HttpRequest& r) const {
    return (Transport ? Transport : DefaultTransport())->RoundTrip(r);
  }
};
inline std::shared_ptr<HttpClient> DefaultClient() {
  static auto c = std::make_shared<HttpClient>();
  return c;
}

// headerRoundTripper adds fixed headers to every request. A nil base is
// DefaultTransport. The request is cloned before mutation, so the caller's
// request is never changed.
class headerRoundTripper : public RoundTripper {
 public:
  headerRoundTripper(std::shared_ptr<RoundTripper> base, Header h)
      : base_(base ? std::move(base) : DefaultTransport()), h_(std::move(h)) {}
  Result<HttpResponse> RoundTrip(const HttpRequest& req) override {
    HttpRequest clone = req;
    for (const auto& kv : h_) clone.Headers[kv.first] = kv.second;
    return base_->RoundTrip(clone);
  }
  const std::shared_ptr<RoundTripper>& Base() const noexcept { return base_; }

 private:
  std::shared_ptr<RoundTripper> base_;
  Header h_;
};

// egressConfig{httpClient, headers}
struct egressConfig {
  std::shared_ptr<HttpClient> httpClient;
  std::unique_ptr<Header> headers;  // nil until first addHeaders
};

// addHeaders merges h into e.headers: new keys added, existing overwritten,
// none removed; empty h is a no-op (headers stay nil); nil headers are
// initialised lazily.
inline void addHeaders(egressConfig& e, const Header& h) {
  if (h.empty()) return;
  if (!e.headers) e.headers = std::make_unique<Header>();
  for (const auto& kv : h) (*e.headers)[kv.first] = kv.second;
}

using A2AOption = std::function<void(egressConfig&)>;
using MCPOption = std::function<void(egressConfig&)>;

// A2A egress is not auto-authenticated. Bound timeouts on the Transport, not
// via a client-wide timeout (that would truncate streaming responses).
inline A2AOption WithA2AHTTPClient(std::shared_ptr<HttpClient> c) {
  return [c](egressConfig& e) { e.httpClient = c; };
}
inline A2AOption WithA2AHeaders(Header h) {
  return [h](egressConfig& e) { addHeaders(e, h); };
}
inline MCPOption WithMCPHTTPClient(std::shared_ptr<HttpClient> c) {
  return [c](egressConfig& e) { e.httpClient = c; };
}
inline MCPOption WithMCPHeaders(Header h) {
  return [h](egressConfig& e) { addHeaders(e, h); };
}

template <class Opt>
egressConfig applyEgress(const std::vector<Opt>& opts) {
  egressConfig e;
  for (const auto& o : opts)
    if (o) o(e);
  return e;
}

// url.Parse + Hostname(): false on a parse error (no "scheme://", empty
// scheme, whitespace or control characters).
inline bool parseHost(const std::string& raw, std::string* host) {
  for (unsigned char ch : raw)
    if (ch <= 0x20 || ch == 0x7f) return false;
  auto sep = raw.find("://");
  if (sep == std::string::npos || sep == 0) return false;
  for (size_t i = 0; i < sep; ++i) {
    char ch = raw[i];
    bool ok = std::isalpha(static_cast<unsigned char>(ch)) ||
              (i > 0 && (std::isdigit(static_cast<unsigned char>(ch)) || ch == '+' || ch == '-' || ch == '.'));
    if (!ok) return false;
  }
  std::string rest = raw.substr(sep + 3);
  std::string auth = rest.substr(0, rest.find_first_of("/?#"));
  if (auto at = auth.rfind('@'); at != std::string::npos) auth = auth.substr(at + 1);
  if (!auth.empty() && auth[0] == '[') {
    auto close = auth.find(']');
    if (close == std::string::npos) return false;
    *host = auth.substr(1, close - 1);
    return true;
  }
  *host = auth.substr(0, auth.find(':'));
  return true;
}

// isGoogleAPI: host is googleapis.com or *.googleapis.com.
inline bool isGoogleAPI(const std::string& rawURL) {
  std::string host;
  if (!parseHost(rawURL, &host)) return false;
  static const std::string kSuffix = ".googleapis.com";
  if (host == "googleapis.com") return true;
  return host.size() > kSuffix.size() && host.compare(host.size() - kSuffix.size(), kSuffix.size(), kSuffix) == 0;
}

// clientWithHeaders: no headers -> base itself (no copy); else a shallow copy
// whose Transport is wrapped by headerRoundTripper. base is never mutated.
inline std::shared_ptr<HttpClient> clientWithHeaders(const std::shared_ptr<HttpClient>& base, const Header* h) {
  if (!h || h->empty()) return base;
  auto copy = std::make_shared<HttpClient>(*base);
  copy->Transport = std::make_shared<headerRoundTripper>(base->Transport, *h);
  return copy;
}

// egressClient precedence: explicit override; else, when the endpoint may be
// auto-authenticated and is a Google API, the registry's authenticated
// client; else http.DefaultClient. Static headers are layered on a copy.
inline std::shared_ptr<HttpClient> egressClient(const egressConfig& ec, const std::string& endpoint,
                                                const std::shared_ptr<HttpClient>& registryAuth, bool autoAuth) {
  std::shared_ptr<HttpClient> base;
  if (ec.httpClient)
    base = ec.httpClient;
  else if (autoAuth && registryAuth && isGoogleAPI(endpoint))
    base = registryAuth;
  else
    base = DefaultClient();
  return clientWithHeaders(base, ec.headers.get());
}

// A2A: never auto-authenticated.
inline std::shared_ptr<HttpClient> a2aEgressClient(const std::vector<A2AOption>& opts, const std::string& endpoint,
                                                   const std::shared_ptr<HttpClient>& registryAuth) {
  return egressClient(applyEgress(opts), endpoint, registryAuth, /*autoAuth=*/false);
}
// MCP: ADC (registry-authenticated) client for *.googleapis.com by default.
inline std::shared_ptr<HttpClient> mcpEgressClient(const std::vector<MCPOption>& opts, const std::string& endpoint,
                                                   const std::shared_ptr<HttpClient>& registryAuth) {
  return egressClient(applyEgress(opts), endpoint, registryAuth, /*autoAuth=*/true);
}

}  // namespace agentregistry
}  // namespace adk
}  // namespace moonds
