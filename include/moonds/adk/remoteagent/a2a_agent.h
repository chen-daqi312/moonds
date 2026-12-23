// Port of agent/remoteagent/v2/a2a_agent.go (part 1): agent-card source
// classification, interface-origin pinning and the callback contract.
#pragma once

#include <algorithm>
#include <cctype>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "moonds/a2a/a2a.h"
#include "moonds/adk/event.h"
#include "moonds/adk/remoteagent/client.h"

namespace moonds {
namespace adk {
namespace remoteagent {

// ErrUnsupportedCardSource: permanent, the same source never resolves.
inline const GoError ErrUnsupportedCardSource{"unsupported agent card source"};
// ErrUntrustedCardInterface: an interface of the card failed origin pinning.
inline const GoError ErrUntrustedCardInterface{"untrusted agent card interface"};

enum class CardSourceKind { LocalFile, Remote };

// classifyCardSource: no "://" → local file; http/https → remote; any other
// scheme → ErrUnsupportedCardSource.
inline Result<CardSourceKind> ClassifyCardSource(const std::string& source) {
  auto pos = source.find("://");
  if (pos == std::string::npos) return Result<CardSourceKind>::Ok(CardSourceKind::LocalFile);
  std::string scheme = source.substr(0, pos);
  std::transform(scheme.begin(), scheme.end(), scheme.begin(), [](unsigned char c) { return std::tolower(c); });
  if (scheme == "http" || scheme == "https") return Result<CardSourceKind>::Ok(CardSourceKind::Remote);
  return Result<CardSourceKind>::Fail(GoError{ErrUnsupportedCardSource.msg + ": scheme \"" + scheme + "\""});
}

struct Origin {
  std::string Scheme;
  std::string Host;  // lower-cased
  std::string Port;  // the scheme default when absent
  bool operator==(const Origin& o) const { return Scheme == o.Scheme && Host == o.Host && Port == o.Port; }
  bool operator!=(const Origin& o) const { return !(*this == o); }
};

// urlOrigin: (lower(scheme), lower(host), port), with port 80 for http and
// 443 for https when the URL has none. Fails on a URL without scheme or host.
inline Result<Origin> UrlOrigin(const std::string& url) {
  auto pos = url.find("://");
  if (pos == std::string::npos || pos == 0) return Result<Origin>::Fail(GoError{"invalid URL \"" + url + "\""});
  Origin o;
  o.Scheme = url.substr(0, pos);
  std::string rest = url.substr(pos + 3);
  rest = rest.substr(0, rest.find_first_of("/?#"));
  auto at = rest.rfind('@');
  if (at != std::string::npos) rest = rest.substr(at + 1);
  std::string host = rest, port;
  if (!rest.empty() && rest[0] == '[') {
    auto close = rest.find(']');
    if (close == std::string::npos) return Result<Origin>::Fail(GoError{"invalid URL \"" + url + "\""});
    host = rest.substr(1, close - 1);
    if (close + 1 < rest.size() && rest[close + 1] == ':') port = rest.substr(close + 2);
  } else if (auto c = rest.rfind(':'); c != std::string::npos) {
    host = rest.substr(0, c);
    port = rest.substr(c + 1);
  }
  if (host.empty()) return Result<Origin>::Fail(GoError{"invalid URL \"" + url + "\": missing host"});
  auto lower = [](std::string s) {
    std::transform(s.begin(), s.end(), s.begin(), [](unsigned char ch) { return std::tolower(ch); });
    return s;
  };
  o.Scheme = lower(o.Scheme);
  o.Host = lower(host);
  if (port.empty()) port = o.Scheme == "https" ? "443" : o.Scheme == "http" ? "80" : "";
  o.Port = port;
  return Result<Origin>::Ok(o);
}

inline bool IsLoopbackHost(const std::string& host) {
  if (host == "localhost" || host == "::1") return true;
  return host.rfind("127.", 0) == 0;
}

// validateCardInterfaceOrigins: a card read from a local file is not checked.
// Otherwise every interface (the card URL and each additional interface) must
// be https or http on a loopback host, and share the origin of the CONFIGURED
// source (not of any URL the fetch was redirected to).
inline Err ValidateCardInterfaceOrigins(const a2a::AgentCard& card, const std::string& source) {
  auto kind = ClassifyCardSource(source);
  if (!kind.ok()) return kind.error();
  if (kind.value() == CardSourceKind::LocalFile) return std::nullopt;
  auto want = UrlOrigin(source);
  if (!want.ok()) return want.error();
  std::vector<std::string> urls;
  if (!card.URL.empty()) urls.push_back(card.URL);
  for (const auto& i : card.AdditionalInterfaces) urls.push_back(i.URL);
  for (const auto& u : urls) {
    auto got = UrlOrigin(u);
    if (!got.ok()) return GoError{ErrUntrustedCardInterface.msg + " \"" + u + "\": " + got.error()->msg};
    const Origin& o = got.value();
    if (!(o.Scheme == "https" || (o.Scheme == "http" && IsLoopbackHost(o.Host))))
      return GoError{ErrUntrustedCardInterface.msg + " \"" + u + "\": requires https or loopback http"};
    if (o != want.value())
      return GoError{ErrUntrustedCardInterface.msg + " \"" + u + "\": origin differs from card source \"" + source +
                     "\""};
  }
  return std::nullopt;
}

// The callback contract.
// BeforeA2ARequestCallback: a non-nil event or error skips the A2A call and
// is used as its result.
using BeforeA2ARequestCallback =
    std::function<std::pair<std::shared_ptr<Event>, Err>(Context&, a2a::MessageSendParams*)>;
// AfterA2ARequestCallback: called for every streamed event (resp, err); a
// non-nil event or error overrides it.
using AfterA2ARequestCallback = std::function<std::pair<std::shared_ptr<Event>, Err>(
    Context&, const a2a::MessageSendParams&, const std::shared_ptr<Event>&, const Err&)>;
// A2ARemoteTaskCleanupCallback: called when Run exits before the remote task
// reached a terminal event (e.g. to cancel it).
using A2ARemoteTaskCleanupCallback = std::function<void(Context&, A2AClient&, const std::string& taskID)>;

// Whether to call the cleanup callback when Run exits.
inline bool NeedsRemoteTaskCleanup(const std::string& taskID, bool hadTerminal) {
  return !taskID.empty() && !hadTerminal;
}

}  // namespace remoteagent
}  // namespace adk
}  // namespace moonds
