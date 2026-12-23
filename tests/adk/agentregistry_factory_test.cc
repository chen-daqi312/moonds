// Unit uf506b4edf5, module AgentRegistryFactory (agentregistry/factory.go).
#include "check.h"
#include "moonds/adk/agentregistry/factory.h"

using namespace moonds::adk;
using namespace moonds::adk::agentregistry;

namespace {
struct Recorder : RoundTripper {
  HttpRequest last;
  int calls = 0;
  Result<HttpResponse> RoundTrip(const HttpRequest& r) override {
    last = r;
    ++calls;
    return Result<HttpResponse>::Ok(HttpResponse{200, "ok"});
  }
};
}  // namespace

int main() {
  // addHeaders: empty no-op (stays nil), lazy init, add, overwrite, never remove
  egressConfig e;
  addHeaders(e, {});
  CHECK(!e.headers);
  addHeaders(e, {{"a", "1"}, {"b", "2"}});
  CHECK(e.headers && e.headers->size() == 2);
  addHeaders(e, {{"b", "3"}, {"c", "4"}});
  CHECK(e.headers->at("a") == "1" && e.headers->at("b") == "3" && e.headers->at("c") == "4");

  // WithA2AHTTPClient sets; WithA2AHeaders accumulate, later wins
  auto mine = std::make_shared<HttpClient>();
  auto a2a = applyEgress<A2AOption>({WithA2AHTTPClient(mine), WithA2AHeaders({{"x", "1"}}), WithA2AHeaders({{"x", "2"}, {"y", "3"}})});
  CHECK(a2a.httpClient == mine && a2a.headers->at("x") == "2" && a2a.headers->at("y") == "3");
  auto mcp = applyEgress<MCPOption>({WithMCPHeaders({{"k", "1"}}), WithMCPHeaders({{"k", "9"}})});
  CHECK(!mcp.httpClient && mcp.headers->at("k") == "9");

  // isGoogleAPI
  CHECK(isGoogleAPI("https://googleapis.com/v1"));
  CHECK(isGoogleAPI("https://aiplatform.googleapis.com:443/x"));
  CHECK(isGoogleAPI("https://user@us.agentregistry.googleapis.com"));
  CHECK(!isGoogleAPI("https://evilgoogleapis.com"));
  CHECK(!isGoogleAPI("https://googleapis.com.evil.net"));
  CHECK(!isGoogleAPI("https://example.com"));
  CHECK(!isGoogleAPI("not a url"));       // parse error
  CHECK(!isGoogleAPI("://googleapis.com"));
  CHECK(!isGoogleAPI("https://[::1"));

  // egressClient precedence
  auto auth = std::make_shared<HttpClient>();
  egressConfig none;
  egressConfig over;
  over.httpClient = mine;
  CHECK(egressClient(over, "https://x.googleapis.com", auth, true) == mine);       // 1. explicit
  CHECK(egressClient(none, "https://x.googleapis.com", auth, true) == auth);       // 2. google api
  CHECK(egressClient(none, "https://example.com", auth, true) == DefaultClient()); // 3. default
  // MCP default: ADC for googleapis, DefaultClient otherwise
  CHECK(mcpEgressClient({}, "https://x.googleapis.com", auth) == auth);
  CHECK(mcpEgressClient({}, "https://mcp.example", auth) == DefaultClient());
  // A2A is not auto-authenticated, even for googleapis
  CHECK(a2aEgressClient({}, "https://x.googleapis.com", auth) == DefaultClient());

  // clientWithHeaders: no headers -> same pointer; headers -> shallow copy,
  // wrapped transport; the shared base is not mutated
  auto rec = std::make_shared<Recorder>();
  auto base = std::make_shared<HttpClient>(HttpClient{rec});
  CHECK(clientWithHeaders(base, nullptr) == base);
  Header empty;
  CHECK(clientWithHeaders(base, &empty) == base);
  Header h{{"Authorization", "Bearer t"}};
  auto wrapped = clientWithHeaders(base, &h);
  CHECK(wrapped != base && base->Transport == rec);
  CHECK(std::dynamic_pointer_cast<headerRoundTripper>(wrapped->Transport) != nullptr);
  auto withHdr = egressClient(a2a, "https://example.com", auth, false);
  CHECK(withHdr != mine && mine->Transport == nullptr);

  // headerRoundTripper: adds headers, clones the request
  HttpRequest req{"GET", "https://e", {{"keep", "1"}}};
  auto r = wrapped->Do(req);
  CHECK(r.ok() && rec->calls == 1 && rec->last.Headers.at("Authorization") == "Bearer t" && rec->last.Headers.at("keep") == "1");
  CHECK(req.Headers.size() == 1);
  // nil base -> DefaultTransport
  headerRoundTripper nilBase(nullptr, h);
  CHECK(nilBase.Base() == DefaultTransport());
  CHECK(nilBase.RoundTrip(req).value().StatusCode == 501);
  RoundTripper* asIface = &nilBase;  // implements http.RoundTripper
  CHECK(asIface != nullptr);
  CHECK_EXIT("agentregistry_factory");
}
