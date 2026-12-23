// Unit uf506b4edf5, module AgentRegistryResolve (agentregistry/resolve.go).
#include "check.h"
#include "moonds/adk/agentregistry/resolve.h"

using namespace moonds::adk::agentregistry;

int main() {
  // cleanName: non-identifier -> '_'
  CHECK(cleanName("a-b.c") == "a_b_c");
  // runs collapse
  CHECK(cleanName("a  --  b") == "a_b");
  CHECK(cleanName("a__b") == "a_b");
  // trim
  CHECK(cleanName("__x__") == "x");
  CHECK(cleanName("  my agent! ") == "my_agent");
  // leading digit prefixed (after trim, never starts with '_' before step 4)
  CHECK(cleanName("1st agent") == "_1st_agent");
  CHECK(cleanName("-9") == "_9");
  // empty in, empty out; all-separators -> empty
  CHECK(cleanName("").empty() && cleanName("---").empty());
  CHECK(cleanName("Ünï") == "n");

  Interface jr{"https://j", "JSONRPC"}, gr{"https://g", "GRPC"}, emptyUrl{"", "JSONRPC"};
  std::vector<Protocol> ps{{"MCP", "", {gr}}, {"A2A", "0.3", {emptyUrl, jr}}};
  // empty filters: first interface with a URL
  auto r = connectionURI(ps, {}, "", "");
  CHECK(r.OK && r.URL == "https://g" && r.ProtocolType == "MCP" && r.Binding == "GRPC");
  // protocolType filter
  r = connectionURI(ps, {}, "A2A", "");
  CHECK(r.OK && r.URL == "https://j" && r.ProtocolType == "A2A");
  // transport filter; empty URL skipped
  r = connectionURI(ps, {}, "", "JSONRPC");
  CHECK(r.OK && r.URL == "https://j");
  // top-level ifaces appended as a trailing type-less protocol
  Interface top{"https://top", "HTTP_JSON"};
  r = connectionURI(ps, {top}, "", "HTTP_JSON");
  CHECK(r.OK && r.URL == "https://top" && r.ProtocolType.empty());
  r = connectionURI({}, {top}, "", "");
  CHECK(r.OK && r.URL == "https://top");
  // type filter excludes the type-less top-level protocol
  CHECK(!connectionURI({}, {top}, "A2A", "").OK);
  // no match -> ("", "", "", false)
  r = connectionURI(ps, {}, "A2A", "GRPC");
  CHECK(!r.OK && r.URL.empty() && r.ProtocolType.empty() && r.Binding.empty());
  CHECK(!connectionURI({{"A2A", "", {emptyUrl}}}, {}, "", "").OK);

  // transportBinding
  CHECK(transportBinding("JSONRPC") == std::make_pair(TransportProtocolJSONRPC, true));
  CHECK(transportBinding("HTTP_JSON") == std::make_pair(TransportProtocolHTTPJSON, true));
  CHECK(transportBinding("GRPC") == std::make_pair(TransportProtocolGRPC, true));
  CHECK(transportBinding("jsonrpc") == std::make_pair(std::string(), false));
  CHECK(transportBinding("") == std::make_pair(std::string(), false));
  CHECK_EXIT("agentregistry_resolve");
}
