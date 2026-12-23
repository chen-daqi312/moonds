// Unit uf506b4edf5, module AgentRegistry (agentregistry/types.go).
#include "check.h"
#include "moonds/adk/agentregistry/types.h"

using namespace moonds::adk::agentregistry;

int main() {
  // Interface{URL, ProtocolBinding}
  Interface i{"https://a.example/rpc", "JSONRPC"};
  CHECK(i.URL == "https://a.example/rpc" && i.ProtocolBinding == "JSONRPC");
  // Protocol has zero or more interfaces
  Protocol p0{"A2A", "0.3", {}};
  Protocol p2{"A2A", "0.3", {i, i}};
  CHECK(p0.Interfaces.empty() && p2.Interfaces.size() == 2);
  // Skill Tags/Examples optional
  Skill s{"id", "n", "d", {}, {}};
  CHECK(s.Tags.empty() && s.Examples.empty());
  // Card.Content is raw JSON kept verbatim; A2A_AGENT_CARD marks an AgentCard
  Card c{"A2A_AGENT_CARD", "{ \"name\" : \"x\" }"};
  CHECK(c.IsA2AAgentCard() && c.Content == "{ \"name\" : \"x\" }");
  CHECK(!Card{"OTHER", "{}"}.IsA2AAgentCard());
  // NextPageToken "" -> last page; non-empty -> more pages
  ListAgentsResponse last{{}, ""}, more{{}, "t"};
  CHECK(!last.HasMore() && more.HasMore());
  CHECK(!ListMCPServersResponse{{}, ""}.HasMore() && ListEndpointsResponse{{}, "x"}.HasMore());
  // WithFilter("") no-op; non-empty sets
  CHECK(!listValues({WithFilter("")}).Has("filter"));
  CHECK(listValues({WithFilter("a=b")}).Get("filter") == "a=b");
  // WithPageSize(0) / negative no-op; positive sets
  CHECK(!listValues({WithPageSize(0)}).Has("pageSize"));
  CHECK(!listValues({WithPageSize(-3)}).Has("pageSize"));
  CHECK(listValues({WithPageSize(25)}).Get("pageSize") == "25");
  // WithPageToken("") no-op; non-empty sets
  CHECK(!listValues({WithPageToken("")}).Has("pageToken"));
  CHECK(listValues({WithPageToken("p2")}).Get("pageToken") == "p2");
  // listValues: in order, last wins, empty -> empty
  CHECK(listValues({}).empty());
  auto v = listValues({WithPageSize(5), WithFilter("x"), WithPageSize(9)});
  CHECK(v.Get("pageSize") == "9" && v.Get("filter") == "x" && v.size() == 2);
  // An empty later option does not erase an earlier value
  CHECK(listValues({WithFilter("x"), WithFilter("")}).Get("filter") == "x");
  CHECK(v.Encode() == "filter=x&pageSize=9");
  CHECK_EXIT("agentregistry_types");
}
