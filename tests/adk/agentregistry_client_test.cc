// Unit uf506b4edf5, module AgentRegistryClient (agentregistry/client.go).
// One CHECK group per sentence of the semantics.
#include <map>
#include <string>
#include <vector>
#include "check.h"
#include "moonds/adk/agentregistry/client.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::agentregistry;

namespace {
struct Fake : Transport {
  std::map<std::string,std::string> bodies, errors;
  std::vector<std::string> reqs;
  Result<std::string> AuthenticatedGet(Context&,
      const std::string& path, const UrlValues& q) override {
    std::string k = path + "?" + q.Encode();
    reqs.push_back(k);
    if (errors.count(k)) return Result<std::string>::Fail(GoError{errors[k]});
    if (!bodies.count(k)) return Result<std::string>::Fail(GoError{"404 "+k});
    return Result<std::string>::Ok(bodies[k]);
  }
};
template <class T>
std::vector<std::string> Collect(const Seq2<T>& s, std::string* err, int stop=-1) {
  std::vector<std::string> names;
  s([&](const T* v, const Err& e){
    if (e){ *err=e->msg; CHECK(v == nullptr); return false; }
    names.push_back(v->Name);
    return stop<0 || (int)names.size()<stop;
  });
  return names;
}
}
int main() {
  Context ctx{};
  auto t = std::make_shared<Fake>();
  Client c(t, "projects/p/locations/l");
  const std::string P = "projects/p/locations/l";
  t->bodies[P+"/agents?pageSize=2"] =
    R"({"agents":[{"name":"a1","protocols":[{"type":"A2A","interfaces":[{"url":"u","protocolBinding":"JSONRPC"}]}],)"
    R"("skills":[{"id":"s","tags":["t"]}],"card":{"type":"A2A_AGENT_CARD","content":{"name":"x"}}},{"name":"a2"}],"nextPageToken":"n2"})";
  t->bodies[P+"/agents?pageSize=2&pageToken=n2"] = R"({"agents":[{"name":"a3"}]})";
  t->bodies[P+"/mcpServers?"] = R"({"mcpServers":[{"name":"m1","interfaces":[{"url":"mu"}]}]})";
  t->bodies[P+"/endpoints?"] = R"({"endpoints":[{"name":"e1"}],"nextPageToken":""})";
  t->bodies[P+"/agents/a1?"] = R"({"name":"a1","displayName":"A One","attributes":{"k":"v"}})";
  auto page = c.ListAgents(ctx,{WithPageSize(2)});
  CHECK(page.ok() && page.value()->Agents.size()==2 && page.value()->NextPageToken=="n2");
  const Agent& a1 = page.value()->Agents[0];
  CHECK(a1.Protocols.size()==1 && a1.Protocols[0].Interfaces[0].ProtocolBinding=="JSONRPC");
  CHECK(a1.Skills[0].Tags==std::vector<std::string>{"t"});
  CHECK(a1.AgentCard && a1.AgentCard->IsA2AAgentCard() && a1.AgentCard->Content==R"({"name":"x"})");
  CHECK(c.ListMCPServers(ctx).value()->MCPServers[0].Interfaces[0].URL=="mu");
  CHECK(c.ListEndpoints(ctx).value()->Endpoints[0].Name=="e1");
  auto g = c.GetAgent(ctx, P+"/agents/a1");
  CHECK(g.ok() && g.value()->DisplayName=="A One" && g.value()->Attributes.at("k")=="v");
  CHECK(!c.GetAgent(ctx, P+"/agents/none").ok());
  t->bodies[P+"/agents/bad?"] = "{not json";
  CHECK(!c.GetAgent(ctx, P+"/agents/bad").ok());
  CHECK(!c.GetMCPServer(ctx,"x").ok() && !c.GetEndpoint(ctx,"x").ok());
  t->reqs.clear();
  std::vector<ListOption> opts{WithPageSize(2)};
  std::string err;
  auto names = Collect(c.AllAgents(ctx,opts),&err);
  CHECK(names==(std::vector<std::string>{"a1","a2","a3"}) && err.empty());
  CHECK(t->reqs==(std::vector<std::string>{P+"/agents?pageSize=2",P+"/agents?pageSize=2&pageToken=n2"}));
  CHECK(opts.size()==1);
  t->reqs.clear();
  CHECK(Collect(c.AllEndpoints(ctx),&err)==std::vector<std::string>{"e1"} && t->reqs.size()==1);
  CHECK(Collect(c.AllMCPServers(ctx),&err)==std::vector<std::string>{"m1"});
  t->reqs.clear();
  CHECK(Collect(c.AllAgents(ctx,opts),&err,1)==std::vector<std::string>{"a1"} && t->reqs.size()==1);
  t->errors[P+"/agents?pageSize=2&pageToken=n2"]="boom";
  err.clear(); t->reqs.clear();
  names = Collect(c.AllAgents(ctx,opts),&err);
  CHECK(names.size()==2 && err=="boom" && t->reqs.size()==2);
  t->errors[P+"/agents?"]="down";
  err.clear();
  CHECK(Collect(c.AllAgents(ctx),&err).empty() && err=="down");
  CHECK_EXIT("agentregistry_client");
}
