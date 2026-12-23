// Port of agentregistry/client.go: discovery of agents, MCP servers and
// model endpoints. getResource performs authenticated GET + JSON decode;
// pages is the auto-paging iterator used by AllAgents/AllMCPServers/AllEndpoints.
#pragma once

#include <functional>
#include <map>
#include <memory>
#include <string>
#include <vector>

#include "moonds/adk/agentregistry/types.h"
#include "moonds/adk/base.h"
#include "moonds/jsonschema/json.h"

namespace moonds {
namespace adk {
namespace agentregistry {

using Json = jsonschema::Value;

// Authenticated GET transport (injected for testing).
struct Transport {
  virtual ~Transport() = default;
  virtual Result<std::string> AuthenticatedGet(Context& ctx,
      const std::string& path, const UrlValues& query) = 0;
};

// ---- minimal JSON decode helpers ----
namespace detail {
inline std::string Str(const Json& o, const char* k) {
  const Json* v = o.find(k);
  return (v && v->is_string()) ? v->as_string() : std::string();
}
inline std::vector<std::string> Strs(const Json& o, const char* k) {
  std::vector<std::string> out;
  if (const Json* v = o.find(k); v && v->is_array())
    for (const auto& e : v->as_array())
      if (e.is_string()) out.push_back(e.as_string());
  return out;
}
template <class T, class F>
std::vector<T> Arr(const Json& o, const char* k, F f) {
  std::vector<T> out;
  if (const Json* v = o.find(k); v && v->is_array())
    for (const auto& e : v->as_array())
      if (e.is_object()) out.push_back(f(e));
  return out;
}
}  // namespace detail

inline Interface DecodeInterface(const Json& o) {
  return {detail::Str(o,"url"), detail::Str(o,"protocolBinding")};
}
inline Protocol DecodeProtocol(const Json& o) {
  return {detail::Str(o,"type"), detail::Str(o,"protocolVersion"),
          detail::Arr<Interface>(o,"interfaces", DecodeInterface)};
}
inline Skill DecodeSkill(const Json& o) {
  return {detail::Str(o,"id"), detail::Str(o,"name"), detail::Str(o,"description"),
          detail::Strs(o,"tags"), detail::Strs(o,"examples")};
}
inline Agent DecodeAgent(const Json& o) {
  Agent a;
  a.Name = detail::Str(o,"name");  a.DisplayName = detail::Str(o,"displayName");
  a.Description = detail::Str(o,"description"); a.Version = detail::Str(o,"version");
  a.Protocols  = detail::Arr<Protocol>(o,"protocols", DecodeProtocol);
  a.Skills     = detail::Arr<Skill>(o,"skills", DecodeSkill);
  a.UpdateTime = detail::Str(o,"updateTime");
  if (const Json* at = o.find("attributes"); at && at->is_object())
    for (const auto& kv : at->as_object())
      if (kv.second.is_string()) a.Attributes[kv.first] = kv.second.as_string();
  if (const Json* c = o.find("card"); c && c->is_object()) {
    a.AgentCard = std::make_shared<Card>();
    a.AgentCard->Type = detail::Str(*c,"type");
    if (const Json* content = c->find("content")) a.AgentCard->Content = content->dump();
  }
  return a;
}
inline MCPServer DecodeMCPServer(const Json& o) {
  return {detail::Str(o,"name"), detail::Str(o,"displayName"), detail::Str(o,"description"),
          detail::Arr<Interface>(o,"interfaces", DecodeInterface)};
}
inline Endpoint DecodeEndpoint(const Json& o) {
  return {detail::Str(o,"name"), detail::Str(o,"displayName"), detail::Str(o,"description"),
          detail::Arr<Interface>(o,"interfaces", DecodeInterface)};
}

template <class T> struct Decoder;
template <> struct Decoder<Agent> { static Agent Decode(const Json& o) { return DecodeAgent(o); } };
template <> struct Decoder<MCPServer> { static MCPServer Decode(const Json& o) { return DecodeMCPServer(o); } };
template <> struct Decoder<Endpoint> { static Endpoint Decode(const Json& o) { return DecodeEndpoint(o); } };
template <> struct Decoder<ListAgentsResponse> {
  static ListAgentsResponse Decode(const Json& o) {
    return {detail::Arr<Agent>(o,"agents",DecodeAgent), detail::Str(o,"nextPageToken")};
  }
};
template <> struct Decoder<ListMCPServersResponse> {
  static ListMCPServersResponse Decode(const Json& o) {
    return {detail::Arr<MCPServer>(o,"mcpServers",DecodeMCPServer), detail::Str(o,"nextPageToken")};
  }
};
template <> struct Decoder<ListEndpointsResponse> {
  static ListEndpointsResponse Decode(const Json& o) {
    return {detail::Arr<Endpoint>(o,"endpoints",DecodeEndpoint), detail::Str(o,"nextPageToken")};
  }
};

// iter.Seq2[*T, error]
template <class T>
using Yield2 = std::function<bool(const T*, const Err&)>;
template <class T>
using Seq2 = std::function<void(const Yield2<T>&)>;

class Client {
 public:
  Client(std::shared_ptr<Transport> t, std::string parent)
      : t_(std::move(t)), parent_(std::move(parent)) {}

  // getResource[T]: authenticated GET -> JSON decode into new T;
  // on any failure returns (nil, err) only.
  template <class T>
  Result<std::shared_ptr<T>> getResource(Context& ctx,
      const std::string& path, const UrlValues& q) const {
    auto body = t_->AuthenticatedGet(ctx, path, q);
    if (!body.ok()) return Result<std::shared_ptr<T>>::Fail(*body.error());
    Json doc;
    if (auto e = jsonschema::Parse(body.value(), &doc))
      return Result<std::shared_ptr<T>>::Fail(GoError{"decode "+path+": "+e.message});
    if (!doc.is_object())
      return Result<std::shared_ptr<T>>::Fail(GoError{"decode "+path+": not an object"});
    return Result<std::shared_ptr<T>>::Ok(
        std::make_shared<T>(Decoder<T>::Decode(doc)));
  }

  // ListAgents / ListMCPServers / ListEndpoints: one page each.
  Result<std::shared_ptr<ListAgentsResponse>> ListAgents(
      Context& ctx, const std::vector<ListOption>& opts = {}) const {
    return getResource<ListAgentsResponse>(ctx, parent_+"/agents", listValues(opts));
  }
  Result<std::shared_ptr<ListMCPServersResponse>> ListMCPServers(
      Context& ctx, const std::vector<ListOption>& opts = {}) const {
    return getResource<ListMCPServersResponse>(ctx, parent_+"/mcpServers", listValues(opts));
  }
  Result<std::shared_ptr<ListEndpointsResponse>> ListEndpoints(
      Context& ctx, const std::vector<ListOption>& opts = {}) const {
    return getResource<ListEndpointsResponse>(ctx, parent_+"/endpoints", listValues(opts));
  }

  // GetAgent / GetMCPServer / GetEndpoint: single resource by full name.
  Result<std::shared_ptr<Agent>> GetAgent(Context& ctx,
      const std::string& name) const {
    return getResource<Agent>(ctx, name, {});
  }
  Result<std::shared_ptr<MCPServer>> GetMCPServer(Context& ctx,
      const std::string& name) const {
    return getResource<MCPServer>(ctx, name, {});
  }
  Result<std::shared_ptr<Endpoint>> GetEndpoint(Context& ctx,
      const std::string& name) const {
    return getResource<Endpoint>(ctx, name, {});
  }

  // pages[T]: first page carries no token; subsequent pages clone opts and
  // append WithPageToken(next) — the caller's slice is never mutated.
  // A fetch error yields (nil, err) and stops; empty next token ends the loop;
  // consumer returning false stops at once.
  template <class T>
  static Seq2<T> pages(Context& ctx, std::vector<ListOption> opts,
      std::function<Result<ListPage<T>>(Context&,
          const std::vector<ListOption>&)> fetch) {
    Context* c = &ctx;
    return [c, opts=std::move(opts), fetch=std::move(fetch)](
        const Yield2<T>& yield) {
      std::string token;
      for (;;) {
        std::vector<ListOption> o = opts;          // clone — never mutate caller
        if (!token.empty()) o.push_back(WithPageToken(token));
        auto page = fetch(*c, o);
        if (!page.ok()) { yield(nullptr, page.error()); return; }
        for (const auto& item : page.value().Items)
          if (!yield(&item, std::nullopt)) return;
        token = page.value().NextPageToken;
        if (token.empty()) return;
      }
    };
  }

  // AllAgents / AllMCPServers / AllEndpoints: auto-paging iterators.
  Seq2<Agent> AllAgents(Context& ctx,
      std::vector<ListOption> opts = {}) const {
    return pages<Agent>(ctx, std::move(opts),
      [this](Context& c, const std::vector<ListOption>& o) {
        auto r = ListAgents(c, o);
        return r.ok()
          ? Result<ListPage<Agent>>::Ok(
              {r.value()->Agents, r.value()->NextPageToken})
          : Result<ListPage<Agent>>::Fail(*r.error());
      });
  }
  Seq2<MCPServer> AllMCPServers(Context& ctx,
      std::vector<ListOption> opts = {}) const {
    return pages<MCPServer>(ctx, std::move(opts),
      [this](Context& c, const std::vector<ListOption>& o) {
        auto r = ListMCPServers(c, o);
        return r.ok()
          ? Result<ListPage<MCPServer>>::Ok(
              {r.value()->MCPServers, r.value()->NextPageToken})
          : Result<ListPage<MCPServer>>::Fail(*r.error());
      });
  }
  Seq2<Endpoint> AllEndpoints(Context& ctx,
      std::vector<ListOption> opts = {}) const {
    return pages<Endpoint>(ctx, std::move(opts),
      [this](Context& c, const std::vector<ListOption>& o) {
        auto r = ListEndpoints(c, o);
        return r.ok()
          ? Result<ListPage<Endpoint>>::Ok(
              {r.value()->Endpoints, r.value()->NextPageToken})
          : Result<ListPage<Endpoint>>::Fail(*r.error());
      });
  }

  const std::string& Parent() const noexcept { return parent_; }

 private:
  std::shared_ptr<Transport> t_;
  std::string parent_;
};

}  // namespace agentregistry
}  // namespace adk
}  // namespace moonds
