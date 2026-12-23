// Port of agentregistry/types.go: registry data types and list options.
#pragma once

#include <functional>
#include <map>
#include <memory>
#include <string>
#include <vector>

namespace moonds {
namespace adk {
namespace agentregistry {

// url.Values: key -> values. Set replaces every value of a key.
class UrlValues {
 public:
  void Set(const std::string& k, const std::string& v) { m_[k] = {v}; }
  std::string Get(const std::string& k) const {
    auto it = m_.find(k);
    return it == m_.end() || it->second.empty() ? std::string() : it->second.front();
  }
  bool Has(const std::string& k) const { return m_.count(k) != 0; }
  size_t size() const noexcept { return m_.size(); }
  bool empty() const noexcept { return m_.empty(); }
  // Encode: keys sorted, "k=v&k2=v2" (registry names need no escaping here
  // beyond what the caller passes).
  std::string Encode() const {
    std::string out;
    for (const auto& kv : m_)
      for (const auto& v : kv.second) {
        if (!out.empty()) out += '&';
        out += kv.first + "=" + v;
      }
    return out;
  }

 private:
  std::map<std::string, std::vector<std::string>> m_;
};

// Interface{URL, ProtocolBinding}: one connection endpoint.
struct Interface {
  std::string URL;
  std::string ProtocolBinding;
};

// Protocol{Type, ProtocolVersion, Interfaces}: a protocol with its endpoints
// (zero or more interfaces).
struct Protocol {
  std::string Type;
  std::string ProtocolVersion;
  std::vector<Interface> Interfaces;
};

// Skill{ID, Name, Description, Tags, Examples}: Tags and Examples optional.
struct Skill {
  std::string ID;
  std::string Name;
  std::string Description;
  std::vector<std::string> Tags;
  std::vector<std::string> Examples;
};

// Card.Type value whose Content is an A2A AgentCard.
inline const std::string CardTypeA2AAgentCard = "A2A_AGENT_CARD";

// Card{Type, Content json.RawMessage}: Content is the raw JSON text, kept
// verbatim (never re-encoded).
struct Card {
  std::string Type;
  std::string Content;
  bool IsA2AAgentCard() const { return Type == CardTypeA2AAgentCard; }
};

struct Agent {
  std::string Name;
  std::string DisplayName;
  std::string Description;
  std::string Version;
  std::vector<Protocol> Protocols;
  std::vector<Skill> Skills;
  std::string UpdateTime;
  std::map<std::string, std::string> Attributes;
  std::shared_ptr<Card> AgentCard;
};

struct MCPServer {
  std::string Name;
  std::string DisplayName;
  std::string Description;
  std::vector<Interface> Interfaces;
};

struct Endpoint {
  std::string Name;
  std::string DisplayName;
  std::string Description;
  std::vector<Interface> Interfaces;
};

// One page of each resource. NextPageToken == "" means this is the last page.
template <class T>
struct ListPage {
  std::vector<T> Items;
  std::string NextPageToken;
  bool HasMore() const noexcept { return !NextPageToken.empty(); }
};
struct ListAgentsResponse {
  std::vector<Agent> Agents;
  std::string NextPageToken;
  bool HasMore() const noexcept { return !NextPageToken.empty(); }
};
struct ListMCPServersResponse {
  std::vector<MCPServer> MCPServers;
  std::string NextPageToken;
  bool HasMore() const noexcept { return !NextPageToken.empty(); }
};
struct ListEndpointsResponse {
  std::vector<Endpoint> Endpoints;
  std::string NextPageToken;
  bool HasMore() const noexcept { return !NextPageToken.empty(); }
};

// type ListOption func(url.Values)
using ListOption = std::function<void(UrlValues&)>;

// WithFilter sets "filter" only when filter is non-empty.
inline ListOption WithFilter(std::string filter) {
  return [filter](UrlValues& v) {
    if (!filter.empty()) v.Set("filter", filter);
  };
}

// WithPageSize sets "pageSize" only when size > 0.
inline ListOption WithPageSize(int size) {
  return [size](UrlValues& v) {
    if (size > 0) v.Set("pageSize", std::to_string(size));
  };
}

// WithPageToken sets "pageToken" only when token is non-empty.
inline ListOption WithPageToken(std::string token) {
  return [token](UrlValues& v) {
    if (!token.empty()) v.Set("pageToken", token);
  };
}

// listValues applies the options in order into fresh url.Values; a later
// option overrides an earlier one for the same key; no options -> empty.
inline UrlValues listValues(const std::vector<ListOption>& opts) {
  UrlValues v;
  for (const auto& o : opts)
    if (o) o(v);
  return v;
}

}  // namespace agentregistry
}  // namespace adk
}  // namespace moonds
