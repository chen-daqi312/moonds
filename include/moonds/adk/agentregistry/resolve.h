// Port of agentregistry/resolve.go: cleanName, connectionURI, transportBinding.
#pragma once

#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/agentregistry/types.h"

namespace moonds {
namespace adk {
namespace agentregistry {

// a2a.TransportProtocol values.
using TransportProtocol = std::string;
inline const TransportProtocol TransportProtocolJSONRPC = "JSONRPC";
inline const TransportProtocol TransportProtocolHTTPJSON = "HTTP+JSON";
inline const TransportProtocol TransportProtocolGRPC = "GRPC";

// cleanName mirrors adk-python's _clean_name, in order:
// 1. every non-identifier char ([^A-Za-z0-9_]) -> '_'
// 2. runs of '_' -> one '_'
// 3. leading/trailing '_' trimmed
// 4. a leading digit gets a '_' prefix.
inline std::string cleanName(const std::string& in) {
  std::string s;
  s.reserve(in.size());
  for (unsigned char ch : in) {
    bool ident = (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9') || ch == '_';
    char c = ident ? static_cast<char>(ch) : '_';
    if (c == '_' && !s.empty() && s.back() == '_') continue;
    s.push_back(c);
  }
  size_t b = s.find_first_not_of('_');
  if (b == std::string::npos) return "";
  size_t e = s.find_last_not_of('_');
  s = s.substr(b, e - b + 1);
  if (s[0] >= '0' && s[0] <= '9') s = "_" + s;
  return s;
}

struct ConnectionURI {
  std::string URL;
  std::string ProtocolType;
  std::string Binding;
  bool OK = false;
};

// connectionURI: the top-level interfaces are appended as a trailing
// type-less protocol; protocols then interfaces are scanned in order; a
// non-empty protocolType skips protocols of another type, a non-empty
// transport skips interfaces of another binding; the first interface with a
// non-empty URL wins; no match -> ("", "", "", false).
inline ConnectionURI connectionURI(const std::vector<Protocol>& protocols, const std::vector<Interface>& ifaces,
                                   const std::string& protocolType, const std::string& transport) {
  std::vector<Protocol> all = protocols;
  if (!ifaces.empty()) all.push_back(Protocol{"", "", ifaces});
  for (const auto& p : all) {
    if (!protocolType.empty() && p.Type != protocolType) continue;
    for (const auto& i : p.Interfaces) {
      if (!transport.empty() && i.ProtocolBinding != transport) continue;
      if (i.URL.empty()) continue;
      return {i.URL, p.Type, i.ProtocolBinding, true};
    }
  }
  return {};
}

// transportBinding maps a registry wire binding to an a2a.TransportProtocol.
inline std::pair<TransportProtocol, bool> transportBinding(const std::string& wire) {
  if (wire == "JSONRPC") return {TransportProtocolJSONRPC, true};
  if (wire == "HTTP_JSON") return {TransportProtocolHTTPJSON, true};
  if (wire == "GRPC") return {TransportProtocolGRPC, true};
  return {"", false};
}

}  // namespace agentregistry
}  // namespace adk
}  // namespace moonds
