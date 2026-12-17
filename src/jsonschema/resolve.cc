// Port of internal/jsonschema/resolve.go (the parts validation needs).
#include "moonds/jsonschema/resolve.h"

#include <cctype>

namespace moonds {
namespace jsonschema {

namespace {

bool hasScheme(const std::string& u) {
  if (u.empty() || !std::isalpha(static_cast<unsigned char>(u[0]))) return false;
  for (size_t i = 1; i < u.size(); ++i) {
    char c = u[i];
    if (c == ':') return true;
    if (!std::isalnum(static_cast<unsigned char>(c)) && c != '+' && c != '-' && c != '.') return false;
  }
  return false;
}

std::string stripFragment(const std::string& u) {
  size_t h = u.find('#');
  return h == std::string::npos ? u : u.substr(0, h);
}

// Length of "scheme://authority" (or "scheme:") at the front of u.
size_t authorityEnd(const std::string& u) {
  size_t c = u.find("://");
  if (c != std::string::npos && hasScheme(u)) {
    size_t slash = u.find('/', c + 3);
    return slash == std::string::npos ? u.size() : slash;
  }
  if (hasScheme(u)) return u.find(':') + 1;
  return 0;
}

std::string removeDots(const std::string& u) {
  size_t a = authorityEnd(u);
  std::string prefix = u.substr(0, a), path = u.substr(a);
  std::string frag;
  size_t h = path.find('#');
  if (h != std::string::npos) { frag = path.substr(h); path = path.substr(0, h); }
  bool abs = !path.empty() && path[0] == '/';
  std::vector<std::string> out;
  size_t i = abs ? 1 : 0;
  bool trailing = false;
  while (i <= path.size()) {
    size_t j = path.find('/', i);
    if (j == std::string::npos) j = path.size();
    std::string seg = path.substr(i, j - i);
    trailing = (j == path.size()) && (seg == "." || seg == "..");
    if (seg == "..") { if (!out.empty()) out.pop_back(); }
    else if (seg != ".") out.push_back(seg);
    i = j + 1;
  }
  std::string p = abs ? "/" : "";
  for (size_t k = 0; k < out.size(); ++k) { if (k) p += "/"; p += out[k]; }
  if (trailing && !p.empty() && p.back() != '/') p += "/";
  return prefix + p + frag;
}

std::string unescapePointerSegment(const std::string& seg) {
  std::string pct;
  for (size_t i = 0; i < seg.size(); ++i) {
    if (seg[i] == '%' && i + 2 < seg.size()) {
      std::string hx = seg.substr(i + 1, 2);
      if (hx.size() == 2 && std::isxdigit(static_cast<unsigned char>(hx[0])) && std::isxdigit(static_cast<unsigned char>(hx[1]))) {
        pct.push_back(static_cast<char>(std::stoi(hx, nullptr, 16)));
        i += 2;
        continue;
      }
    }
    pct.push_back(seg[i]);
  }
  std::string out;
  for (size_t i = 0; i < pct.size(); ++i) {
    if (pct[i] == '~' && i + 1 < pct.size() && pct[i + 1] == '1') { out.push_back('/'); ++i; }
    else if (pct[i] == '~' && i + 1 < pct.size() && pct[i + 1] == '0') { out.push_back('~'); ++i; }
    else out.push_back(pct[i]);
  }
  return out;
}

// Follow a JSON pointer ("/properties/foo") from s through Schema fields.
Error followPointer(const Schema* s, const std::string& ptr, const Schema** out) {
  std::vector<std::string> segs;
  size_t i = 1;
  while (i <= ptr.size()) {
    size_t j = ptr.find('/', i);
    if (j == std::string::npos) j = ptr.size();
    segs.push_back(unescapePointerSegment(ptr.substr(i, j - i)));
    i = j + 1;
  }
  for (size_t k = 0; k < segs.size(); ++k) {
    auto it = schemaFieldMap.find(segs[k]);
    if (it == schemaFieldMap.end()) return Error("JSON pointer " + ptr + ": no schema keyword " + segs[k]);
    const structFieldInfo* fi = it->second;
    if (fi->type == &schemaType) {
      Schema* c = nullptr;
      fi->visit(*s, [&](Schema* x) { c = x; return true; });
      if (!c) return Error("JSON pointer " + ptr + ": missing " + segs[k]);
      s = c;
      continue;
    }
    if (fi->type != &schemaSliceType && fi->type != &schemaMapType)
      return Error("JSON pointer " + ptr + ": " + segs[k] + " does not hold schemas");
    if (++k >= segs.size()) return Error("JSON pointer " + ptr + ": ends at " + segs[k - 1]);
    const Schema* found = nullptr;
    if (fi->type == &schemaSliceType) {
      size_t idx = 0;
      size_t want = 0;
      try { want = std::stoul(segs[k]); } catch (...) { return Error("JSON pointer " + ptr + ": bad index " + segs[k]); }
      fi->visit(*s, [&](Schema* x) { if (idx++ == want) { found = x; return false; } return true; });
    } else {
      // Maps are visited in key order; find the key by name.
      const std::map<std::string, SchemaPtr>* m = nullptr;
      if (segs[k - 1] == "$defs") m = &s->Defs;
      else if (segs[k - 1] == "definitions") m = &s->Definitions;
      else if (segs[k - 1] == "properties") m = &s->Properties;
      else if (segs[k - 1] == "patternProperties") m = &s->PatternProperties;
      else if (segs[k - 1] == "dependentSchemas") m = &s->DependentSchemas;
      if (m) {
        auto mit = m->find(segs[k]);
        if (mit != m->end()) found = mit->second.get();
      }
    }
    if (!found) return Error("JSON pointer " + ptr + ": no " + segs[k - 1] + " entry " + segs[k]);
    s = found;
  }
  *out = s;
  return Error();
}

struct Resolver {
  Resolved* r;
  const ResolveOptions& opts;
  std::vector<const Schema*> pending;  // schemas whose refs are unresolved

  Error addTree(const Schema* root, const std::string& baseURI) {
    return visit(root, nullptr, baseURI, "");
  }

  Error visit(const Schema* s, const Schema* parent, const std::string& parentURI,
              const std::string& path) {
    if (r->resolvedInfos.count(s)) return Error("jsonschema: schema " + s->String() + " appears twice");
    if (Error e = s->basicChecks()) return Error("jsonschema: " + s->String() + ": " + e.message);
    resolvedInfo& info = r->resolvedInfos[s];
    info.s = s;
    info.parent = parent;
    std::string uri = parentURI;
    if (!s->ID.empty() || parent == nullptr) {
      uri = stripFragment(removeDots(resolveURI(parentURI, s->ID)));
      info.base = s;
      info.uri = uri;
      if (r->resolvedURIs.count(uri) && !uri.empty())
        return Error("jsonschema: duplicate schema URI " + uri);
      r->resolvedURIs[uri] = s;
    } else {
      info.base = r->resolvedInfos[parent].base;
    }
    resolvedInfo& base = r->resolvedInfos[info.base];
    {  // what Schema::String() reports
      Schema* m = const_cast<Schema*>(s);
      m->uri_ = info.base == s ? info.uri : std::string();
      m->base_uri_ = base.uri;
      m->path_ = path;
    }
    auto addAnchor = [&](const std::string& name, bool dynamic) -> Error {
      if (name.empty()) return Error();
      auto it = base.anchors.find(name);
      if (it != base.anchors.end() && it->second.schema != s)
        return Error("jsonschema: duplicate anchor " + name + " in " + base.uri);
      base.anchors[name] = anchorInfo{s, dynamic || (it != base.anchors.end() && it->second.dynamic)};
      return Error();
    };
    if (Error e = addAnchor(s->Anchor, false)) return e;
    if (Error e = addAnchor(s->DynamicAnchor, true)) return e;
    try {
      if (!s->Pattern.empty()) {
        info.pattern = std::regex(s->Pattern, std::regex::ECMAScript);
        info.hasPattern = true;
      }
      for (auto& kv : s->PatternProperties)
        info.patternProperties.emplace_back(std::regex(kv.first, std::regex::ECMAScript), kv.second.get());
    } catch (const std::regex_error& e) {
      return Error("jsonschema: " + s->String() + ": bad regexp: " + e.what());
    }
    if (!s->Ref.empty() || !s->DynamicRef.empty()) pending.push_back(s);
    Error err;
    s->everyChildPath([&](Schema* c, const std::string& seg) {
      err = visit(c, s, uri, path + seg);
      return !err;
    });
    return err;
  }

  // lookup finds the schema ref names, relative to the resource of s.
  Error lookup(const Schema* s, const std::string& ref, const Schema** out, std::string* frag,
               const resolvedInfo** resource) {
    const resolvedInfo& base = r->resolvedInfos[r->resolvedInfos[s].base];
    std::string full = removeDots(resolveURI(base.uri, ref));
    size_t h = full.find('#');
    std::string u = h == std::string::npos ? full : full.substr(0, h);
    *frag = h == std::string::npos ? "" : full.substr(h + 1);
    auto it = r->resolvedURIs.find(u);
    if (it == r->resolvedURIs.end()) {
      if (!opts.loader) return Error("jsonschema: cannot resolve " + full + ": no loader");
      SchemaPtr loaded;
      if (Error e = opts.loader(u, &loaded)) return Error("jsonschema: loading " + u + ": " + e.message);
      r->loaded_.push_back(loaded);
      if (Error e = addTree(loaded.get(), u)) return e;
      it = r->resolvedURIs.find(u);
      if (it == r->resolvedURIs.end()) return Error("jsonschema: loaded " + u + " but it has another $id");
    }
    const Schema* res = it->second;
    *resource = &r->resolvedInfos[res];
    if (frag->empty()) { *out = res; return Error(); }
    if ((*frag)[0] == '/') return followPointer(res, *frag, out);
    auto a = (*resource)->anchors.find(*frag);
    if (a == (*resource)->anchors.end()) return Error("jsonschema: no anchor " + *frag + " in " + u);
    *out = a->second.schema;
    return Error();
  }

  Error resolveRefs() {
    while (!pending.empty()) {
      const Schema* s = pending.back();
      pending.pop_back();
      std::string frag;
      const resolvedInfo* res = nullptr;
      if (!s->Ref.empty()) {
        const Schema* t = nullptr;
        if (Error e = lookup(s, s->Ref, &t, &frag, &res)) return e;
        r->resolvedInfos[s].resolvedRef = t;
        const_cast<Schema*>(s)->resolved_ref_ = t;
      }
      if (!s->DynamicRef.empty()) {
        const Schema* t = nullptr;
        if (Error e = lookup(s, s->DynamicRef, &t, &frag, &res)) return e;
        auto a = res->anchors.find(frag);
        bool plainName = !frag.empty() && frag[0] != '/';
        if (plainName && a != res->anchors.end() && a->second.dynamic)
          r->resolvedInfos[s].dynamicRefAnchor = frag;
        else
          r->resolvedInfos[s].resolvedDynamicRef = t;
      }
    }
    return Error();
  }
};

}  // namespace

std::string resolveURI(const std::string& base, const std::string& ref) {
  if (ref.empty()) return stripFragment(base);
  if (hasScheme(ref)) return removeDots(ref);
  std::string b = stripFragment(base);
  if (ref[0] == '#') return b + ref;
  if (ref.size() > 1 && ref[0] == '/' && ref[1] == '/') {
    size_t c = b.find(':');
    return removeDots((c == std::string::npos ? "" : b.substr(0, c + 1)) + ref);
  }
  size_t a = authorityEnd(b);
  if (ref[0] == '/') return removeDots(b.substr(0, a) + ref);
  std::string dir;
  size_t slash = b.rfind('/');
  if (slash != std::string::npos && slash >= a) dir = b.substr(0, slash + 1);
  else if (a > 0 && b.find("://") != std::string::npos) dir = b + "/";
  else if (a > 0) dir = b.substr(0, a);
  return removeDots(dir + ref);
}

Error Resolve(SchemaPtr root, const ResolveOptions& opts, std::unique_ptr<Resolved>* out) {
  if (!root) return Error("jsonschema: Resolve: nil schema");
  auto r = std::make_unique<Resolved>();
  r->root_ = root;
  Resolver rv{r.get(), opts, {}};
  if (Error e = rv.addTree(root.get(), opts.BaseURI)) return e;
  if (Error e = rv.resolveRefs()) return e;
  if (opts.ValidateDefaults)
    if (Error e = r->validateDefaults()) return e;
  *out = std::move(r);
  return Error();
}

}  // namespace jsonschema
}  // namespace moonds
