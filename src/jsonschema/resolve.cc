// Port of internal/jsonschema/resolve.go.
#include <algorithm>
#include "moonds/jsonschema/resolve.h"

#include "moonds/jsonschema/json_pointer.h"
#include "moonds/jsonschema/util.h"

#include <cctype>
#include <regex>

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

}  // namespace

// percentDecode decodes %XX escapes in a URI fragment (Go: url.Parse decodes
// the fragment before parseJSONPointer sees it).
std::string percentDecode(const std::string& seg) {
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
  return pct;
}


// ---- port: dereferenceJSONPointer ----
// dereferenceJSONPointer walks ptr's segments from s. The walk's cursor is a
// schema, a nil schema reference, a slice of schemas, a map of schemas, or
// some other value. A schema steps through the field the segment names
// (lookupSchemaField); a slice steps by decimal index (arrayIndex: no "-", no
// leading zeroes, bounds checked); a map steps by key; stepping from a nil
// reference or another value fails. The walk succeeds only if it ends on a
// schema; ending on a nil reference yields *out == nullptr and no error.
Error dereferenceJSONPointer(const Schema* s, const std::string& ptr, const Schema** out) {
  std::vector<std::string> segs;
  if (Error e = parseJSONPointer(ptr, &segs)) return e;
  enum class cur { schema, nilPtr, list, map, other };
  cur kind = cur::schema;
  std::vector<std::pair<std::string, Schema*>> elems;  // list or map items
  auto fail = [&](const std::string& m) { return Error("JSON pointer " + ptr + ": " + m); };
  for (const std::string& seg : segs) {
    switch (kind) {
      case cur::nilPtr:
        return fail("navigated to nil reference");
      case cur::other:
        return fail("value is not a schema, slice or map");
      case cur::schema: {
        schemaFieldRef f = lookupSchemaField(seg);
        elems.clear();
        switch (f.kind) {
          case schemaFieldKind::none:
            return fail("no schema field \"" + seg + "\"");
          case schemaFieldKind::scalar:
            kind = cur::other;
            break;
          case schemaFieldKind::schema: {
            Schema* c = nullptr;
            f.info->visitPaths(*s, [&](const std::string&, Schema* x) { c = x; return false; });
            if (c) s = c;
            kind = c ? cur::schema : cur::nilPtr;
            break;
          }
          case schemaFieldKind::slice:
          case schemaFieldKind::map:
            f.info->visitPaths(*s, [&](const std::string& k, Schema* x) {
              elems.emplace_back(k, x);
              return true;
            });
            kind = f.kind == schemaFieldKind::slice ? cur::list : cur::map;
            break;
        }
        break;
      }
      case cur::list: {
        size_t i = 0;
        if (Error e = arrayIndex(seg, elems.size(), &i)) return fail(e.message);
        Schema* x = elems[i].second;
        if (x) s = x;
        kind = x ? cur::schema : cur::nilPtr;
        break;
      }
      case cur::map: {
        auto it = std::find_if(elems.begin(), elems.end(),
                               [&](const std::pair<std::string, Schema*>& p) { return p.first == seg; });
        if (it == elems.end()) return fail("no key \"" + seg + "\" in map");
        if (it->second) s = it->second;
        kind = it->second ? cur::schema : cur::nilPtr;
        break;
      }
    }
  }
  if (kind == cur::schema) { *out = s; return Error(); }
  if (kind == cur::nilPtr) { *out = nullptr; return Error(); }
  return fail("does not refer to a schema");
}

namespace {

// fragmentOf returns the fragment of u (after '#'), or "".
std::string fragmentOf(const std::string& u) {
  size_t h = u.find('#');
  return h == std::string::npos ? "" : u.substr(h + 1);
}

// isAbs reports whether u has a scheme (Go: url.URL.IsAbs).
bool isAbs(const std::string& u) { return hasScheme(u); }

// setAnchor records anchor name in the base info. A duplicate is reported but
// the existing binding is kept; resolveURIs drops the error, so the first
// binding wins.
Error setAnchor(resolvedInfo* base, const std::string& name, const Schema* s, bool dynamic) {
  if (base->anchors.count(name)) return Error("duplicate anchor " + name + " in " + base->uri);
  base->anchors[name] = anchorInfo{s, dynamic};
  return Error();
}

Error joinErrors(const std::vector<Error>& errs) {
  std::string m;
  for (auto& e : errs) {
    if (!e) continue;
    if (!m.empty()) m += "\n";
    m += e.message;
  }
  return Error(m);
}

}  // namespace

// ---- port: Schema::checkStructure ----
// checkStructure fails fast when the schema graph is not a tree (a schema
// reachable twice, by sharing or by a cycle) or contains a nil subschema. It
// creates an info for every schema with its path: "root" for the root, the
// JSON pointer from the root otherwise (map keys escaped).
Error Schema::checkStructure(std::map<const Schema*, resolvedInfo>* infos) const {
  assert(infos->empty(), "non-empty infos");
  std::function<Error(const Schema*, const Schema*, const std::string&)> check =
      [&](const Schema* s, const Schema* parent, const std::string& path) -> Error {
    const std::string p = path.empty() ? "root" : path;
    if (s == nullptr) return Error("jsonschema: schema at " + p + " is nil");
    auto seen = infos->find(s);
    if (seen != infos->end())
      return Error("jsonschema: schemas at " + String() + " do not form a tree; " + seen->second.path +
                   " appears more than once (also at " + p + ")");
    resolvedInfo& info = (*infos)[s];
    info.s = s;
    info.parent = parent;
    info.path = p;
    for (const structFieldInfo& fi : schemaFieldInfos) {
      if (fi.type != &schemaType && fi.type != &schemaSliceType && fi.type != &schemaMapType) continue;
      Error err;
      fi.visitPaths(*s, [&](const std::string& seg, Schema* c) {
        std::string cp = path + "/" + fi.jsonName;
        if (fi.type != &schemaType) cp += "/" + escapeJSONPointerSegment(seg);
        err = check(c, s, cp);
        return !err;
      });
      if (err) return err;
    }
    return Error();
  };
  if (Error e = check(this, nullptr, "")) return e;
  for (auto& kv : *infos) kv.first->path_ = kv.second.path;
  return Error();
}

// ---- port: Schema::checkLocal ----
// checkLocal checks s in isolation and reports every problem: keyword
// combinations basicChecks forbids, $vocabulary outside the 2020-12
// meta-schema, and uncompilable pattern/patternProperties regexps. It compiles
// the regexps and turns Required into a membership set.
void Schema::checkLocal(const std::function<void(const Error&)>& report,
                        std::map<const Schema*, resolvedInfo>* infos) const {
  resolvedInfo& info = (*infos)[this];
  const std::string where = "jsonschema: " + info.path;
  if (Error e = basicChecks()) { report(Error(where + ": " + e.message)); return; }
  // We can't validate against an arbitrary vocabulary; we only know the
  // 2020-12 meta-schema, which declares one.
  if (!Vocabulary.empty() && Schema_ != "https://json-schema.org/draft/2020-12/schema")
    report(Error(where + ": cannot validate a schema with $vocabulary"));
  if (!Pattern.empty()) {
    try {
      info.pattern = std::regex(Pattern, std::regex::ECMAScript);
      info.hasPattern = true;
    } catch (const std::regex_error& e) {
      report(Error(where + ": pattern: " + Pattern + ": " + e.what()));
    }
  }
  for (auto& kv : PatternProperties) {
    try {
      info.patternProperties.emplace_back(std::regex(kv.first, std::regex::ECMAScript), kv.second.get());
    } catch (const std::regex_error& e) {
      report(Error(where + ": patternProperties[" + kv.first + "]: " + e.what()));
    }
  }
  // Build a set of required properties, to avoid quadratic behavior when
  // validating a struct.
  info.isRequired.insert(Required.begin(), Required.end());
}

// ---- port: Schema::check ----
// check validates the structure first (failing fast, since a bad structure
// would break the rest), then runs checkLocal on every schema and joins all
// the problems it reports.
Error Schema::check(std::map<const Schema*, resolvedInfo>* infos) const {
  if (Error e = checkStructure(infos)) return e;
  std::vector<Error> errs;
  auto report = [&](const Error& e) { errs.push_back(e); };
  for (const Schema* ss : all()) ss->checkLocal(report, infos);
  return joinErrors(errs);
}

// ---- port: resolveURIs ----
// resolveURIs: a schema with $id has as base URI its $id resolved against the
// parent's base, which must not have a fragment and must be absolute; a schema
// without $id inherits its parent's base. The loading URI names the root.
// Anchors are recorded in the info of their base.
Error resolveURIs(Resolved* rs, const std::string& baseURI) {
  auto& infos = rs->resolvedInfos;
  std::function<Error(const Schema*, const Schema*)> resolve = [&](const Schema* s,
                                                                   const Schema* base) -> Error {
    resolvedInfo& info = infos[s];
    if (!s->ID.empty()) {
      if (!fragmentOf(s->ID).empty())
        return Error("jsonschema: $id " + s->ID + " must not have a fragment");
      std::string u = resolveURI(infos[base].uri, s->ID);
      if (!isAbs(u))
        return Error("jsonschema: $id " + s->ID + " does not resolve to an absolute URI (base is \"" +
                     infos[base].uri + "\")");
      info.uri = u;
      rs->resolvedURIs[u] = s;
      base = s;  // needed for anchors
    }
    info.base = base;
    resolvedInfo& binfo = infos[base];
    // The inputs of String: the resource URI (only on resources) and the base.
    if (base == s) s->uri_ = info.uri;
    s->base_uri_ = binfo.uri;
    if (!s->Anchor.empty()) (void)setAnchor(&binfo, s->Anchor, s, false);
    if (!s->DynamicAnchor.empty()) (void)setAnchor(&binfo, s->DynamicAnchor, s, true);
    for (Schema* c : s->children())
      if (Error e = resolve(c, base)) return e;
    return Error();
  };
  const Schema* root = rs->Schema();
  // Set the root URI to the base for now; an $id on the root changes it. The
  // original base, even if changed, is still a valid way to refer to the root.
  infos[root].uri = baseURI;
  rs->resolvedURIs[baseURI] = root;
  return resolve(root, root);
}

// ---- port: resolver::resolve ----
// resolve checks s, resolves its URIs, records it in the cache under both
// its loading URI and its canonical one (before resolving references, so
// cycles terminate), then resolves its references.
Error resolver::resolve(const Schema* s, const std::string& baseURI, Resolved** out) {
  if (!fragmentOf(baseURI).empty())
    return Error("jsonschema: base URI " + baseURI + " must not have a fragment");
  auto rs = std::make_unique<Resolved>(SchemaPtr(SchemaPtr(), const_cast<Schema*>(s)));
  if (Error e = s->check(&rs->resolvedInfos)) return e;
  if (Error e = resolveURIs(rs.get(), baseURI)) return e;
  Resolved* raw = rs.get();
  owned.push_back(std::move(rs));
  loaded[baseURI] = raw;
  loaded[raw->resolvedInfos[s].uri] = raw;
  // Register every resource of the document, nested absolute $ids included,
  // before its references are resolved (cycles must find them).
  for (const auto& kv : raw->resolvedURIs) resources.emplace(kv.first, std::make_pair(raw, kv.second));
  if (Error e = resolveRefs(raw)) return e;
  *out = raw;
  return Error();
}

// ---- port: resolver::resolveRefs ----
// resolveRefs resolves every $ref (always lexically) and $dynamicRef in rs. A
// $dynamicRef ends with exactly one of: a lexical target, or the name of a
// dynamic anchor to look up at validation time.
// resolveOneRef resolves the $ref (dynamic false) or $dynamicRef of s.
Error resolver::resolveOneRef(Resolved* rs, const Schema* s, bool dynamic) {
  const Schema* refSchema = nullptr;
  std::string frag;
  if (!dynamic) {
    if (Error e = resolveRef(rs, s, s->Ref, &refSchema, &frag)) return e;
    // Whether or not the anchor is dynamic, $ref treats it lexically.
    rs->resolvedInfos[s].resolvedRef = refSchema;
    const_cast<Schema*>(s)->resolved_ref_ = refSchema;
    return Error();
  }
  if (Error e = resolveRef(rs, s, s->DynamicRef, &refSchema, &frag)) return e;
  resolvedInfo& info = rs->resolvedInfos[s];
  if (!frag.empty()) info.dynamicRefAnchor = frag;  // resolved at validation time
  else info.resolvedDynamicRef = refSchema;         // behaves like a lexical ref
  return Error();
}

// resolveRefs resolves every reference of rs. A reference whose document the
// loader cannot supply is retried after all the others: one of them may load
// a document that declares the missing URI as a nested $id, so the result
// does not depend on the order of the references (the theory's `registry`
// holds every resource of every document at once).
Error resolver::resolveRefs(Resolved* rs) {
  std::vector<std::pair<const Schema*, bool>> deferred;
  for (const Schema* s : rs->Schema()->all()) {
    for (bool dynamic : {false, true}) {
      if ((dynamic ? s->DynamicRef : s->Ref).empty()) continue;
      Error e = resolveOneRef(rs, s, dynamic);
      if (!e) continue;
      if (e.message.rfind("loading ", 0) != 0) return e;
      deferred.emplace_back(s, dynamic);
    }
  }
  for (const auto& d : deferred)
    if (Error e = resolveOneRef(rs, d.first, d.second)) return e;
  return Error();
}

// ---- port: resolver::resolveRef ----
// resolveRef resolves ref, which appears in s, against the base of s. Its
// fragment-free part names a schema resource: looked up in rs, then in the
// cache of loaded schemas, then through the loader. A non-empty fragment not
// starting with '/' is an anchor (*dynamicFragment is set when it is a dynamic
// one); otherwise the fragment is a JSON pointer.
Error resolver::resolveRef(Resolved* rs, const Schema* s, const std::string& ref, const Schema** out,
                           std::string* dynamicFragment) {
  dynamicFragment->clear();
  const Schema* base = rs->resolvedInfos[s].base;
  std::string refURI = removeDots(resolveURI(rs->resolvedInfos[base].uri, ref));
  std::string frag = fragmentOf(refURI);
  std::string fragless = stripFragment(refURI);
  const Schema* referenced = nullptr;
  auto it = rs->resolvedURIs.find(fragless);
  if (it != rs->resolvedURIs.end()) referenced = it->second;
  if (!referenced) {
    Resolved* lrs = nullptr;
    auto lit = loaded.find(fragless);
    auto rit = resources.find(fragless);
    if (lit != loaded.end()) {
      lrs = lit->second;
    } else if (rit != resources.end()) {
      lrs = rit->second.first;
      referenced = rit->second.second;
    } else {
      auto fit = failedLoads.find(fragless);
      if (fit != failedLoads.end()) return fit->second;
      SchemaPtr ls;
      if (Error e = opts.loader(fragless, &ls)) {
        Error err("loading " + fragless + ": " + e.message);
        failedLoads.emplace(fragless, err);
        return err;
      }
      if (!ls) return Error("loading " + fragless + ": loader returned no schema");
      loadedSchemas.push_back(ls);
      if (Error e = resolve(ls.get(), fragless, &lrs)) return e;
    }
    if (!referenced) referenced = lrs->Schema();
    assert(referenced != nullptr, "nil referenced schema");
    // Copy the infos of the loaded schema into rs, without overwriting.
    for (auto& kv : lrs->resolvedInfos)
      if (!rs->resolvedInfos.count(kv.first)) rs->resolvedInfos[kv.first] = kv.second;
  }
  frag = percentDecode(frag);
  // A JSON pointer is empty or starts with '/'; anchors are non-empty and
  // contain no slash.
  if (!frag.empty() && frag[0] != '/') {
    const resolvedInfo& resInfo = rs->resolvedInfos[referenced];
    auto a = resInfo.anchors.find(frag);
    if (a == resInfo.anchors.end()) return Error("jsonschema: no anchor \"" + frag + "\" in " + s->String());
    if (a->second.dynamic) *dynamicFragment = frag;
    *out = a->second.schema;
    return Error();
  }
  if (Error e = dereferenceJSONPointer(referenced, frag, out)) return e;
  // A pointer may end on a nil subschema; a $ref must name a real one.
  if (!*out) return Error("jsonschema: $ref " + ref + " refers to a nil schema");
  return Error();
}

// ---- port: Schema::Resolve ----
// Resolve: (1) the schema is not already resolved, (2) check, (3) resolve
// URIs, (4) resolve references, loading remote schemas through opts->loader,
// (5) optionally validate defaults.
Error Schema::Resolve(const ResolveOptions* opts, std::unique_ptr<Resolved>* out) const {
  if (!path_.empty()) return Error("jsonschema: " + String() + " already resolved");
  resolver r;
  if (opts) r.opts = *opts;
  if (!r.opts.loader) {
    r.opts.loader = [](const std::string&, SchemaPtr*) {
      return Error("cannot resolve remote schemas: no loader passed to Schema.Resolve");
    };
  }
  Resolved* rs = nullptr;
  if (Error e = r.resolve(this, r.opts.BaseURI, &rs)) return e;
  if (r.opts.ValidateDefaults)
    if (Error e = rs->validateDefaults()) return e;
  // Hand over the top-level Resolved and keep the loaded schemas alive.
  std::unique_ptr<Resolved> top;
  for (auto& o : r.owned)
    if (o.get() == rs) top = std::move(o);
  top->loaded_ = std::move(r.loadedSchemas);
  *out = std::move(top);
  return Error();
}

std::string resolveURI(const std::string& base, const std::string& ref) {
  if (ref.empty()) return stripFragment(base);
  if (hasScheme(ref)) return removeDots(ref);
  std::string b = stripFragment(base);
  if (ref[0] == '#') return b + ref;
  if (ref[0] == '?') {
    size_t q = b.find('?');
    return (q == std::string::npos ? b : b.substr(0, q)) + ref;
  }
  if (ref.size() > 1 && ref[0] == '/' && ref[1] == '/') {
    size_t c = b.find(':');
    return removeDots((c == std::string::npos ? "" : b.substr(0, c + 1)) + ref);
  }
  size_t q = b.find('?');
  if (q != std::string::npos) b = b.substr(0, q);
  size_t a = authorityEnd(b);
  if (ref[0] == '/') return removeDots(b.substr(0, a) + ref);
  std::string dir;
  size_t slash = b.rfind('/');
  if (slash != std::string::npos && slash >= a) dir = b.substr(0, slash + 1);
  else if (a > 0 && b.find("://") != std::string::npos) dir = b + "/";
  else if (a > 0) dir = b.substr(0, a);
  return removeDots(dir + ref);
}

// Resolve resolves root, sharing ownership of it with the result.
Error Resolve(SchemaPtr root, const ResolveOptions& opts, std::unique_ptr<Resolved>* out) {
  if (!root) return Error("jsonschema: Resolve: nil schema");
  std::unique_ptr<Resolved> r;
  if (Error e = root->Resolve(&opts, &r)) return e;
  r->root_ = root;
  *out = std::move(r);
  return Error();
}

}  // namespace jsonschema
}  // namespace moonds
