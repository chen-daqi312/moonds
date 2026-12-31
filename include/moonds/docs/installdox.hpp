// moonds — the doc site's installdox step: relink external tag-file references.
// Fails when a tag file has no substitute; otherwise rewrites every selected file
// (.html, .svg, navtree.js by default) through a temporary .bak copy removed afterwards.
#pragma once
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace moonds {
namespace docs {

/// tag file name -> substitute location.
using Substitutions = std::vector<std::pair<std::string, std::string>>;

struct InstalldoxOutcome {
    bool usageError = false;
    std::vector<std::string> rewritten;
};

/// Default file selection: names containing ".html" or ".svg", or containing "navtree.js".
inline bool selectFile(const std::string& f) {
    return f.find(".html") != std::string::npos || f.find(".svg") != std::string::npos ||
           f.find("navtree.js") != std::string::npos;
}

/// Plan a run: usage error if any tag has an empty substitute, else the selected files.
inline InstalldoxOutcome installdoxRun(const Substitutions& subst, const std::vector<std::string>& files) {
    InstalldoxOutcome out;
    for (const auto& s : subst)
        if (s.second.empty()) { out.usageError = true; return out; }
    for (const auto& f : files)
        if (selectFile(f)) out.rewritten.push_back(f);
    return out;
}

/// Rewrite one link: in `doxygen="TAG:OLD" href="OLD...`, OLD becomes the tag's substitute.
inline std::string relink(const std::string& text, const Substitutions& subst) {
    std::string out = text;
    for (const auto& s : subst) {
        const std::string open = "doxygen=\"" + s.first + ":";
        size_t pos = 0;
        while ((pos = out.find(open, pos)) != std::string::npos) {
            size_t a = pos + open.size(), b = out.find('"', a);
            if (b == std::string::npos) break;
            std::string old = out.substr(a, b - a);
            out.replace(a, b - a, s.second);
            b = a + s.second.size();
            const std::string href = "\" href=\"" + old;
            if (!old.empty() && out.compare(b, href.size(), href) == 0)
                out.replace(b + 8, old.size(), s.second);
            pos = b;
        }
    }
    return out;
}

/// Rewrite a file on disk: rename f -> f.bak, write the relinked f, unlink f.bak.
inline bool rewriteFile(const std::string& f, const Substitutions& subst) {
    const std::string bak = f + ".bak";
    if (std::rename(f.c_str(), bak.c_str()) != 0) return false;
    std::ifstream in(bak, std::ios::binary);
    std::stringstream ss;
    ss << in.rdbuf();
    in.close();
    std::ofstream out(f, std::ios::binary | std::ios::trunc);
    out << relink(ss.str(), subst);
    out.close();
    if (!out) return false;
    return std::remove(bak.c_str()) == 0;
}

/// Full run on disk: stop with usage error on a missing substitute, else rewrite each selected file.
inline InstalldoxOutcome installdox(const Substitutions& subst, const std::vector<std::string>& files) {
    InstalldoxOutcome plan = installdoxRun(subst, files);
    if (plan.usageError) return plan;
    InstalldoxOutcome done;
    for (const auto& f : plan.rewritten)
        if (rewriteFile(f, subst)) done.rewritten.push_back(f);
    return done;
}

}  // namespace docs
}  // namespace moonds
