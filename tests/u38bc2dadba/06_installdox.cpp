// Sentence: installdox fails when a tag file has no substitute; otherwise it rewrites every
// selected file (.html, .svg, navtree.js by default) through a temporary .bak copy that is
// removed afterwards.
#include <fstream>
#include <sstream>
#include <unistd.h>
#include "check.hpp"
#include "moonds/docs/installdox.hpp"
using namespace moonds::docs;

static bool exists(const std::string& p) { return access(p.c_str(), F_OK) == 0; }
static std::string slurp(const std::string& p) {
    std::ifstream in(p); std::stringstream ss; ss << in.rdbuf(); return ss.str();
}

int main() {
    // missing substitute -> usage error, nothing rewritten
    InstalldoxOutcome bad = installdoxRun({{"a.tag", "../a"}, {"b.tag", ""}}, {"index.html"});
    CHECK(bad.usageError && bad.rewritten.empty());

    // default selection
    CHECK(selectFile("index.html") && selectFile("navtree.js") && selectFile("graph.svg"));
    CHECK(!selectFile("tabs.css") && !selectFile("resize.js"));
    InstalldoxOutcome plan = installdoxRun({{"a.tag", "../a"}}, {"index.html", "tabs.css", "navtree.js", "g.svg"});
    CHECK(!plan.usageError);
    CHECK((plan.rewritten == std::vector<std::string>{"index.html", "navtree.js", "g.svg"}));

    // on disk: file rewritten, no .bak left, unselected file untouched
    char tmpl[] = "/tmp/installdoxXXXXXX";
    std::string dir = mkdtemp(tmpl);
    std::string page = dir + "/index.html", css = dir + "/tabs.css";
    { std::ofstream(page) << "<a doxygen=\"a.tag:old/\" href=\"old/x.html\">x</a>"; }
    { std::ofstream(css) << "doxygen=\"a.tag:old/\""; }
    InstalldoxOutcome run = installdox({{"a.tag", "../new/"}}, {page, css});
    CHECK(run.rewritten.size() == 1 && run.rewritten[0] == page);
    CHECK(exists(page) && !exists(page + ".bak"));
    CHECK(slurp(page) == "<a doxygen=\"a.tag:../new/\" href=\"../new/x.html\">x</a>");
    CHECK(slurp(css) == "doxygen=\"a.tag:old/\"");
    // a run with a missing substitute leaves the disk alone
    CHECK(installdox({{"a.tag", ""}}, {page}).usageError);
    CHECK(slurp(page) == "<a doxygen=\"a.tag:../new/\" href=\"../new/x.html\">x</a>");
    std::remove(page.c_str()); std::remove(css.c_str()); rmdir(dir.c_str());
    DONE();
}
