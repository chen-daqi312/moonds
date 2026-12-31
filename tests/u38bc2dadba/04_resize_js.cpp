// Sentence: resize.js: readCookie returns the stored value of "doxygen_<name>", or 0 when absent;
// writeCookie does nothing for an undefined value and otherwise defaults the expiry to ten years
// (although its comment says one week); the content margin is the side-nav width plus the 6px
// handle; the content height is the window height minus header and footer.
#include "check.hpp"
#include "moonds/docs/doc_site.hpp"
using namespace moonds::docs;

static_assert(kDefaultExpiryMs == 315360000000ull, "ten years");
static_assert(kDefaultExpiryMs != kOneWeekMs, "not one week");
static_assert(contentMargin(250) - 250 == 6, "6px handle");

int main() {
    Jar jar;
    CHECK(readCookie(jar, "width") == "0");
    std::string w = "260";
    jar = writeCookie(jar, "width", &w);
    CHECK(readCookie(jar, "width") == "260");
    CHECK(jar.front().first == "doxygen_width");
    std::string w2 = "280";
    jar = writeCookie(jar, "width", &w2);
    CHECK(readCookie(jar, "width") == "280");          // newer value overrides
    Jar before = jar;
    CHECK(writeCookie(jar, "width", nullptr) == before);  // undefined value: no change
    CHECK(readCookie(jar, "height") == "0");
    CHECK(contentMargin(300) == 306);
    CHECK(contentHeight(800, 50, 30) == 720);
    CHECK(contentHeight(800, 50, 30) + 50 + 30 == 800);
    CHECK(contentHeight(60, 50, 30) == 0);
    DONE();
}
