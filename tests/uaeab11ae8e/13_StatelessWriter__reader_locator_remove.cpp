// Row: StatelessWriter.cpp StatelessWriter::reader_locator_remove. removeLocator_ok_iff, removeLocator_gone,
// removeLocator_keeps, removeLocator_absent.
#include "uaeab11ae8e/common.hpp"
using namespace ua;

int main() {
    std::vector<Sent> s;
    StatelessWriter* w = makeWriter(4, s);
    CHECK(!w->reader_locator_remove(loc(1)));                           // nothing registered
    w->reader_locator_add(loc(1), false);
    w->reader_locator_add(loc(2), false);
    w->reader_locator_add(loc(3), false);
    CHECK(!w->reader_locator_remove(loc(9)) && w->reader_locators.size() == 3);   // removeLocator_absent
    CHECK(w->reader_locator_remove(loc(2)));                            // removeLocator_ok_iff
    CHECK(w->reader_locators.size() == 2);
    for (const ReaderLocator& r : w->reader_locators) CHECK(!(r.locator == loc(2)));     // removeLocator_gone
    CHECK(w->reader_locators[0].locator == loc(1) && w->reader_locators[1].locator == loc(3));  // removeLocator_keeps
    CHECK(!w->reader_locator_remove(loc(2)));                           // already gone
    delete w;
    return done("13_StatelessWriter__reader_locator_remove");
}
