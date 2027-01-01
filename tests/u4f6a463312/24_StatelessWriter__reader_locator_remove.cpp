// Row: StatelessWriter.cpp StatelessWriter::reader_locator_remove. [S5] erases the matching locator -> true;
// none matches -> false, nothing changed.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    std::vector<Sent> s; StatelessWriter* w = makeWriter(4, s);
    for (uint32_t p : {1u, 2u, 3u}) w->reader_locator_add(loc(p), false);
    CHECK(w->reader_locator_remove(loc(2)));
    CHECK(w->reader_locators.size() == 2 && w->reader_locators[0].locator.port == 1 && w->reader_locators[1].locator.port == 3);
    CHECK(!w->reader_locator_remove(loc(2)) && !w->reader_locator_remove(loc(9)));
    CHECK(w->reader_locators.size() == 2);
    delete w;
    return done("24_StatelessWriter__reader_locator_remove");
}
