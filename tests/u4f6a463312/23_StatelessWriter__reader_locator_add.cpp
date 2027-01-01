// Row: StatelessWriter.cpp StatelessWriter::reader_locator_add. [S2] a locator already present -> false, no change;
// [S3] otherwise every cache change is appended to its unsent queue, it is appended, true; [S4] locators stay unique.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    std::vector<Sent> s; StatelessWriter* w = makeWriter(4, s);
    w->writer_cache.changes = {chg(1), chg(2)};
    CHECK(w->reader_locator_add(loc(5), true));
    CHECK(w->reader_locators.size() == 1 && w->reader_locators[0].expectsInlineQos);
    CHECK(w->reader_locators[0].unsent_changes.size() == 2 && val(w->reader_locators[0].unsent_changes[1].sequenceNumber) == 2);
    CHECK(!w->reader_locator_add(loc(5), false));                     // [S2]
    CHECK(w->reader_locators.size() == 1 && w->reader_locators[0].expectsInlineQos && w->reader_locators[0].unsent_changes.size() == 2);
    CHECK(w->reader_locator_add(loc(6), false) && w->reader_locators.back().locator.port == 6);   // appended last
    CHECK(s.empty());                                                  // adding sends nothing
    delete w;
    return done("23_StatelessWriter__reader_locator_add");
}
