// Row: StatelessWriter.cpp StatelessWriter::unsent_change_add. [S9] looks the change up, queues it on every locator
// and flushes, so every locator receives it; an absent change queues nothing.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    std::vector<Sent> s; StatelessWriter* w = makeWriter(4, s);
    w->reader_locator_add(loc(1), false); w->reader_locator_add(loc(2), false); w->reader_locator_add(loc(3), false);
    w->writer_cache.changes = {chgp(4), chgp(5)};
    w->unsent_change_add(sn(5));
    CHECK(s.size() == 3);
    for (size_t i = 0; i < s.size(); ++i) CHECK(s[i].port == i + 1 && decodeData(s[i].buf).seq == 5);
    for (const ReaderLocator& r : w->reader_locators) CHECK(r.unsent_changes.empty());
    s.clear();
    w->unsent_change_add(sn(99));                                     // absent: checked, nothing queued or sent
    CHECK(s.empty());
    delete w;
    return done("25_StatelessWriter__unsent_change_add");
}
