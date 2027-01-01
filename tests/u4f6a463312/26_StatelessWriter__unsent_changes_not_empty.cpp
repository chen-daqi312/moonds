// Row: StatelessWriter.cpp StatelessWriter::unsent_changes_not_empty. [S6] for each locator in order, each unsent
// change in queue order, to that locator; [S7] afterwards every queue is empty, locators unchanged, a second flush
// sends nothing; [S10] every message is a well-formed DATA submessage.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    std::vector<Sent> s; StatelessWriter* w = makeWriter(4, s);
    w->reader_locator_add(loc(1), false); w->reader_locator_add(loc(2), false);
    w->reader_locators[0].unsent_changes = {chgp(3), chgp(1)};
    w->reader_locators[1].unsent_changes = {chgp(2)};
    w->unsent_changes_not_empty();
    CHECK(s.size() == 3);
    CHECK(s[0].port == 1 && decodeData(s[0].buf).seq == 3);           // [S6] queue order, not sorted
    CHECK(s[1].port == 1 && decodeData(s[1].buf).seq == 1);
    CHECK(s[2].port == 2 && decodeData(s[2].buf).seq == 2);
    for (const Sent& x : s) { SentData d = decodeData(x.buf); CHECK(d.id == SUBMSG_DATA && (d.flags & 0x0F) == 0x05); }
    for (const ReaderLocator& r : w->reader_locators) CHECK(r.unsent_changes.empty());   // [S7]
    CHECK(w->reader_locators.size() == 2 && w->reader_locators[1].locator.port == 2);
    s.clear(); w->unsent_changes_not_empty(); CHECK(s.empty());
    CHECK(w->sendMutex.try_lock()); w->sendMutex.unlock();           // the send mutex is released after the flush
    delete w;
    return done("26_StatelessWriter__unsent_changes_not_empty");
}
