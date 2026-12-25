// unit u829a27061d — remove_change(CacheChange_t) is remove_change(SequenceNumber_t) of its seqNum.
#include "check.hpp"
#include "moonds/rtps/HistoryCache.hpp"
using namespace moonds::rtps;

static CacheChange_t ch(int64_t n, uint8_t tag = 0) {
    CacheChange_t c; c.sequenceNumber = make_seq_num(n); c.serializedPayload = {tag}; return c;
}
static HistoryCache* fill() {
    HistoryCache* h = new HistoryCache(4);
    h->add_change(ch(5, 1)); h->add_change(ch(2, 2)); h->add_change(ch(5, 3)); h->add_change(ch(8, 4));
    return h;
}
static bool same(HistoryCache& a, HistoryCache& b) {
    if (a.changes.size() != b.changes.size()) return false;
    for (std::size_t i = 0; i < a.changes.size(); ++i)
        if (!seq_eq(a.changes[i].sequenceNumber, b.changes[i].sequenceNumber) ||
            a.changes[i].serializedPayload != b.changes[i].serializedPayload) return false;
    return seq_eq(a.get_seq_num_min(), b.get_seq_num_min()) && seq_eq(a.get_seq_num_max(), b.get_seq_num_max());
}

int main() {
    // remove_by_change_eq_by_seqNum: same result and same cache as the seqNum overload
    for (int64_t n : {5, 2, 8, 99}) {
        HistoryCache* a = fill();
        HistoryCache* b = fill();
        bool ra = a->remove_change(ch(n, 0xAB));  // only the sequence number matters
        bool rb = b->remove_change(make_seq_num(n));
        CHECK(ra == rb);
        CHECK(same(*a, *b));
        delete a; delete b;
    }
    HistoryCache* h = fill();
    CHECK(h->remove_change(ch(5)) && h->changes.size() == 3 && h->changes[1].serializedPayload[0] == 3);
    CHECK(!h->remove_change(ch(6)) && h->changes.size() == 3);
    delete h;
    DONE();
}
