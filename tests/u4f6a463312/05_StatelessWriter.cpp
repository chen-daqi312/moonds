// Row: StatelessWriter.h StatelessWriter -> StatelessWriter.hpp StatelessWriter (type).
// [S4] no two reader locators share an address; [S10] the DATA submessage layout of every send.
#include <set>
#include <type_traits>
#include "u4f6a463312/common.hpp"
using namespace uf;
static_assert(std::is_class<StatelessWriter>::value, "StatelessWriter is a class type");
static_assert(std::is_same<decltype(StatelessWriter::reader_locators), std::vector<ReaderLocator>>::value, "locator list");
int main() {
    std::vector<Sent> s; StatelessWriter* w = makeWriter(4, s);
    for (uint32_t p : {1u, 2u, 1u, 3u, 2u}) w->reader_locator_add(loc(p), false);
    std::set<uint32_t> ports; for (const ReaderLocator& r : w->reader_locators) ports.insert(r.locator.port);
    CHECK(w->reader_locators.size() == 3 && ports.size() == 3);       // [S4]
    CacheChange_t c = chg(0x100000005LL); c.data = {0xAB};
    w->writer_cache.changes = {c};
    // [S10] on the DATA record itself: flags, entity ids and the change's sequence number.
    SubmsgData_t rec = w->data_submessage(c);
    CHECK(rec.dataFlag && rec.endiannessFlag && !rec.inlineQosFlag && !rec.keyFlag);
    CHECK(rec.readerId == EntityId_t() && rec.writerId == w->guid.entityId);
    CHECK(val(rec.writerSN) == 0x100000005LL && rec.serializedPayload == Bytes{0xAB});
    w->unsent_changes_reset();
    CHECK(s.size() == 3);
    for (const Sent& x : s) {
        SentData d = decodeData(x.buf);
        CHECK(d.id == SUBMSG_DATA);
        CHECK((d.flags & 0x1) && (d.flags & 0x4));                   // endianness and data flags set
        CHECK(!(d.flags & 0x2) && !(d.flags & 0x8));                 // inline-QoS and key flags clear
        CHECK(d.readerId == (std::array<octet, 4>{0, 0, 0, 0}));     // ENTITYID_UNKNOWN
        CHECK(std::equal(d.writerId.begin(), d.writerId.end(), w->guid.entityId.value.begin()));
        CHECK(d.seq == 0xAB);                                        // the change's payload goes out
    }
    delete w;
    return done("05_StatelessWriter");
}
