// Row: HistoryCache.h RTPSWriter -> RTPSWriter.hpp RTPSWriter (type).
// The history's writer back-reference: a STATELESS writer is told of each insertion (unsent_change_add(sn)),
// any other writer kind is not.
#include <type_traits>
#include "u4f6a463312/common.hpp"
using namespace uf;
static_assert(std::is_class<RTPSWriter>::value, "RTPSWriter is a class type");
static_assert(std::is_base_of<RTPSWriter, StatelessWriter>::value, "a stateless writer is a writer");
static_assert(std::is_same<decltype(RTPSWriter::writer_cache), HistoryCache>::value, "a writer holds its history");
int main() {
    std::vector<Sent> s; StatelessWriter* w = makeWriter(4, s);
    w->reader_locator_add(loc(1), false);
    CHECK(w->stateKind == STATELESS);
    CHECK(w->writer_cache.add_change(chgp(3)));
    CHECK(s.size() == 1 && uf::decodeData(s[0].buf).seq == 3);      // stateless: notified and flushed
    WriterParams wp; wp.stateKind = STATEFUL; wp.historySize = 4;
    RTPSWriter plain(guid(2, 0x03), wp);
    plain.writer_cache.rtpswriter = &plain;
    CHECK(plain.writer_cache.add_change(chg(1)) && plain.writer_cache.changes.size() == 1);   // stateful: no notification
    delete w;
    return done("02_RTPSWriter");
}
