// Unit u9efc490542 — CDRMessageCreator sentences (RtpsHeaderEncoding, DataSubmessageSerialization).
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
#include <type_traits>
#include <vector>
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;

int main() {
    // CDRMessageCreator(): a stateless object; constructing it touches no message.
    { static_assert(std::is_default_constructible<C>::value, "constructible");
      C c; (void)c; CDRMessage_t m; CHECK(m.w_pos == 0 && !m.hasBuffer()); }
    // ~CDRMessageCreator(): releases nothing; messages built through a creator outlive it.
    { static_assert(std::has_virtual_destructor<C>::value, "virtual dtor");
      CDRMessage_t m; { C* c = new C(); C::addOctet(&m, 7); delete c; } CHECK(m.w_pos == 1 && m.buffer[0] == 7); }
    // createMessageData: the RTPS header with the given GUID prefix, then the DATA submessage; returns true.
    { GuidPrefix_t g; for (int i = 0; i < 12; ++i) g.value[i] = static_cast<octet>(0xA0 + i);
      SubmsgData_t d; d.SubmessageHeader.flags[0] = true; d.readerId = EntityId_t(1, 1, 1, 1);
      CDRMessage_t out; CHECK(C::createMessageData(&out, g, &d));
      CDRMessage_t sub; C::createSubmessageData(&sub, &d);
      CHECK(out.w_pos == 20 + sub.w_pos);
      CHECK((B(out.buffer.begin(), out.buffer.begin() + 8) == B{'R', 'T', 'P', 'S', 2, 1, 0, 0}));
      CHECK((B(out.buffer.begin() + 8, out.buffer.begin() + 20) == B(g.value.begin(), g.value.end())));
      CHECK((B(out.buffer.begin() + 20, out.buffer.end()) == sub.buffer)); }
    // createHeader: re-initialises with capacity 20 and writes magic, version, vendor, prefix; length = pos = 20.
    { Header_t h; for (int i = 0; i < 12; ++i) h.guidPrefix.value[i] = static_cast<octet>(i + 1);
      CDRMessage_t m; C::addOctet(&m, 0x55);                                  // earlier contents are discarded
      CHECK(C::createHeader(&m, &h));                                          // always true
      CHECK(m.max_size == 20 && m.w_pos == 20 && m.length == 20 && m.buffer.size() == 20);
      CHECK((B(m.buffer.begin(), m.buffer.begin() + 4) == B{82, 84, 80, 83}));  // "RTPS"
      CHECK(m.buffer[4] == 2 && m.buffer[5] == 1 && m.buffer[6] == 0 && m.buffer[7] == 0);
      CHECK((B(m.buffer.begin() + 8, m.buffer.end()) == B(h.guidPrefix.value.begin(), h.guidPrefix.value.end())));
      // the header buffer is exactly full: a later non-empty append is refused.
      octet x = 1; CHECK(!C::addData(&m, &x, 1) && m.w_pos == 20); }
    { Header_t h; h.version.major = 9; h.version.minor = 8; h.vendorId.v = {{7, 6}}; CDRMessage_t m; C::createHeader(&m, &h);
      CHECK((B(m.buffer.begin() + 4, m.buffer.begin() + 8) == B{9, 8, 7, 6})); }
    // @next
    DONE();
}
