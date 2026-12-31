// u0de454cd6f, RtpsMessageTypes.lean: one check per theorem, in the theory's order.
#include <cstring>

#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;

int main() {
    // § header: Header_t() sets the version and the unknown vendor; the guid prefix stays unset.
    Header_t h;
    CHECK(h.version == PROTOCOLVERSION);                    // header_init_version
    CHECK(h.vendorId == VENDORID_UNKNOWN);                  // header_init_vendor
    CHECK(!h.hasGuidPrefix());                              // header_init_guid_unset
    h.guidPrefix.value[11] = 7;
    CHECK(h.hasGuidPrefix());                               // ... until a prefix is assigned

    // § submessage ids
    constexpr int n = sizeof(kSubmessageIdTable) / sizeof(kSubmessageIdTable[0]);
    CHECK(n == 13);                                         // submessageIds_length
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            CHECK(kSubmessageIdTable[i].id != kSubmessageIdTable[j].id);                 // submessageIds_nodup
            CHECK(std::strcmp(kSubmessageIdTable[i].name, kSubmessageIdTable[j].name));   // submessageNames_nodup
        }
    for (const auto& e : kSubmessageIdTable) {
        CHECK(static_cast<unsigned>(e.id) < 256u);          // submessageIds_octet
        SubmessageKind k;
        CHECK(submessageKindFromCode(e.id, &k) && k == e.id);
    }
    octet id = 0;
    CHECK(submessageIdByName("DATA", &id) && id == 0x15);       // data_id
    CHECK(submessageIdByName("HEARTBEAT", &id) && id == 0x07);  // heartbeat_id
    CHECK(submessageIdByName("ACKNACK", &id) && id == 0x06);    // acknack_id
    CHECK(submessageIdByName("GAP", &id) && id == 0x08);        // gap_id
    CHECK(submessageIdByName("INFO_TS", &id) && id == 0x09);    // info_ts_id
    id = 0xAA;
    CHECK(!submessageIdByName("NOT_A_KIND", &id) && id == 0xAA);

    // § struct layouts: declared id, length, flags; written id, flags, length.
    bool differ = false;
    for (int i = 0; i < 3; ++i) differ = differ || kSubmessageHeaderDeclOrder[i] != kSubmessageHeaderWireOrder[i];
    CHECK(differ);                                          // submessage_header_orders_differ
    CHECK(sizeof(kSubmessageHeaderDeclOrder) == sizeof(kSubmessageHeaderWireOrder));  // ..._same_length
    {
        CDRMessage_t m;
        CDRMessageCreator::initCDRMsg(&m);
        m.msg_endian = BIGEND;
        SubmessageHeader_t sh; sh.submessageId = DATA; sh.flags[0] = true; sh.flags[2] = true;
        CHECK(CDRMessageCreator::createSubmessageHeader(&m, &sh, 0x1234));
        CHECK(m.buffer[submessageHeaderWireOffset(SubmessageHeaderField::submessageId)] == 0x15);
        CHECK(m.buffer[submessageHeaderWireOffset(SubmessageHeaderField::flags)] == 0x05);
        CHECK(m.buffer[submessageHeaderWireOffset(SubmessageHeaderField::submessageLength)] == 0x12);
    }
    CHECK(SubmsgData_t::kNumFields == 10);                  // data_fields_length
    CHECK(SubmsgHeartbeat_t::kNumFields == 9);              // heartbeat_fields_length
    CHECK(SubmsgAcknack_t::kNumFields == 7);                // acknack_fields_length
    CHECK(SubmsgGap_t::kNumFields == 6);                    // gap_fields_length
    CHECK(SubmsgInfoTS_t::kNumFields == 2);                 // info_ts_fields_length
    // only_data_has_payload_flags / only_heartbeat_has_liveliness: the flag sets per struct.
    CHECK(SubmsgData_t::kNumFlags == 4 && SubmsgHeartbeat_t::kNumFlags == 3 &&
          SubmsgAcknack_t::kNumFlags == 2 && SubmsgGap_t::kNumFlags == 1);
    { SubmsgData_t d; d.dataFlag = true; d.keyFlag = true; d.inlineQosFlag = true; CHECK(d.headerFlags() == 0x0F); }
    { SubmsgHeartbeat_t hb; hb.livelinessFlag = true; CHECK(hb.headerFlags() == (BIT(0) | BIT(2))); }

    // § CDRMessage_t
    CDRMessage_t m;
    CHECK(!m.hasBuffer());                                  // new_buffer_null
    CHECK(m.w_pos == 0);                                    // new_pos_zero
    CHECK(m.length == 0);                                   // new_length_zero
    CHECK(m.max_size == RTPSMESSAGE_MAX_SIZE);              // new_max_size
    CHECK(m.msg_endian == BIGEND);                          // new_endian_big
    CHECK(m.w_pos <= m.max_size && m.length <= m.max_size); // new_pos_le_max, new_length_le_max
    CDRMessage_t d(16);
    const octet bytes[3] = {1, 2, 3};
    CDRMessageCreator::addData(&d, bytes, 3);
    const uint16_t pos = d.w_pos, len = d.length, cap = d.max_size;
    CHECK(d.dtorFrees() == 1);
    d.release();
    CHECK(!d.hasBuffer() && d.dtorFrees() == 0);            // destroy_buffer_null
    d.release();
    CHECK(!d.hasBuffer());                                  // destroy_idempotent
    CHECK(d.w_pos == pos && d.length == len && d.max_size == cap);  // destroy_keeps_scalars

    // intended copy constructor: scalars and the buffer content, NULL stays NULL.
    CDRMessage_t src(32);
    src.msg_endian = LITTLEEND;
    CDRMessageCreator::addData(&src, bytes, 3);
    src.length = 3;
    CDRMessage_t cp(src);
    CHECK(cp.w_pos == src.w_pos && cp.length == src.length && cp.max_size == src.max_size &&
          cp.msg_endian == src.msg_endian);                 // copy_preserves_scalars
    CHECK(cp.buffer == src.buffer && cp.hasBuffer() == src.hasBuffer());  // copy_eq
    cp.buffer[0] = 9;
    CHECK(src.buffer[0] == 1);                              // the copy owns its bytes
    CDRMessage_t empty(64);                                 // reserved, nothing written yet
    CDRMessage_t cpe(empty);
    CHECK(cpe.hasBuffer() == empty.hasBuffer() && cpe.buffer.empty());
    CDRMessage_t none;
    CDRMessage_t cpn(none);
    CHECK(!cpn.hasBuffer());
    CDRMessage_t as; as = src;
    CHECK(as.buffer == src.buffer && as.w_pos == src.w_pos && as.msg_endian == LITTLEEND);
    DONE();
}
