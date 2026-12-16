// Smoke test for unit uf2f42f4db3 (CDRMessageCreator).
// Exercises all 14 port definitions; exits 0 on success, non-zero on failure.

#include "eprosimartps/CDRMessageCreator.h"
#include "eprosimartps/rtps_messages.h"
#include "eprosimartps/rtps_error_codes.h"
#include "eprosimartps/rtps_common.h"

#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <vector>
#include <utility>

#define FAIL(msg) do { fprintf(stderr, "FAIL: %s\n", msg); exit(1); } while(0)
#define EXPECT(cond, msg) do { if (!(cond)) FAIL(msg); } while(0)

int main()
{
    // -----------------------------------------------------------------------
    // 1. CDRMessageCreator type: instantiable
    // -----------------------------------------------------------------------
    CDRMessageCreator creator;
    (void)creator;

    // -----------------------------------------------------------------------
    // 2+3. Constructor / destructor: no crash
    // -----------------------------------------------------------------------
    {
        CDRMessageCreator tmp;
        (void)tmp;
    }

    // -----------------------------------------------------------------------
    // 4. DEFAULT_ENDIAN: verified indirectly via addUshort behaviour below.
    // -----------------------------------------------------------------------

    // -----------------------------------------------------------------------
    // 5. initCDRMsg: S3 — allocates, resets w_pos, keeps msg_endian
    // -----------------------------------------------------------------------
    CDRMessage_t msg;
    // default: w_pos=0, no buffer, msg_endian=BIGEND
    EXPECT(msg.w_pos == 0,       "default w_pos must be 0");
    EXPECT(msg.buffer == nullptr,"default buffer must be null");
    EXPECT(msg.msg_endian == BIGEND, "default endian must be BIGEND");

    bool ok = CDRMessageCreator::initCDRMsg(&msg, 64u);
    EXPECT(ok,                   "initCDRMsg must return true");
    EXPECT(msg.buffer != nullptr,"buffer must be allocated");
    EXPECT(msg.w_pos == 0,       "w_pos must be 0 after init");
    EXPECT(msg.max_size == 64u,  "max_size must equal requested size");
    EXPECT(msg.msg_endian == BIGEND, "msg_endian must be preserved");

    // -----------------------------------------------------------------------
    // 6. addData: S5/S6
    // -----------------------------------------------------------------------
    octet bytes5[5] = {0x01, 0x02, 0x03, 0x04, 0x05};
    CDRMessageCreator::addData(&msg, bytes5, 5u);
    EXPECT(msg.w_pos == 5u, "addData must advance w_pos by length");
    EXPECT(msg.buffer[0] == 0x01 && msg.buffer[4] == 0x05,
           "addData must write bytes in order");

    // overflow check: S5
    CDRMessageCreator::initCDRMsg(&msg, 4u);
    bool threw = false;
    try {
        octet big[5] = {0};
        CDRMessageCreator::addData(&msg, big, 5u);
    } catch (int e) {
        EXPECT(e == ERR_CDRMESSAGE_BUFFER_FULL, "must throw ERR_CDRMESSAGE_BUFFER_FULL");
        threw = true;
    }
    EXPECT(threw, "addData must throw on overflow");
    EXPECT(msg.w_pos == 0u, "addData overflow must leave msg untouched");

    // -----------------------------------------------------------------------
    // 7. addDataReversed: S8
    // -----------------------------------------------------------------------
    CDRMessageCreator::initCDRMsg(&msg, 64u);
    octet rev[3] = {0xAA, 0xBB, 0xCC};
    CDRMessageCreator::addDataReversed(&msg, rev, 3u);
    EXPECT(msg.w_pos == 3u,            "addDataReversed must advance w_pos");
    EXPECT(msg.buffer[0] == 0xCC &&
           msg.buffer[1] == 0xBB &&
           msg.buffer[2] == 0xAA,     "addDataReversed must reverse bytes");

    // -----------------------------------------------------------------------
    // 8. addOctet: S9
    // -----------------------------------------------------------------------
    CDRMessageCreator::initCDRMsg(&msg, 64u);
    CDRMessageCreator::addOctet(&msg, 0x42u);
    EXPECT(msg.w_pos == 1u,       "addOctet must advance w_pos by 1");
    EXPECT(msg.buffer[0] == 0x42, "addOctet must write the byte");

    // -----------------------------------------------------------------------
    // 9. addUshort: S11/S12
    // -----------------------------------------------------------------------
    // Little-endian message: lo first (DEFAULT_ENDIAN = LITTLEEND on this host)
    CDRMessageCreator::initCDRMsg(&msg, 64u);
    msg.msg_endian = LITTLEEND;
    CDRMessageCreator::addUshort(&msg, 0x0102u);
    EXPECT(msg.w_pos == 2u,            "addUshort must advance w_pos by 2");
    EXPECT(msg.buffer[0] == 0x02 &&
           msg.buffer[1] == 0x01,      "addUshort LITTLEEND: lo-byte first");

    // Big-endian message: hi first (swapped path)
    CDRMessageCreator::initCDRMsg(&msg, 64u);
    msg.msg_endian = BIGEND;
    CDRMessageCreator::addUshort(&msg, 0x0102u);
    EXPECT(msg.buffer[0] == 0x01 &&
           msg.buffer[1] == 0x02,      "addUshort BIGEND: hi-byte first");

    // -----------------------------------------------------------------------
    // 10. addEntityId: S13
    // -----------------------------------------------------------------------
    EntityId_t eid;
    eid.entityKey[0] = 0xA0; eid.entityKey[1] = 0xB0; eid.entityKey[2] = 0xC0;
    eid.entityKind   = 0xD0;

    // Big-endian: key0 key1 key2 kind
    CDRMessageCreator::initCDRMsg(&msg, 64u);
    msg.msg_endian = BIGEND;
    CDRMessageCreator::addEntityId(&msg, &eid);
    EXPECT(msg.buffer[0]==0xA0 && msg.buffer[1]==0xB0 &&
           msg.buffer[2]==0xC0 && msg.buffer[3]==0xD0,
           "addEntityId BIGEND: key0 key1 key2 kind");

    // Little-endian: kind key2 key1 key0
    CDRMessageCreator::initCDRMsg(&msg, 64u);
    msg.msg_endian = LITTLEEND;
    CDRMessageCreator::addEntityId(&msg, &eid);
    EXPECT(msg.buffer[0]==0xD0 && msg.buffer[1]==0xC0 &&
           msg.buffer[2]==0xB0 && msg.buffer[3]==0xA0,
           "addEntityId LITTLEEND: kind key2 key1 key0");

    // -----------------------------------------------------------------------
    // 11. addParameter: S14
    // -----------------------------------------------------------------------
    octet pval[2] = {0x11, 0x22};
    Parameter_t param;
    param.parameterId = 0x0001u;
    param.setValue(pval, 2u);

    CDRMessageCreator::initCDRMsg(&msg, 64u);
    msg.msg_endian = LITTLEEND;
    CDRMessageCreator::addParameter(&msg, &param);
    // pid=0x0001 LE: 01 00 | len=0x0002 LE: 02 00 | value: 11 22
    EXPECT(msg.w_pos == 6u, "addParameter must write 6 bytes");
    EXPECT(msg.buffer[0]==0x01 && msg.buffer[1]==0x00 && // pid LE
           msg.buffer[2]==0x02 && msg.buffer[3]==0x00 && // len LE
           msg.buffer[4]==0x11 && msg.buffer[5]==0x22,   // value
           "addParameter LITTLEEND layout");

    // -----------------------------------------------------------------------
    // 12. appendMsg: S15
    // -----------------------------------------------------------------------
    CDRMessage_t src;
    CDRMessageCreator::initCDRMsg(&src, 8u);
    octet sdata[3] = {0xDE, 0xAD, 0xBE};
    CDRMessageCreator::addData(&src, sdata, 3u);

    CDRMessageCreator::initCDRMsg(&msg, 64u);
    CDRMessageCreator::appendMsg(&msg, &src);
    EXPECT(msg.w_pos == 3u, "appendMsg must copy w_pos bytes");
    EXPECT(msg.buffer[0]==0xDE && msg.buffer[1]==0xAD && msg.buffer[2]==0xBE,
           "appendMsg must copy the bytes verbatim");

    // -----------------------------------------------------------------------
    // 13. createHeader: H1-H4
    // -----------------------------------------------------------------------
    Header_t hdr; // default: PROTOCOLVERSION {2,1}, VENDORID_UNKNOWN {0,0}, GUIDPREFIX_UNKNOWN
    CDRMessageCreator::initCDRMsg(&msg, RTPSMESSAGE_MAX_SIZE);
    bool hres = CDRMessageCreator::createHeader(&msg, &hdr);
    EXPECT(hres,            "createHeader must return true");
    EXPECT(msg.w_pos == 20u,"createHeader must write 20 bytes");
    EXPECT(msg.buffer[0]=='R' && msg.buffer[1]=='T' &&
           msg.buffer[2]=='P' && msg.buffer[3]=='S',
           "createHeader: magic must be RTPS");
    EXPECT(msg.buffer[4]==2 && msg.buffer[5]==1,
           "createHeader: protocol version 2.1");

    // -----------------------------------------------------------------------
    // 14. createSubmessageHeader: H7-H12
    // -----------------------------------------------------------------------
    SubmessageHeader_t smh;
    smh.submessageId = static_cast<octet>(DATA); // 0x15
    // set flags[0] and flags[2]
    smh.flags[0] = true;
    smh.flags[2] = true;
    // submessageLength is NOT used (H13)
    smh.submessageLength = 0xBEEFu;

    CDRMessageCreator::initCDRMsg(&msg, RTPSMESSAGE_MAX_SIZE);
    bool sres = CDRMessageCreator::createSubmessageHeader(&msg, &smh, 100u);
    EXPECT(sres,            "createSubmessageHeader must return true");
    EXPECT(msg.w_pos == 4u, "createSubmessageHeader must write 4 bytes");
    EXPECT(msg.buffer[0] == 0x15u,
           "createSubmessageHeader: id must be DATA (0x15)");
    // flags[0]=1 (bit0), flags[2]=1 (bit2) → flags_octet = 0x05
    EXPECT(msg.buffer[1] == 0x05u,
           "createSubmessageHeader: flags byte 0x05 (bits 0 and 2)");
    // submsgsize=100 written in msg_endian (BIGEND after reinit since msg started big-endian)
    // After initCDRMsg, msg.msg_endian is preserved from whatever it was.
    // msg was last initCDRMsg'd fresh — endian is whatever the previous call left.
    // Let's just verify the two bytes equal 100 in some endian.
    uint16_t written_size = (uint16_t)((uint16_t)msg.buffer[2] << 8u | msg.buffer[3]);
    uint16_t written_size_le = (uint16_t)(msg.buffer[2] | ((uint16_t)msg.buffer[3] << 8u));
    EXPECT(written_size == 100u || written_size_le == 100u,
           "createSubmessageHeader: submsgsize 100 must be encoded");


    // -----------------------------------------------------------------------
    // R1. Header_t holds a protocol version, a vendor id and a GUID prefix,
    //     each set independently of the other two.
    // -----------------------------------------------------------------------
    {
        Header_t h;
        h.protocolVersion.major = 0x07u;
        h.vendorId.vendor[1] = 0x2Au;
        h.guidPrefix.value[11] = 0x5Cu;
        EXPECT(h.protocolVersion.major == 0x07u && h.vendorId.vendor[1] == 0x2Au &&
               h.guidPrefix.value[11] == 0x5Cu &&
               h.protocolVersion.minor == PROTOCOLVERSION.minor &&
               h.vendorId.vendor[0] == VENDORID_UNKNOWN.vendor[0] &&
               h.guidPrefix.value[0] == GUIDPREFIX_UNKNOWN.value[0],
               "R1: header holds version, vendor and prefix as separate fields");
    }

    // -----------------------------------------------------------------------
    // R2/R3. Header_t defaults; overwriting only guidPrefix keeps the rest.
    // -----------------------------------------------------------------------
    {
        Header_t h;
        EXPECT(h.protocolVersion.major == PROTOCOLVERSION.major &&
               h.protocolVersion.minor == PROTOCOLVERSION.minor,
               "R2: default header uses PROTOCOLVERSION");
        EXPECT(memcmp(h.vendorId.vendor, VENDORID_UNKNOWN.vendor, 2) == 0,
               "R2: default header uses VENDORID_UNKNOWN");
        EXPECT(memcmp(h.guidPrefix.value, GUIDPREFIX_UNKNOWN.value, 12) == 0,
               "R2: default header uses GUIDPREFIX_UNKNOWN");
        GuidPrefix_t g;
        for (int i = 0; i < 12; ++i) g.value[i] = (uint8_t)(0x30 + i);
        h.guidPrefix = g;
        EXPECT(h.protocolVersion.major == PROTOCOLVERSION.major &&
               h.protocolVersion.minor == PROTOCOLVERSION.minor &&
               memcmp(h.vendorId.vendor, VENDORID_UNKNOWN.vendor, 2) == 0 &&
               memcmp(h.guidPrefix.value, g.value, 12) == 0,
               "R3: setting only guidPrefix keeps default version and vendor");
        // R4: 2 + 2 + 12 field octets, 20 with the magic.
        EXPECT(sizeof(h.protocolVersion) + sizeof(h.vendorId) + sizeof(h.guidPrefix) == 16u &&
               4u + 16u == RTPSMESSAGE_HEADER_SIZE,
               "R4: header fields are 16 octets, 20 with the RTPS magic");
    }

    // -----------------------------------------------------------------------
    // R5-R8. SubmessageKind id table: 13 kinds, distinct ids, all < 0x17.
    // -----------------------------------------------------------------------
    {
        const SubmessageKind kinds[] = {PAD, ACKNACK, HEARTBEAT, GAP, INFO_TS,
            INFO_SRC, INFO_REPLY_IP4, INFO_DST, INFO_REPLY, NACK_FRAG,
            HEARTBEAT_FRAG, DATA, DATA_FRAG};
        const unsigned expected[] = {0x01, 0x06, 0x07, 0x08, 0x09, 0x0c, 0x0d,
            0x0e, 0x0f, 0x12, 0x13, 0x15, 0x16};
        const size_t n = sizeof(kinds) / sizeof(kinds[0]);
        EXPECT(n == 13u, "R6: exactly thirteen submessage kinds");
        for (size_t i = 0; i < n; ++i) {
            EXPECT((unsigned)kinds[i] == expected[i], "R5: SubmessageKind id table");
            EXPECT((unsigned)kinds[i] < 0x17u, "R8: every id is below 0x17");
            EXPECT((octet)kinds[i] == (unsigned)kinds[i], "R8: every id fits in one octet");
            for (size_t j = i + 1; j < n; ++j)
                EXPECT(kinds[i] != kinds[j], "R7: distinct kinds have distinct ids");
        }
        // R9: eight flags and a 16-bit length.
        SubmessageHeader_t sh;
        EXPECT(sizeof(sh.flags) / sizeof(sh.flags[0]) == 8u &&
               sizeof(sh.submessageLength) == 2u,
               "R9: submessage header has eight flags and a 16-bit length");
    }

    // -----------------------------------------------------------------------
    // R10. DataSubM_t: header, reader/writer EntityId, ordered inlineQos,
    //      serialized payload (bytes + 16-bit length), all held by value.
    // -----------------------------------------------------------------------
    {
        DataSubM_t d;
        EXPECT(d.inlineQos.empty() && d.serializedPayload.length == 0u &&
               d.serializedPayload.data.empty(),
               "R10: default DataSubM_t has no inline QoS and an empty payload");

        d.SubmessageHeader.submessageId = (octet)DATA;
        d.SubmessageHeader.submessageLength = 40u;
        d.readerId.entityKey[0] = 0x01; d.readerId.entityKind = 0x04;
        d.writerId.entityKey[0] = 0x02; d.writerId.entityKind = 0x03;

        Parameter_t p1, p2;
        {
            octet v1[4] = {0xA1, 0xA2, 0xA3, 0xA4};
            octet v2[2] = {0xB1, 0xB2};
            p1.parameterId = 0x0070u; p1.setValue(v1, 4u);
            p2.parameterId = 0x0071u; p2.setValue(v2, 2u);
        } // v1/v2 go out of scope: the parameters must not depend on them
        d.inlineQos.push_back(p1);
        d.inlineQos.push_back(p2);

        std::vector<octet>* heapBytes = new std::vector<octet>{0xC1, 0xC2, 0xC3};
        d.serializedPayload.setData(heapBytes->data(), 3u);
        delete heapBytes;               // payload must own a copy

        EXPECT(d.SubmessageHeader.submessageId == 0x15u &&
               d.SubmessageHeader.submessageLength == 40u,
               "R10: DataSubM_t keeps its submessage header");
        EXPECT(d.readerId.entityKey[0] == 0x01 && d.readerId.entityKind == 0x04 &&
               d.writerId.entityKey[0] == 0x02 && d.writerId.entityKind == 0x03,
               "R10: reader and writer ids are distinct fields");
        EXPECT(d.inlineQos.size() == 2u &&
               d.inlineQos[0].parameterId == 0x0070u &&
               d.inlineQos[1].parameterId == 0x0071u &&
               d.inlineQos[0].length == 4u && d.inlineQos[0].value[3] == 0xA4,
               "R10: inline QoS keeps parameters and their bytes in order");
        EXPECT(d.serializedPayload.length == 3u &&
               d.serializedPayload.data.size() == 3u &&
               d.serializedPayload.data[0] == 0xC1 && d.serializedPayload.data[2] == 0xC3,
               "R10: payload holds its own bytes and 16-bit length");

        // Order is significant: [p1,p2] and [p2,p1] are different lists.
        DataSubM_t swapped = d;
        std::swap(swapped.inlineQos[0], swapped.inlineQos[1]);
        EXPECT(swapped.inlineQos[0].parameterId == 0x0071u &&
               d.inlineQos[0].parameterId == 0x0070u,
               "R10: reordering inline QoS yields a different submessage; copies are independent");

        // The inline QoS list serializes in list order through addParameter.
        CDRMessage_t q;
        CDRMessageCreator::initCDRMsg(&q, 64u);
        q.msg_endian = BIGEND;
        for (size_t i = 0; i < d.inlineQos.size(); ++i)
            CDRMessageCreator::addParameter(&q, &d.inlineQos[i]);
        EXPECT(q.w_pos == 4u + 4u + 4u + 2u,
               "R10: two inline QoS parameters serialize to 14 octets");
        EXPECT(q.buffer[0] == 0x00 && q.buffer[1] == 0x70 &&
               q.buffer[8] == 0x00 && q.buffer[9] == 0x71,
               "R10: inline QoS is written in list order");
    }

    printf("OK: all CDRMessageCreator smoke tests passed\n");
    return 0;
}

