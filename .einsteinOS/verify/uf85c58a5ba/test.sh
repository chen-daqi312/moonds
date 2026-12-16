#!/bin/bash
set -e
cd "$(dirname "$0")/../../.."

cat > /tmp/smoke_test_uf85c58a5ba.cpp << 'TESTEOF'
#include "moonds/CDRMessageCreator.h"
#include <cstdio>
#include <cstring>
#include <cassert>

using namespace moonds::rtps;

int main() {
    // 1. CDRMessageCreator type, constructor, destructor
    CDRMessageCreator creator;
    printf("PASS: CDRMessageCreator ctor/dtor\n");

    // 2. DEFAULT_ENDIAN const
    assert(DEFAULT_ENDIAN == LITTLEEND);
    printf("PASS: DEFAULT_ENDIAN == LITTLEEND\n");

    // 3. initCDRMsg
    CDRMessage_t msg;
    msg.buffer = nullptr;
    CDRMessageCreator::initCDRMsg(&msg, 64);
    assert(msg.w_pos == 0);
    assert(msg.max_size == 64);
    printf("PASS: initCDRMsg(msg,64)\n");

    CDRMessageCreator::initCDRMsg(&msg);
    assert(msg.max_size == RTPSMESSAGE_MAX_SIZE);
    printf("PASS: initCDRMsg(msg)\n");

    // 4. addData
    CDRMessageCreator::initCDRMsg(&msg, 32);
    octet data[] = {0x01, 0x02, 0x03};
    assert(CDRMessageCreator::addData(&msg, data, 3));
    assert(msg.w_pos == 3);
    assert(msg.buffer[0] == 0x01 && msg.buffer[1] == 0x02 && msg.buffer[2] == 0x03);
    printf("PASS: addData\n");

    // 5. addDataReversed
    CDRMessageCreator::initCDRMsg(&msg, 32);
    octet rdata[] = {0xAA, 0xBB, 0xCC};
    assert(CDRMessageCreator::addDataReversed(&msg, rdata, 3));
    assert(msg.buffer[0] == 0xCC && msg.buffer[1] == 0xBB && msg.buffer[2] == 0xAA);
    printf("PASS: addDataReversed\n");

    // 6. addOctet
    CDRMessageCreator::initCDRMsg(&msg, 32);
    assert(CDRMessageCreator::addOctet(&msg, 0x42));
    assert(msg.w_pos == 1 && msg.buffer[0] == 0x42);
    printf("PASS: addOctet\n");

    // 7. addUshort (default endian = little)
    CDRMessageCreator::initCDRMsg(&msg, 32);
    msg.msg_endian = DEFAULT_ENDIAN;
    assert(CDRMessageCreator::addUshort(&msg, 0x1234));
    assert(msg.buffer[0] == 0x34 && msg.buffer[1] == 0x12); // little-endian
    printf("PASS: addUshort (little endian)\n");

    // 8. addUshort (big endian)
    CDRMessageCreator::initCDRMsg(&msg, 32);
    msg.msg_endian = BIGEND;
    assert(CDRMessageCreator::addUshort(&msg, 0x1234));
    assert(msg.buffer[0] == 0x12 && msg.buffer[1] == 0x34); // big-endian
    printf("PASS: addUshort (big endian)\n");

    // 9. addEntityId (big endian)
    CDRMessageCreator::initCDRMsg(&msg, 32);
    msg.msg_endian = BIGEND;
    EntityId_t eid(0xA1, 0xB2, 0xC3, 0xD4);
    assert(CDRMessageCreator::addEntityId(&msg, &eid));
    assert(msg.buffer[0]==0xA1 && msg.buffer[1]==0xB2 && msg.buffer[2]==0xC3 && msg.buffer[3]==0xD4);
    printf("PASS: addEntityId (big)\n");

    // 10. addEntityId (little endian)
    CDRMessageCreator::initCDRMsg(&msg, 32);
    msg.msg_endian = LITTLEEND;
    assert(CDRMessageCreator::addEntityId(&msg, &eid));
    assert(msg.buffer[0]==0xD4 && msg.buffer[1]==0xC3 && msg.buffer[2]==0xB2 && msg.buffer[3]==0xA1);
    printf("PASS: addEntityId (little)\n");

    // 11. addParameter
    CDRMessageCreator::initCDRMsg(&msg, 128);
    msg.msg_endian = DEFAULT_ENDIAN;
    Parameter_t param;
    param.parameterId = 0x0050;
    param.length = 4;
    param.value[0] = 0x11; param.value[1] = 0x22; param.value[2] = 0x33; param.value[3] = 0x44;
    assert(CDRMessageCreator::addParameter(&msg, &param));
    assert(msg.w_pos == 8); // 2+2+4
    printf("PASS: addParameter\n");

    // 12. appendMsg
    CDRMessage_t msg2;
    msg2.buffer = nullptr;
    CDRMessageCreator::initCDRMsg(&msg, 64);
    CDRMessageCreator::initCDRMsg(&msg2, 64);
    CDRMessageCreator::addOctet(&msg2, 0xEE);
    CDRMessageCreator::addOctet(&msg2, 0xFF);
    assert(CDRMessageCreator::appendMsg(&msg, &msg2));
    assert(msg.w_pos == 2 && msg.buffer[0] == 0xEE && msg.buffer[1] == 0xFF);
    printf("PASS: appendMsg\n");

    // 13. createHeader
    CDRMessageCreator::initCDRMsg(&msg, 64);
    Header_t hdr;
    hdr.version.m_major = 2; hdr.version.m_minor = 1;
    hdr.vendorId.value[0] = 0x01; hdr.vendorId.value[1] = 0x0F;
    memset(hdr.guidPrefix, 0xAB, 12);
    assert(CDRMessageCreator::createHeader(&msg, &hdr));
    assert(msg.w_pos == 20);
    assert(msg.buffer[0]=='R' && msg.buffer[1]=='T' && msg.buffer[2]=='P' && msg.buffer[3]=='S');
    assert(msg.buffer[4]==2 && msg.buffer[5]==1);
    assert(msg.buffer[6]==0x01 && msg.buffer[7]==0x0F);
    printf("PASS: createHeader\n");

    // 14. createSubmessageHeader
    CDRMessageCreator::initCDRMsg(&msg, 64);
    msg.msg_endian = LITTLEEND;
    SubmessageHeader_t smh;
    smh.submessageId = 0x15;
    memset(smh.flags, 0, sizeof(smh.flags));
    smh.flags[0] = true; smh.flags[2] = true;
    assert(CDRMessageCreator::createSubmessageHeader(&msg, &smh, 100));
    assert(msg.w_pos == 4);
    assert(msg.buffer[0] == 0x15);
    assert(msg.buffer[1] == 0x05); // bits 0 and 2 set = 0b00000101 = 5
    printf("PASS: createSubmessageHeader\n");

    // buffer overflow test
    CDRMessageCreator::initCDRMsg(&msg, 2);
    assert(!CDRMessageCreator::addData(&msg, data, 3)); // 3 > 2
    printf("PASS: buffer overflow rejected\n");

    if (msg2.buffer) free(msg2.buffer);
    msg2.buffer = nullptr;

    printf("ALL SMOKE TESTS PASSED\n");
    return 0;
}
TESTEOF

g++ -std=c++14 -Wall -Wextra -I include -o /tmp/smoke_test_uf85c58a5ba src/cpp/CDRMessageCreator.cpp /tmp/smoke_test_uf85c58a5ba.cpp
/tmp/smoke_test_uf85c58a5ba
echo "test: all smoke tests passed"

