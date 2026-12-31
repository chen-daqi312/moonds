// tests/test_ua2aac42baf_port.cpp - unit ua2aac42baf: 29 port-mapped definitions (one check per definition).
#include "moonds/rtps/CDRMessageCreator.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
#include "moonds/rtps/rtps_messages.hpp"
#include "check.hpp"
#include <type_traits>
using namespace moonds::rtps;
int main() {
    static_assert(std::is_class<CDRMessageCreator>::value,"CDRMessageCreator");
    static_assert(std::is_class<MessageReceiver>::value,"MessageReceiver");
    static_assert((ACKNACK) == 0x06,"ACKNACK");
    static_assert(std::is_class<CDRMessage_t>::value,"CDRMessage_t");
    static_assert((DATA) == 0x15,"DATA");
    static_assert((DATA_FRAG) == 0x16,"DATA_FRAG");
    static_assert((GAP) == 0x08,"GAP");
    static_assert((HEARTBEAT) == 0x07,"HEARTBEAT");
    static_assert((HEARTBEAT_FRAG) == 0x13,"HEARTBEAT_FRAG");
    static_assert(std::is_class<Header_t>::value,"Header_t");
    static_assert((INFO_DST) == 0x0e,"INFO_DST");
    static_assert((INFO_REPLY) == 0x0f,"INFO_REPLY");
    static_assert((INFO_REPLY_IP4) == 0x0d,"INFO_REPLY_IP4");
    static_assert((INFO_SRC) == 0x0c,"INFO_SRC");
    static_assert((INFO_TS) == 0x09,"INFO_TS");
    static_assert((NACK_FRAG) == 0x12,"NACK_FRAG");
    static_assert((PAD) == 0x01,"PAD");
    static_assert(std::is_class<SubmessageHeader_t>::value,"SubmessageHeader_t");
    static_assert(std::is_class<SubmsgAcknack_t>::value,"SubmsgAcknack_t");
    static_assert(std::is_class<SubmsgData_t>::value,"SubmsgData_t");
    static_assert(std::is_class<SubmsgGap_t>::value,"SubmsgGap_t");
    static_assert(std::is_class<SubmsgHeartbeat_t>::value,"SubmsgHeartbeat_t");
    static_assert(std::is_class<SubmsgInfoTS_t>::value,"SubmsgInfoTS_t");
    { CDRMessage_t m; SubmsgAcknack_t s; GuidPrefix_t g; CHECK(CDRMessageCreator::createMessageAcknack(&m,g,&s)); CHECK(m.buffer.size()>=RTPSMESSAGE_HEADER_SIZE); }
    { CDRMessage_t m; SubmsgAcknack_t s; CHECK(CDRMessageCreator::createSubmessageAcknack(&m,&s)); CHECK(!m.buffer.empty()); }
    { CDRMessage_t m; SubmsgGap_t s; GuidPrefix_t g; CHECK(CDRMessageCreator::createMessageGap(&m,g,&s)); CHECK(m.buffer.size()>=RTPSMESSAGE_HEADER_SIZE); }
    { CDRMessage_t m; SubmsgGap_t s; CHECK(CDRMessageCreator::createSubmessageGap(&m,&s)); CHECK(!m.buffer.empty()); }
    { CDRMessage_t m; SubmsgHeartbeat_t s; GuidPrefix_t g; CHECK(CDRMessageCreator::createMessageHeartbeat(&m,g,&s)); CHECK(m.buffer.size()>=RTPSMESSAGE_HEADER_SIZE); }
    { CDRMessage_t m; SubmsgHeartbeat_t s; CHECK(CDRMessageCreator::createSubmessageHeartbeat(&m,&s)); CHECK(!m.buffer.empty()); }
    DONE();
}
