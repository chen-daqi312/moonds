// moonds — CDRMessage_t lifecycle and raw appends.
#include "moonds/rtps/CDRMessageCreator.hpp"

#include <algorithm>

namespace moonds {
namespace rtps {

// initCDRMsg(msg, size): an empty buffer of that byte size, keeping the byte order.
bool CDRMessageCreator::initCDRMsg(CDRMessage_t* msg, uint32_t size) {
    msg->buffer.clear();
    msg->buffer.reserve(size);
    msg->w_pos = 0;
    msg->max_size = storeU16(size);
    return true;
}

// initCDRMsg(msg): the same with RTPSMESSAGE_MAX_SIZE.
bool CDRMessageCreator::initCDRMsg(CDRMessage_t* msg) { return initCDRMsg(msg, RTPSMESSAGE_MAX_SIZE); }

// addData: appends n bytes at w_pos iff they fit; bytes already written are untouched.
bool CDRMessageCreator::addData(CDRMessage_t* msg, const octet* data, uint32_t length) {
    if (static_cast<uint64_t>(msg->w_pos) + length > msg->max_size) return false;
    msg->buffer.insert(msg->buffer.end(), data, data + length);
    msg->w_pos += length;
    return true;
}

// addDataReversed: appends n bytes in reverse order.
bool CDRMessageCreator::addDataReversed(CDRMessage_t* msg, const octet* data, uint32_t length) {
    std::vector<octet> r(data, data + length);
    std::reverse(r.begin(), r.end());
    return addData(msg, r.data(), length);
}

// appendMsg(a, b): appends b's written bytes to a.
bool CDRMessageCreator::appendMsg(CDRMessage_t* first, const CDRMessage_t* second) {
    return addData(first, second->buffer.data(), second->w_pos);
}

}  // namespace rtps
}  // namespace moonds
