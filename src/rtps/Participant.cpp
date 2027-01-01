// moonds — Participant (clean-room; RTPS 2.1 §8.5).
#include "moonds/rtps/Participant.hpp"

#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>

#include <algorithm>
#include <cstring>

#include "moonds/rtps_error_codes.h"

namespace moonds {
namespace rtps {

Participant::Participant(const GuidPrefix_t& prefix) : guidPrefix(prefix), sendSocket(-1) {
    // A failed socket() leaves the participant closed; sendSync then reports false.
    sendSocket = ::socket(AF_INET, SOCK_DGRAM, 0);
}

Participant::~Participant() {
    // Endpoints that outlive the participant must not point at it.
    for (Endpoint* e : writerList)
        if (e->participant == this) e->participant = nullptr;
    for (Endpoint* e : readerList)
        if (e->participant == this) e->participant = nullptr;
    if (sendSocket >= 0) {
        ::close(sendSocket);
        sendSocket = -1;
    }
}

bool Participant::sendSync(const CDRMessage_t* msg, Endpoint* /*pend*/, const Locator_t& destination) {
    if (msg == nullptr || msg->buffer.empty() || destination.kind != LOCATOR_KIND_UDPv4 ||
        destination.port > 65535u)
        return false;
    std::lock_guard<std::mutex> lock(sendMutex);
    if (sendSocket < 0) return false;
    sockaddr_in to;
    std::memset(&to, 0, sizeof(to));
    to.sin_family = AF_INET;
    to.sin_port = htons(static_cast<uint16_t>(destination.port));
    // A UDPv4 locator keeps the IPv4 address in the last four of its sixteen octets.
    std::memcpy(&to.sin_addr, &destination.address[12], 4);
    const ssize_t n = ::sendto(sendSocket, msg->buffer.data(), msg->buffer.size(), 0,
                               reinterpret_cast<const sockaddr*>(&to), sizeof(to));
    return n == static_cast<ssize_t>(msg->buffer.size());
}

bool Participant::isWriterKind(const Endpoint& e) {
    const octet k = e.guid.entityId.value[3] & 0x0F;
    return k == 0x02 || k == 0x03;
}

bool Participant::isReaderKind(const Endpoint& e) {
    const octet k = e.guid.entityId.value[3] & 0x0F;
    return k == 0x04 || k == 0x07;
}

int Participant::addWriter(Endpoint* w) {
    if (w == nullptr || !isWriterKind(*w)) return ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE;
    writerList.push_back(w);
    w->participant = this;
    return 0;
}

int Participant::addReader(Endpoint* r) {
    if (r == nullptr || !isReaderKind(*r)) return ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE;
    readerList.push_back(r);
    r->participant = this;
    return 0;
}

StatelessWriter::SendFn Participant::senderFor(Endpoint* writer) {
    return [this, writer](const Locator_t& l, const CDRMessage_t& m) { return sendSync(&m, writer, l); };
}

int addEndpoint(ListenThread& t, Endpoint* e, char type) {
    // Only 'W' and 'R' are endpoint types; anything else is the incorrect-endpoint-type error.
    if (e == nullptr) return ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE;
    if (type == 'W') { t.assocWriters.push_back(e); return 0; }
    if (type == 'R') { t.assocReaders.push_back(e); return 0; }
    return ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE;
}
ListenThread* Participant::addNewListenThread(const Locator_t& loc, Endpoint* e, char type) {
    if (type != 'W' && type != 'R') return nullptr;
    // A new thread listens on exactly this locator and has the endpoint attached (newThread_spec).
    std::unique_ptr<ListenThread> t(new ListenThread());
    t->locList.push_back(loc);
    if (addEndpoint(*t, e, type) != 0) return nullptr;
    threadListenList.push_back(std::move(t));
    return threadListenList.back().get();
}
int Participant::assignEnpointToListenThreads(Endpoint* e, char type) {
    if (e == nullptr || (type != 'W' && type != 'R')) return ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE;
    // Unicast locators first, then multicast (assignAll over the concatenated list).
    LocatorList_t locs = e->unicastLocatorList;
    locs.insert(locs.end(), e->multicastLocatorList.begin(), e->multicastLocatorList.end());
    for (const Locator_t& loc : locs) {
        bool found = false;
        // Every thread already on this locator gets the endpoint (assignLoc); none are created then.
        for (auto& t : threadListenList) {
            if (std::find(t->locList.begin(), t->locList.end(), loc) != t->locList.end()) {
                addEndpoint(*t, e, type);
                found = true;
            }
        }
        if (!found) addNewListenThread(loc, e, type);
    }
    return 0;
}
StatelessWriter* Participant::createStatelessWriter(const GUID_t& guid, const WriterParams& params) {
    // Initialised from its parameters before being attached (createStatelessWriter_spec).
    std::unique_ptr<StatelessWriter> w(new StatelessWriter(guid, params));
    StatelessWriter* raw = w.get();
    if (addWriter(raw) != 0) return nullptr;
    raw->send_fn = senderFor(raw);
    if (assignEnpointToListenThreads(raw, 'W') != 0) {
        writerList.pop_back();
        return nullptr;
    }
    ownedEndpoints.push_back(std::move(w));
    return raw;
}
StatelessWriter* Participant::createStatelessWriter(const WriterParams& params) {
    const uint32_t id = idCounterValue + 1;
    GUID_t guid;
    guid.guidPrefix = guidPrefix;
    guid.entityId.value[0] = static_cast<octet>((id >> 16) & 0xFF);
    guid.entityId.value[1] = static_cast<octet>((id >> 8) & 0xFF);
    guid.entityId.value[2] = static_cast<octet>(id & 0xFF);
    guid.entityId.value[3] = 0x03;  // entityKind: writer with key
    StatelessWriter* w = createStatelessWriter(guid, params);
    if (w != nullptr) idCounterValue = id;  // only a registered writer consumes an id
    return w;
}
bool Participant::isServed(const Endpoint* e, char type, const Locator_t& loc) const {
    if (e == nullptr || (type != 'W' && type != 'R')) return false;
    for (const auto& t : threadListenList) {
        if (std::find(t->locList.begin(), t->locList.end(), loc) == t->locList.end()) continue;
        const std::vector<Endpoint*>& set = type == 'W' ? t->assocWriters : t->assocReaders;
        if (std::find(set.begin(), set.end(), e) != set.end()) return true;
    }
    return false;
}
bool Participant::allLocatorsServed(const Endpoint* e, char type) const {
    if (e == nullptr) return false;
    for (const Locator_t& l : e->unicastLocatorList)
        if (!isServed(e, type, l)) return false;
    for (const Locator_t& l : e->multicastLocatorList)
        if (!isServed(e, type, l)) return false;
    return true;
}
bool Participant::removeEndpoint(const GUID_t& guid) {
    auto matches = [&guid](const Endpoint* e) { return e->guid == guid; };
    const bool wasWriter = std::any_of(writerList.begin(), writerList.end(), matches);
    const bool wasReader = std::any_of(readerList.begin(), readerList.end(), matches);
    // Absent: false, nothing changes (removeEp_absent).
    if (!wasWriter && !wasReader) return false;
    // The removed endpoints no longer belong to this participant.
    for (Endpoint* e : writerList)
        if (matches(e) && e->participant == this) e->participant = nullptr;
    for (Endpoint* e : readerList)
        if (matches(e) && e->participant == this) e->participant = nullptr;
    writerList.erase(std::remove_if(writerList.begin(), writerList.end(), matches), writerList.end());
    readerList.erase(std::remove_if(readerList.begin(), readerList.end(), matches), readerList.end());
    // Detach everywhere by filtering, then close threads left with no writer and no reader.
    for (auto& t : threadListenList) {
        t->assocWriters.erase(std::remove_if(t->assocWriters.begin(), t->assocWriters.end(), matches), t->assocWriters.end());
        t->assocReaders.erase(std::remove_if(t->assocReaders.begin(), t->assocReaders.end(), matches), t->assocReaders.end());
    }
    threadListenList.erase(std::remove_if(threadListenList.begin(), threadListenList.end(),
                                          [](const std::unique_ptr<ListenThread>& t) { return !t->live(); }),
                           threadListenList.end());
    ownedEndpoints.erase(std::remove_if(ownedEndpoints.begin(), ownedEndpoints.end(),
                                        [&guid](const std::unique_ptr<Endpoint>& e) { return e->guid == guid; }),
                         ownedEndpoints.end());
    return true;
}
}  // namespace rtps
}  // namespace moonds
