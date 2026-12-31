// Unit p3825877c06: one check block per row of .einsteinOS/port/p3825877c06.tsv.
#include <cstring>
#include <string>
#include <type_traits>

#include "check.hpp"
#include "moonds/rtps/Endpoint.hpp"
#include "moonds/rtps/Participant.hpp"
#include "moonds/rtps/RTPSWriter.hpp"
#include "moonds/rtps/rtps_messages.hpp"
#include "moonds/version.h"

using namespace moonds::rtps;

namespace {
GUID_t guidWithEntity(octet last) {
    GUID_t g;
    g.guidPrefix.value.fill(0x11);
    g.entityId.value[3] = last;
    return g;
}
}  // namespace

int main() {
    // Endpoint maps include/eprosimartps/Endpoint.h Endpoint
    {
        static_assert(std::has_virtual_destructor<Endpoint>::value, "Endpoint is a polymorphic base");
        LocatorList_t uni, multi;
        Endpoint e(guidWithEntity(0x02), WITH_KEY, RELIABLE, STATEFUL, uni, multi);
        CHECK(e.guid.entityId.value[3] == 0x02);
        CHECK(e.topicKind == WITH_KEY);
        CHECK(e.reliabilityKind == RELIABLE);
        CHECK(e.stateKind == STATEFUL);
        CHECK(e.unicastLocatorList.empty() && e.multicastLocatorList.empty());
    }
    // Participant maps include/eprosimartps/Participant.h Participant
    {
        static_assert(!std::is_copy_constructible<Participant>::value, "a Participant owns its socket");
        GuidPrefix_t prefix;
        prefix.value.fill(0x22);
        Participant p(prefix);
        CHECK(p.guidPrefix.value[0] == 0x22 && p.guidPrefix.value[11] == 0x22);
        // A null message is refused without touching the socket.
        Locator_t loc;
        CHECK(!p.sendSync(nullptr, nullptr, loc));
    }
    // RTPSWriter maps include/eprosimartps/RTPSWriter.h RTPSWriter
    {
        static_assert(std::is_base_of<Endpoint, RTPSWriter>::value, "a writer is an endpoint");
        LocatorList_t uni, multi;
        RTPSWriter w(guidWithEntity(0x03), NO_KEY, BEST_EFFORT, STATELESS, uni, multi, true, 10);
        CHECK(w.pushMode);
        CHECK(w.stateKind == STATELESS);
        InstanceHandle_t h;
        CacheChange_t c1 = w.new_change(ALIVE, std::vector<octet>{1, 2, 3}, h);
        CacheChange_t c2 = w.new_change(ALIVE, std::vector<octet>{4}, h);
        CHECK(c2.sequenceNumber.low == c1.sequenceNumber.low + 1);
        CHECK(w.lastChangeSequenceNumber.low == c2.sequenceNumber.low);
    }
    // WriterParams maps include/eprosimartps/RTPSWriter.h WriterParams
    {
        WriterParams defaults;
        CHECK(defaults.topicKind == NO_KEY);
        CHECK(defaults.reliabilityKind == BEST_EFFORT);
        CHECK(defaults.pushMode);
        CHECK(defaults.heartbeatPeriod.seconds == 3);
        WriterParams params;
        params.reliabilityKind = RELIABLE;
        params.pushMode = false;
        RTPSWriter w(guidWithEntity(0x04), params);
        CHECK(w.reliabilityKind == RELIABLE);
        CHECK(!w.pushMode);
        CHECK(w.nackResponseDelay.fraction == NACK_RESPONSE_DELAY_DEFAULT.fraction);
    }
    // VERSION_MAJOR maps include/eprosimartps/eprosimartps_version.h VERSION_MAJOR
    {
        static_assert(VERSION_MAJOR == 0, "VERSION_MAJOR is 0");
        CHECK(std::to_string(VERSION_MAJOR) == std::string(VERSION_STR).substr(0, 1));
    }
    // VERSION_MINOR maps include/eprosimartps/eprosimartps_version.h VERSION_MINOR
    {
        static_assert(VERSION_MINOR == 0, "VERSION_MINOR is 0");
        CHECK(std::to_string(VERSION_MINOR) == std::string(VERSION_STR).substr(2, 1));
    }
    // VERSION_RELEA maps include/eprosimartps/eprosimartps_version.h VERSION_RELEA
    {
        static_assert(VERSION_RELEA == 1, "VERSION_RELEA is 1");
        CHECK(std::to_string(VERSION_RELEA) == std::string(VERSION_STR).substr(4));
    }
    // VERSION_STR maps include/eprosimartps/eprosimartps_version.h VERSION_STR
    {
        CHECK(std::strcmp(VERSION_STR, "0.0.1") == 0);
        CHECK(std::to_string(VERSION_MAJOR) + "." + std::to_string(VERSION_MINOR) + "." +
              std::to_string(VERSION_RELEA) == VERSION_STR);
    }
    // Endianness_t maps include/eprosimartps/rtps_all.h Endianness_t
    {
        static_assert(sizeof(Endianness_t) == 1, "Endianness_t fits an octet");
        CHECK(LITTLEEND != BIGEND);
        CHECK(endianOfFlags(0x01) == LITTLEEND);
        CHECK(endianOfFlags(0x00) == BIGEND);
    }
    // @rows-end
    DONE();
}
