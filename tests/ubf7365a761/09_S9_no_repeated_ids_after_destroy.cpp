// Unit ubf7365a761, DomainParticipantSingleton.lean [S9]: after destruction getInstance allocates a fresh object;
// the reference restarts its counter (ids repeat), the port continues after the retired ids.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
#include <set>
#include <vector>
using moonds::rtps::DomainParticipant;
int main() {
    std::set<uint32_t> seen;
    for (int round = 0; round < 3; ++round) {
        DomainParticipant* p = DomainParticipant::getInstance();
        CHECK(p != nullptr && DomainParticipant::instanceFlag);
        for (int i = 0; i < 5; ++i) CHECK(seen.insert(p->getNewId()).second);
        delete p;
        CHECK(!DomainParticipant::instanceFlag);
    }
    CHECK(seen.size() == 15u);
    DONE();
}
