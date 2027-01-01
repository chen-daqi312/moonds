// Unit ubf7365a761, DomainParticipantSingleton.lean [S7]: successive ids are 1, 2, ..., n: strictly increasing, pairwise distinct.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
#include <set>
#include <vector>
using moonds::rtps::DomainParticipant;
int main() {
    DomainParticipant* p = DomainParticipant::getInstance();
    std::set<uint32_t> seen;
    for (uint32_t i = 1; i <= 100; ++i) {
        uint32_t id = p->getNewId();
        CHECK(id == i);
        CHECK(seen.insert(id).second);
    }
    CHECK(seen.size() == 100u);
    DONE();
}
