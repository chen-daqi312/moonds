// Unit ubf7365a761, DomainParticipantSingleton.lean [S2]: the first getInstance allocates an object whose
// counter starts at 0, sets the flag and returns that object.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
#include <set>
#include <vector>
using moonds::rtps::DomainParticipant;
int main() {
    DomainParticipant* p = DomainParticipant::getInstance();
    CHECK(p != nullptr);
    CHECK(DomainParticipant::instanceFlag);
    CHECK(DomainParticipant::single == p);
    CHECK(p->getNewId() == 1u);  // counter was 0
    DONE();
}
