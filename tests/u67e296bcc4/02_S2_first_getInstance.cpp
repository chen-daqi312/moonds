// Unit u67e296bcc4, DomainParticipantSingleton.lean: [S2] the first getInstance allocates an object, sets the flag and returns it.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
using moonds::rtps::DomainParticipant;
int main() {
    DomainParticipant* p = DomainParticipant::getInstance();
    CHECK(p != nullptr);
    CHECK(DomainParticipant::instanceFlag == true);
    CHECK(DomainParticipant::single == p);
    CHECK(p->getNewId() == 1u);  // the counter of the new object started at 0
    DONE();
}
