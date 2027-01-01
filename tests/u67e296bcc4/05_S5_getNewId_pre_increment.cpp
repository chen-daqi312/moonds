// Unit u67e296bcc4, DomainParticipantSingleton.lean: [S5] getNewId pre-increments the counter and returns the new value.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
using moonds::rtps::DomainParticipant;
int main() {
    DomainParticipant* p = DomainParticipant::getInstance();
    CHECK(p->getNewId() == 1u);
    CHECK(p->getNewId() == 2u);
    CHECK(p->getNewId() == 3u);
    DONE();
}
