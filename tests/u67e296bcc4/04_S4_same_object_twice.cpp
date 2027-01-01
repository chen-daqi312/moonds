// Unit u67e296bcc4, DomainParticipantSingleton.lean: [S4] two consecutive getInstance calls return the same object.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
using moonds::rtps::DomainParticipant;
int main() {
    DomainParticipant* a = DomainParticipant::getInstance();
    DomainParticipant* b = DomainParticipant::getInstance();
    CHECK(a == b);
    DONE();
}
