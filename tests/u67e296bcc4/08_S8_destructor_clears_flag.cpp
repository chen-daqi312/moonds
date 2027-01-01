// Unit u67e296bcc4, DomainParticipantSingleton.lean: [S8] the destructor clears the flag (the port does not leave the pointer dangling).
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
#include <set>
using moonds::rtps::DomainParticipant;
int main() {
    DomainParticipant* p = DomainParticipant::getInstance();
    CHECK(DomainParticipant::instanceFlag);
    delete p;
    CHECK(DomainParticipant::instanceFlag == false);
    CHECK(DomainParticipant::single == nullptr);
    DONE();
}
