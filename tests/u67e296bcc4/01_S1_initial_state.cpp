// Unit u67e296bcc4, DomainParticipantSingleton.lean: [S1] before any call the flag is false and the pointer is NULL.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
using moonds::rtps::DomainParticipant;
int main() {
    CHECK(DomainParticipant::instanceFlag == false);
    CHECK(DomainParticipant::single == nullptr);
    DONE();
}
