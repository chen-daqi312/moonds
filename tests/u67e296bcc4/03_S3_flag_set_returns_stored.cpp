// Unit u67e296bcc4, DomainParticipantSingleton.lean: [S3] while the flag is set getInstance returns the stored object and changes nothing.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
using moonds::rtps::DomainParticipant;
int main() {
    DomainParticipant* p = DomainParticipant::getInstance();
    CHECK(p->getNewId() == 1u);
    DomainParticipant* q = DomainParticipant::getInstance();
    CHECK(q == DomainParticipant::single);
    CHECK(q == p);
    CHECK(DomainParticipant::instanceFlag == true);
    CHECK(q->getNewId() == 2u);  // the counter was not reset
    DONE();
}
