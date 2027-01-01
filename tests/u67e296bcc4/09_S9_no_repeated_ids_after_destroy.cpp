// Unit u67e296bcc4, DomainParticipantSingleton.lean: [S9] after destruction getInstance allocates a fresh object; the port must not repeat ids.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
#include <set>
using moonds::rtps::DomainParticipant;
int main() {
    DomainParticipant* p = DomainParticipant::getInstance();
    unsigned first = p->getNewId();
    CHECK(first == 1u);
    delete p;
    DomainParticipant* q = DomainParticipant::getInstance();
    CHECK(q != nullptr);
    CHECK(DomainParticipant::instanceFlag);
    unsigned second = q->getNewId();
    CHECK(second != first);
    CHECK(second > first);
    DONE();
}
