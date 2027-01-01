// Unit u67e296bcc4, DomainParticipantSingleton.lean: [S10] the invariant flag set => pointer non-NULL holds in every reachable state.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
#include <set>
using moonds::rtps::DomainParticipant;
int main() {
    auto inv = [] { return !DomainParticipant::instanceFlag || DomainParticipant::single != nullptr; };
    CHECK(inv());
    DomainParticipant* p = DomainParticipant::getInstance();
    CHECK(inv());
    p->getNewId();
    CHECK(inv());
    DomainParticipant::getInstance();
    CHECK(inv());
    delete p;
    CHECK(inv());
    DomainParticipant::getInstance();
    CHECK(inv());
    DONE();
}
