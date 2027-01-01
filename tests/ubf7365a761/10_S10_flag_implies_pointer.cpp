// Unit ubf7365a761, DomainParticipantSingleton.lean [S10]: "flag set => pointer non-NULL" in every reachable state.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
#include <set>
#include <vector>
using moonds::rtps::DomainParticipant;
static void inv() { CHECK(!DomainParticipant::instanceFlag || DomainParticipant::single != nullptr); }
int main() {
    inv();
    DomainParticipant* p = DomainParticipant::getInstance(); inv();
    p->getNewId(); inv();
    DomainParticipant::getInstance(); inv();
    delete p; inv();
    DomainParticipant* q = DomainParticipant::getInstance(); inv();
    delete q; inv();
    DONE();
}
