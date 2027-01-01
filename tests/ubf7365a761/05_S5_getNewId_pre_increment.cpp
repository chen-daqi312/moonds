// Unit ubf7365a761, DomainParticipantSingleton.lean [S5]: getNewId pre-increments the counter and returns the new value.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
#include <set>
#include <vector>
using moonds::rtps::DomainParticipant;
int main() {
    DomainParticipant* p = DomainParticipant::getInstance();
    uint32_t a = p->getNewId();
    CHECK(a == 1u);
    uint32_t b = p->getNewId();
    CHECK(b == a + 1u);
    DONE();
}
