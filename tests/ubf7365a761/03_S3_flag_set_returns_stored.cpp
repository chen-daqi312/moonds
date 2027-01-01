// Unit ubf7365a761, DomainParticipantSingleton.lean [S3]: while the flag is set getInstance returns the
// stored object and changes nothing.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
#include <set>
#include <vector>
using moonds::rtps::DomainParticipant;
int main() {
    DomainParticipant* p = DomainParticipant::getInstance();
    uint32_t a = p->getNewId();
    uint32_t b = p->getNewId();
    DomainParticipant* q = DomainParticipant::getInstance();
    CHECK(q == p);
    CHECK(DomainParticipant::single == p);
    CHECK(DomainParticipant::instanceFlag);
    CHECK(q->getNewId() == b + 1u);  // the counter was not reset by the second call
    CHECK(b == a + 1u);
    DONE();
}
