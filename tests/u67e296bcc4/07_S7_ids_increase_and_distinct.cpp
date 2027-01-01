// Unit u67e296bcc4, DomainParticipantSingleton.lean: [S7] successive getNewId calls return 1, 2, ..., n: strictly increasing and pairwise distinct.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
#include <set>
using moonds::rtps::DomainParticipant;
int main() {
    DomainParticipant* p = DomainParticipant::getInstance();
    std::set<unsigned> seen;
    unsigned prev = 0;
    for (unsigned n = 1; n <= 500; ++n) {
        unsigned id = p->getNewId();
        CHECK(id == n);
        CHECK(id > prev);
        CHECK(seen.insert(id).second);
        prev = id;
    }
    DONE();
}
