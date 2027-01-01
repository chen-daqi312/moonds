// Unit ubf7365a761, DomainParticipantSingleton.lean [S6]: ids returned by getNewId are never 0.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
#include <set>
#include <vector>
using moonds::rtps::DomainParticipant;
int main() {
    DomainParticipant* p = DomainParticipant::getInstance();
    for (int i = 0; i < 1000; ++i) CHECK(p->getNewId() != 0u);
    DONE();
}
