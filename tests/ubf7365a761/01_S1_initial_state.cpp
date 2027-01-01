// Unit ubf7365a761, DomainParticipantSingleton.lean [S1]: before any call the flag is false and the pointer NULL.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
#include <set>
#include <vector>
using moonds::rtps::DomainParticipant;
int main() {
    CHECK(!DomainParticipant::instanceFlag);
    CHECK(DomainParticipant::single == nullptr);
    DONE();
}
