// Unit ubf7365a761, DomainParticipantSingleton.lean [S8]: the destructor clears the flag. The reference leaves
// the pointer dangling; the port also clears it, so no dangling pointer is ever observable.
#include "check.hpp"
#include "moonds/rtps/DomainParticipant.hpp"
#include <set>
#include <vector>
using moonds::rtps::DomainParticipant;
int main() {
    DomainParticipant* p = DomainParticipant::getInstance();
    CHECK(DomainParticipant::instanceFlag);
    delete p;
    CHECK(!DomainParticipant::instanceFlag);
    CHECK(DomainParticipant::single == nullptr);
    DONE();
}
