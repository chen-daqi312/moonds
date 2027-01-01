// moonds — DomainParticipant singleton (clean-room; theory: DomainParticipantSingleton.lean).
#include "moonds/rtps/DomainParticipant.hpp"

namespace moonds {
namespace rtps {

bool DomainParticipant::instanceFlag = false;
DomainParticipant* DomainParticipant::single = nullptr;
uint32_t DomainParticipant::retiredIds = 0;
std::mutex DomainParticipant::guard;

DomainParticipant::DomainParticipant() : id(retiredIds) {}

DomainParticipant* DomainParticipant::getInstance() {
    std::lock_guard<std::mutex> lock(guard);
    if (instanceFlag) return single;          // [S3][S4]
    single = new DomainParticipant();         // [S2] the counter starts after every retired id
    instanceFlag = true;
    return single;
}

uint32_t DomainParticipant::getNewId() {
    std::lock_guard<std::mutex> lock(guard);
    return ++id;                              // [S5][S6][S7]
}

DomainParticipant::~DomainParticipant() {
    std::lock_guard<std::mutex> lock(guard);
    retiredIds = id;                          // [S9] the next instance never repeats an id
    if (single == this) {
        instanceFlag = false;                 // [S8]
        single = nullptr;                     // [S10] flag clear, pointer not left dangling
    }
}

}  // namespace rtps
}  // namespace moonds
