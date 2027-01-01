// moonds — DomainParticipant singleton (clean-room; theory: DomainParticipantSingleton.lean).
// A process-wide, lazily created object that hands out entity ids from a counter.
#pragma once
#include <cstdint>
#include <mutex>

namespace moonds {
namespace rtps {

class DomainParticipant {
public:
    /// [S2][S3][S4] Creates the object on the first call (counter 0, flag set) and afterwards
    /// returns the stored object unchanged.
    static DomainParticipant* getInstance();
    /// [S5][S6][S7] Pre-increments the counter and returns it: 1, 2, 3, ... never 0.
    uint32_t getNewId();
    /// [S8] Clears the flag and the stored pointer (the port never leaves it dangling).
    ~DomainParticipant();

    DomainParticipant(const DomainParticipant&) = delete;
    DomainParticipant& operator=(const DomainParticipant&) = delete;

    /// [S1] False until the first getInstance call.
    static bool instanceFlag;
    /// [S1] nullptr until the first getInstance call; always non-null while the flag is set [S10].
    static DomainParticipant* single;

private:
    DomainParticipant();
    uint32_t id;
    /// [S9] Ids already handed out by destroyed instances: the next instance continues after them,
    /// so an id is never issued twice in one process.
    static uint32_t retiredIds;
    static std::mutex guard;
};

}  // namespace rtps
}  // namespace moonds
