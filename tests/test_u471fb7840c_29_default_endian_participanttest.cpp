// u471fb7840c · definition 29/36: DEFAULT_ENDIAN (utils/pcTests/ParticipantTest/ParticipantTest.cpp)
// u471fb7840c · ParticipantTest.cpp DEFAULT_ENDIAN [S7]: chosen from the compiler, equal to the library's.
#include "ParticipantTest.hpp"
#include "u471fb7840c_check.hpp"
using namespace moonds::pctest;
int main() {
    CHECK(::DEFAULT_ENDIAN == moonds::rtps::DEFAULT_ENDIAN);
    const uint16_t probe = 1;
    const bool little = *reinterpret_cast<const unsigned char*>(&probe) == 1;
    CHECK(::DEFAULT_ENDIAN == (little ? moonds::rtps::LITTLEEND : moonds::rtps::BIGEND));
    U471F_DONE();
}
