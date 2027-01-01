// u9281ff1ed4 · ParticipantTest.cpp DEFAULT_ENDIAN [S7]: chosen from the compiler, equal to the library's.
#include "ParticipantTest.hpp"
#include "u9281ff1ed4_check.hpp"
using namespace moonds::pctest;
int main() {
    CHECK(::DEFAULT_ENDIAN == moonds::rtps::DEFAULT_ENDIAN);
    const uint16_t probe = 1;
    const bool little = *reinterpret_cast<const unsigned char*>(&probe) == 1;
    CHECK(::DEFAULT_ENDIAN == (little ? moonds::rtps::LITTLEEND : moonds::rtps::BIGEND));
    U9281_DONE();
}
