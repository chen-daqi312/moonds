// u471fb7840c · definition 28/36: DEFAULT_ENDIAN (src/cpp/CDRMessageCreator.cpp)
#include "u471fb7840c_check.hpp"
#include <cstring>
using namespace u471f;
int main() {
    // LITTLEEND when __LITTLE_ENDIAN__, BIGEND when __BIG_ENDIAN__, else undefined (moonds: host order).
    CHECK(defaultEndianFor(true, false).defined && defaultEndianFor(true, false).value == LITTLEEND);
    CHECK(defaultEndianFor(true, true).value == LITTLEEND);
    CHECK(defaultEndianFor(false, true).defined && defaultEndianFor(false, true).value == BIGEND);
    CHECK(!defaultEndianFor(false, false).defined);
    const uint16_t probe = 1; octet first; std::memcpy(&first, &probe, 1);
    CHECK(DEFAULT_ENDIAN == (first == 1 ? LITTLEEND : BIGEND));
    U471F_DONE();
}
