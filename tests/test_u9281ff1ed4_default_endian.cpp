#include "u9281ff1ed4_check.hpp"
#include <cstring>
using namespace u9281;
int main() {
    // LITTLEEND when __LITTLE_ENDIAN__, BIGEND when __BIG_ENDIAN__, else undefined (moonds: host order).
    CHECK(defaultEndianFor(true, false).defined && defaultEndianFor(true, false).value == LITTLEEND);
    CHECK(defaultEndianFor(true, true).value == LITTLEEND);
    CHECK(defaultEndianFor(false, true).defined && defaultEndianFor(false, true).value == BIGEND);
    CHECK(!defaultEndianFor(false, false).defined);
    const uint16_t probe = 1; octet first; std::memcpy(&first, &probe, 1);
    CHECK(DEFAULT_ENDIAN == (first == 1 ? LITTLEEND : BIGEND));
    U9281_DONE();
}
