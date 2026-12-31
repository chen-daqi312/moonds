// Row: rtps_all.h Endianness_t -> rtps_messages.hpp Endianness_t. The umbrella header provides it:
// LITTLEEND = 0, BIGEND = 1, one octet wide, and DEFAULT_ENDIAN is the host's byte order.
#include <cstdint>
#include <cstring>
#include <type_traits>

#include "p31b375833d/common.hpp"
using namespace p31b;

int main() {
    CHECK(static_cast<int>(LITTLEEND) == 0);
    CHECK(static_cast<int>(BIGEND) == 1);
    static_assert(sizeof(Endianness_t) == 1, "Endianness_t is one octet");
    const uint16_t one = 1;
    unsigned char first;
    std::memcpy(&first, &one, 1);
    const Endianness_t host = first == 1 ? LITTLEEND : BIGEND;
    CHECK(DEFAULT_ENDIAN == host);
    return done("10_Endianness_t");
}
