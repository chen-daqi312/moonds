#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
#if defined(__BYTE_ORDER__) && (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)
    CHECK(DEFAULT_ENDIAN == BIGEND);
#else
    CHECK(DEFAULT_ENDIAN == LITTLEEND);
#endif
    CHECK(defaultEndianFor(true, false).value == LITTLEEND); CHECK(defaultEndianFor(false, true).value == BIGEND);
    DONE();
}
