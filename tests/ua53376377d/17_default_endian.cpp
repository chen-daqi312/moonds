// ua53376377d · ParticipantTestChecks [S7]: the reference chose DEFAULT_ENDIAN from a platform macro and had
// no value when neither was defined; the port derives it from the compiler, so it always has the host's order.
#include "ParticipantTest.hpp"
#include "check.hpp"
using namespace moonds;
using namespace moonds::pctest;
inline rtps::GuidPrefix_t pfx() { rtps::GuidPrefix_t g; for (unsigned i = 0; i < 12; ++i) g.value[i] = static_cast<rtps::octet>(i + 1); return g; }
#include <cstdint>
#include <cstring>
int main() {
    // The macro choice as the reference made it: defined iff at least one macro is.
    CHECK(rtps::defaultEndianFor(true, false).defined && rtps::defaultEndianFor(true, false).value == rtps::LITTLEEND);
    CHECK(rtps::defaultEndianFor(false, true).defined && rtps::defaultEndianFor(false, true).value == rtps::BIGEND);
    CHECK(!rtps::defaultEndianFor(false, false).defined);
    // The port's value: the byte order the host actually uses, whatever macros exist.
    const uint16_t one = 1;
    unsigned char first;
    std::memcpy(&first, &one, 1);
    CHECK(DEFAULT_ENDIAN == (first == 1 ? rtps::LITTLEEND : rtps::BIGEND));
    DONE();
}
