// moonds — ParticipantTest smoke program (clean-room; behavior per ParticipantTestChecks.lean).
#include "ParticipantTest.hpp"

#include <cstring>

/// Column at which OK / FAILED starts in a report line.
#define TESTSTRLENGTH 50

/// [S7] The default endianness, derived from the compiler rather than a platform macro that may be
/// missing: little-endian hosts get LITTLEEND, big-endian hosts BIGEND. It must agree with the library's.
#if defined(__BYTE_ORDER__) && defined(__ORDER_BIG_ENDIAN__) && (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)
const moonds::rtps::Endianness_t DEFAULT_ENDIAN = moonds::rtps::BIGEND;
#else
const moonds::rtps::Endianness_t DEFAULT_ENDIAN = moonds::rtps::LITTLEEND;
#endif
static_assert(sizeof(moonds::rtps::Endianness_t) == 1, "Endianness_t is one octet");

namespace moonds {
namespace pctest {

const bool print_detail_1 = true;
const bool print_detail_2 = false;

std::string format_result(const std::string& str, bool res) {
    std::string line = str;
    if (line.size() < TESTSTRLENGTH) line.append(TESTSTRLENGTH - line.size(), '.');
    line += res ? " OK" : " FAILED";
    return line;
}

bool result_print(const char* str, bool res, std::FILE* out) {
    if (out != nullptr) std::fprintf(out, "%s\n", format_result(str ? str : "", res).c_str());
    return res;
}

bool result_print_part(const char* str, bool res, std::FILE* out) {
    if (print_detail_1 && out != nullptr)
        std::fprintf(out, "  %s\n", format_result(str ? str : "", res).c_str());
    return res;
}

bool versionOk(const rtps::ProtocolVersion_t& v) { return v.major == 2 && v.minor == 1; }

bool vendorOk(const rtps::VendorId_t& v) { return v.v[0] == 0x2A && v.v[1] == 0x2A; }

bool checkParticipant(const rtps::Participant& p, std::FILE* out) {
    // hres accumulates every check; unlike a literal `true`, a failed check fails the test [S3][S4].
    bool hres = true;
    const bool vOk = versionOk(p.protocolVersion);
    if (print_detail_2 && out != nullptr)
        std::fprintf(out, "    version %u.%u\n", unsigned(p.protocolVersion.major), unsigned(p.protocolVersion.minor));
    hres = result_print_part("Protocol version 2.1", vOk, out) && hres;
    const bool idOk = vendorOk(p.vendorId);
    if (print_detail_2 && out != nullptr)
        std::fprintf(out, "    vendor 0x%02X 0x%02X\n", unsigned(p.vendorId.v[0]), unsigned(p.vendorId.v[1]));
    hres = result_print_part("Vendor id 0x2A 0x2A", idOk, out) && hres;
    return result_print("checkParticipant", hres, out);
}

rtps::WriterParams testWriterParams() {
    rtps::WriterParams params;
    params.historySize = 2;
    params.pushMode = true;
    rtps::Time_t oneSec;
    oneSec.seconds = 1;
    oneSec.fraction = 0;
    params.resendDataPeriod = oneSec;
    params.heartbeatPeriod = oneSec;
    params.nackResponseDelay = oneSec;
    params.nackSuppressionDuration = oneSec;
    return params;
}

rtps::Locator_t testLocator() {
    rtps::Locator_t loc;
    loc.kind = rtps::LOCATOR_KIND_UDPv4;
    loc.port = 2222;
    loc.address.fill(0);  // the first twelve bytes stay zero
    loc.address[12] = 192;
    loc.address[13] = 168;
    loc.address[14] = 1;
    loc.address[15] = 74;
    return loc;
}

int runParticipantTest(std::FILE* out) {
    rtps::GuidPrefix_t prefix;
    for (std::size_t i = 0; i < prefix.value.size(); ++i) prefix.value[i] = static_cast<rtps::octet>(i + 1);
    rtps::Participant p(prefix);
    bool ok = checkParticipant(p, out);

    const rtps::WriterParams base = testWriterParams();
    auto guidFor = [&prefix](rtps::octet key) {
        rtps::GUID_t g;
        g.guidPrefix = prefix;
        g.entityId = rtps::EntityId_t(0, 0, key, 0x03);  // user-defined writer, no key
        return g;
    };

    // Writer 1: default (empty) locator lists, so it needs no listen thread.
    rtps::StatelessWriter* w1 = p.createStatelessWriter(guidFor(1), base);
    ok = result_print_part("Stateless writer 1 (default locators)", w1 != nullptr, out) && ok;
    const std::size_t threadsBefore = p.listenThreads().size();

    // Writers 2 and 3 share one UDPv4 locator list [S6].
    rtps::WriterParams shared = base;
    shared.unicastLocatorList.push_back(testLocator());
    rtps::StatelessWriter* w2 = p.createStatelessWriter(guidFor(2), shared);
    rtps::StatelessWriter* w3 = p.createStatelessWriter(guidFor(3), shared);
    ok = result_print_part("Stateless writers 2 and 3 (shared locator)", w2 != nullptr && w3 != nullptr, out) && ok;

    // [S8] One listen thread serves both writers' shared locator.
    const bool oneThread = p.listenThreads().size() == threadsBefore + 1 && w2 != nullptr && w3 != nullptr &&
                           p.isServed(w2, 'W', testLocator()) && p.isServed(w3, 'W', testLocator());
    ok = result_print_part("Writers 2 and 3 share one listen thread", oneThread, out) && ok;
    ok = result_print_part("Three writers registered", p.writers().size() == 3, out) && ok;

    result_print("ParticipantTest", ok, out);
    return ok ? 0 : 1;
}

}  // namespace pctest
}  // namespace moonds

#ifndef MOONDS_PARTICIPANT_TEST_NO_MAIN
int main() { return moonds::pctest::runParticipantTest(stdout); }
#endif
