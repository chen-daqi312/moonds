// moonds — ParticipantTest smoke program (clean-room port of the participant smoke test's behavior).
// Theory: ParticipantTestChecks.lean [S1]..[S8].
#pragma once
#include <cstdio>
#include <string>

#include "moonds/rtps/Participant.hpp"

/// [S7] The test's default endianness, chosen from the compiler's byte order (defined in ParticipantTest.cpp).
extern const moonds::rtps::Endianness_t DEFAULT_ENDIAN;

namespace moonds {
namespace pctest {

/// Detail levels of the printed report: level 1 (each check) is on, level 2 (raw values) off.
extern const bool print_detail_1;
extern const bool print_detail_2;

/// Formats one report line: `str` padded with dots to TESTSTRLENGTH columns, then OK or FAILED.
std::string format_result(const std::string& str, bool res);
/// Prints a top-level result line to `out`; returns `res` so callers can accumulate it.
bool result_print(const char* str, bool res, std::FILE* out = stdout);
/// Prints an indented part-result line (only when print_detail_1); returns `res`.
bool result_print_part(const char* str, bool res, std::FILE* out = stdout);

/// [S1] The protocol-version check: passes exactly when the version is 2.1.
bool versionOk(const rtps::ProtocolVersion_t& v);
/// [S2] The vendor-id check: passes exactly when both bytes are 0x2A.
bool vendorOk(const rtps::VendorId_t& v);
/// [S3][S4] Runs both checks and returns their conjunction (hres), not a literal true.
bool checkParticipant(const rtps::Participant& p, std::FILE* out = stdout);

/// [S5] The writer parameters of the smoke test.
rtps::WriterParams testWriterParams();
/// [S6] The shared UDPv4 locator: port 2222, 192.168.1.74 in the last four address bytes.
rtps::Locator_t testLocator();

/// The whole smoke run: participant, checks, three writers; 0 when everything passed.
int runParticipantTest(std::FILE* out = stdout);

}  // namespace pctest
}  // namespace moonds
