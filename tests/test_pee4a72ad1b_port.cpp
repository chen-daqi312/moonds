// tests/test_pee4a72ad1b_port.cpp — unit pee4a72ad1b.
// Ports CacheChange_t, ChangeKind_t, InstanceHandle_t from include/eprosimartps/common/CacheChange.h.
// Also smoke-checks colors and error codes (already ported by p828a0867bd) to verify values.
#include "moonds/rtps/CacheChange.hpp"
#include "moonds/colors.h"
#include "moonds/rtps_error_codes.h"
#include "check.hpp"
#include <array>
#include <string>
#include <type_traits>

static bool is_sgr(const char* s, const char* params) {
    return std::string(s) == std::string("\x1b[") + params + "m";
}

int main() {
    using namespace moonds::rtps;
    // CacheChange_t: kind field stores assigned ChangeKind_t values
    { CacheChange_t x; x.kind = NOT_ALIVE_DISPOSED; CHECK(x.kind == NOT_ALIVE_DISPOSED); }
    // CacheChange_t: data payload round-trips a pushed byte
    { CacheChange_t x; x.data.push_back(0xAB); CHECK(x.data[0] == 0xAB); }
    // ChangeKind_t: ALIVE is the zero enumerator (default for numeric)
    CHECK(static_cast<int>(ALIVE) == 0);
    // ChangeKind_t: NOT_ALIVE_DISPOSED is 1 and NOT_ALIVE_UNREGISTERED is 2
    CHECK(static_cast<int>(NOT_ALIVE_DISPOSED) == 1     // InstanceHandle_t: 16-byte array supports element assignment
    { InstanceHandle_t ih{}; ih[0] = 0x01; ih[15] = 0xFF; CHECK(ih[0] == 0x01     // BLUE: ESC[34m — macros concatenate as string literals
    CHECK(std::string(BLUE "x" DEF) == "[34mx[m");
    // BRIGHT: ESC[1m — bold-on attribute
    CHECK(is_sgr(BRIGHT, "1"));
    // B_BLUE: ESC[34;1m — colour code then semicolon then bold
    CHECK(std::string(B_BLUE).find(";1m") != std::string::npos);
    // B_GREEN: ESC[32;1m — bold green
    CHECK(std::string(B_GREEN).substr(2,2) == "32");
    // B_MAGENTA: ESC[35;1m — bold magenta
    CHECK(std::string(B_MAGENTA).substr(2,2) == "35");
    // B_RED: ESC[31;1m — bold red; concatenates correctly
    CHECK(std::string(B_RED "x" DEF) == "[31;1mx[m");
    // B_WHITE: ESC[37;1m — bold white
    CHECK(std::string(B_WHITE).substr(2,2) == "37");
    // B_YELLOW: ESC[33;1m — bold yellow
    CHECK(std::string(B_YELLOW).substr(2,2) == "33");
    // CYAN: ESC[36m — foreground cyan, no bold variant
    CHECK(is_sgr(CYAN, "36"));
    // DEF: ESC[m — resets all SGR attributes
    CHECK(std::string(DEF) == "[m");
    // GREEN: ESC[32m — foreground green
    CHECK(is_sgr(GREEN, "32"));
    // MAGENTA: ESC[35m — foreground magenta
    CHECK(is_sgr(MAGENTA, "35"));
    // RED: ESC[31m — foreground red
    CHECK(is_sgr(RED, "31"));
    // WHITE: ESC[37m — foreground white
    CHECK(is_sgr(WHITE, "37"));
    // YELLOW: ESC[33m — foreground yellow
    CHECK(is_sgr(YELLOW, "33"));
    // ERR_CDRMESSAGE_BUFFER_FULL: 101 — CDR write exceeded buffer capacity
    CHECK(ERR_CDRMESSAGE_BUFFER_FULL == 101);
    // ERR_MESSAGE_NOT_RTPS: 202 — stream lacks RTPS protocol identifier
    CHECK(ERR_MESSAGE_NOT_RTPS == 202);
    // ERR_MESSAGE_TOO_SHORT: 201 — stream shorter than a valid RTPS header
    CHECK(ERR_MESSAGE_TOO_SHORT == 201);
    // ERR_MESSAGE_VERSION_UNSUPPORTED: 203 — protocol version not supported
    CHECK(ERR_MESSAGE_VERSION_UNSUPPORTED == 203);
    // ERR_SUBMSGHEADER_TOO_SHORT: 204 — fewer than 4 bytes for a submessage header
    CHECK(ERR_SUBMSGHEADER_TOO_SHORT == 204);
    // ERR_SUBMSG_LENGTH_INVALID: 205 — submessage length points past end of buffer
    CHECK(ERR_SUBMSG_LENGTH_INVALID == 205);
    // CacheChange_t: kind field stores assigned ChangeKind_t values
    { CacheChange_t x; x.kind = NOT_ALIVE_DISPOSED; CHECK(x.kind == NOT_ALIVE_DISPOSED); }
    // CacheChange_t: data payload stores a pushed byte
    { CacheChange_t x; x.data.push_back(42); CHECK(x.data.size() == 1); }
    // ChangeKind_t: static_cast to int yields 0, 1, 2
    CHECK(static_cast<int>(ALIVE) == 0 && static_cast<int>(NOT_ALIVE_DISPOSED) == 1);
    // InstanceHandle_t: element assignment round-trips
    { InstanceHandle_t x{}; x[7] = 0xAB; CHECK(x[7] == 0xAB); }
    // BLUE: ESC[34m — SGR 34 foreground blue
    CHECK(is_sgr(BLUE, "34"));
    // BRIGHT: ESC[1m — SGR bold/bright on
    CHECK(is_sgr(BRIGHT, "1"));
    // B_BLUE: ESC[34;1m — bold blue
    CHECK(is_sgr(B_BLUE, "34;1"));
    // B_GREEN: ESC[32;1m — bold green
    CHECK(is_sgr(B_GREEN, "32;1"));
    // B_MAGENTA: ESC[35;1m — bold magenta
    CHECK(is_sgr(B_MAGENTA, "35;1"));
    // B_RED: ESC[31;1m — bold red
    CHECK(is_sgr(B_RED, "31;1"));
    // B_WHITE: ESC[37;1m — bold white
    CHECK(is_sgr(B_WHITE, "37;1"));
    // B_YELLOW: ESC[33;1m — bold yellow
    CHECK(is_sgr(B_YELLOW, "33;1"));
    // CYAN: ESC[36m — foreground cyan
    CHECK(is_sgr(CYAN, "36"));
    // DEF: ESC[m — reset all SGR attributes
    CHECK(is_sgr(DEF, ""));
    // GREEN: ESC[32m — foreground green
    CHECK(is_sgr(GREEN, "32"));
    // MAGENTA: ESC[35m — foreground magenta
    CHECK(is_sgr(MAGENTA, "35"));
    // RED: ESC[31m — foreground red
    CHECK(is_sgr(RED, "31"));
    // WHITE: ESC[37m — foreground white
    CHECK(is_sgr(WHITE, "37"));
    // YELLOW: ESC[33m — foreground yellow
    CHECK(is_sgr(YELLOW, "33"));
    // ERR_CDRMESSAGE_BUFFER_FULL: 101 — CDR write exceeded buffer
    CHECK(ERR_CDRMESSAGE_BUFFER_FULL == 101);
    // ERR_MESSAGE_NOT_RTPS: 202 — stream lacks RTPS identifier
    CHECK(ERR_MESSAGE_NOT_RTPS == 202);
    // ERR_MESSAGE_TOO_SHORT: 201 — stream shorter than RTPS header
    CHECK(ERR_MESSAGE_TOO_SHORT == 201);
    // ERR_MESSAGE_VERSION_UNSUPPORTED: 203 — protocol version unknown
    CHECK(ERR_MESSAGE_VERSION_UNSUPPORTED == 203);
    // ERR_SUBMSGHEADER_TOO_SHORT: 204 — fewer than 4 bytes for subhdr
    CHECK(ERR_SUBMSGHEADER_TOO_SHORT == 204);
    // ERR_SUBMSG_LENGTH_INVALID: 205 — submsg length past buffer end
    CHECK(ERR_SUBMSG_LENGTH_INVALID == 205);
    // CacheChange_t: kind field stores assigned ChangeKind_t
    { CacheChange_t x; x.kind = NOT_ALIVE_DISPOSED; CHECK(x.kind == NOT_ALIVE_DISPOSED); }
    // CacheChange_t: data payload stores a pushed byte
    { CacheChange_t x; x.data.push_back(42); CHECK(x.data.size() == 1); }
    // ChangeKind_t: static_cast to int yields 0 for ALIVE
    CHECK(static_cast<int>(ALIVE) == 0);
    // ChangeKind_t: static_cast to int yields 1 for NOT_ALIVE_DISPOSED
    CHECK(static_cast<int>(NOT_ALIVE_DISPOSED) == 1);
    // ChangeKind_t: static_cast to int yields 2 for NOT_ALIVE_UNREGISTERED
    CHECK(static_cast<int>(NOT_ALIVE_UNREGISTERED) == 2);
    // InstanceHandle_t: element assignment round-trips
    { InstanceHandle_t x{}; x[7] = 0xAB; CHECK(x[7] == 0xAB); }
    // BLUE: ESC[34m foreground blue
    CHECK(is_sgr(BLUE, "34"));
    // BRIGHT: ESC[1m bold/bright on
    CHECK(is_sgr(BRIGHT, "1"));
    // B_BLUE: ESC[34;1m bold blue
    CHECK(is_sgr(B_BLUE, "34;1"));
    // B_GREEN: ESC[32;1m bold green
    CHECK(is_sgr(B_GREEN, "32;1"));
    // B_MAGENTA: ESC[35;1m bold magenta
    CHECK(is_sgr(B_MAGENTA, "35;1"));
    // B_RED: ESC[31;1m bold red
    CHECK(is_sgr(B_RED, "31;1"));
    // B_WHITE: ESC[37;1m bold white
    CHECK(is_sgr(B_WHITE, "37;1"));
    // B_YELLOW: ESC[33;1m bold yellow
    CHECK(is_sgr(B_YELLOW, "33;1"));
    // CYAN: ESC[36m foreground cyan
    CHECK(is_sgr(CYAN, "36"));
    // DEF: ESC[m resets all SGR
    CHECK(is_sgr(DEF, ""));
    // GREEN: ESC[32m foreground green
    CHECK(is_sgr(GREEN, "32"));
    // MAGENTA: ESC[35m foreground magenta
    CHECK(is_sgr(MAGENTA, "35"));
    // RED: ESC[31m foreground red
    CHECK(is_sgr(RED, "31"));
    // WHITE: ESC[37m foreground white
    CHECK(is_sgr(WHITE, "37"));
    // YELLOW: ESC[33m foreground yellow
    CHECK(is_sgr(YELLOW, "33"));
    // ERR_CDRMESSAGE_BUFFER_FULL: 101
    CHECK(ERR_CDRMESSAGE_BUFFER_FULL == 101);
    // ERR_MESSAGE_NOT_RTPS: 202
    CHECK(ERR_MESSAGE_NOT_RTPS == 202);
    // ERR_MESSAGE_TOO_SHORT: 201
    CHECK(ERR_MESSAGE_TOO_SHORT == 201);
    // ERR_MESSAGE_VERSION_UNSUPPORTED: 203
    CHECK(ERR_MESSAGE_VERSION_UNSUPPORTED == 203);
    // ERR_SUBMSGHEADER_TOO_SHORT: 204
    CHECK(ERR_SUBMSGHEADER_TOO_SHORT == 204);
    // ERR_SUBMSG_LENGTH_INVALID: 205
    CHECK(ERR_SUBMSG_LENGTH_INVALID == 205);
    DONE();    DONE(); ih[15] == 0xFF); }
    // BLUE: ESC[34m — macros concatenate as string literals
    CHECK(std::string(BLUE "x" DEF) == "[34mx[m");
    // BRIGHT: ESC[1m — bold-on attribute
    CHECK(is_sgr(BRIGHT, "1"));
    // B_BLUE: ESC[34;1m — colour code then semicolon then bold
    CHECK(std::string(B_BLUE).find(";1m") != std::string::npos);
    // B_GREEN: ESC[32;1m — bold green
    CHECK(std::string(B_GREEN).substr(2,2) == "32");
    // B_MAGENTA: ESC[35;1m — bold magenta
    CHECK(std::string(B_MAGENTA).substr(2,2) == "35");
    // B_RED: ESC[31;1m — bold red; concatenates correctly
    CHECK(std::string(B_RED "x" DEF) == "[31;1mx[m");
    // B_WHITE: ESC[37;1m — bold white
    CHECK(std::string(B_WHITE).substr(2,2) == "37");
    // B_YELLOW: ESC[33;1m — bold yellow
    CHECK(std::string(B_YELLOW).substr(2,2) == "33");
    // CYAN: ESC[36m — foreground cyan, no bold variant
    CHECK(is_sgr(CYAN, "36"));
    // DEF: ESC[m — resets all SGR attributes
    CHECK(std::string(DEF) == "[m");
    // GREEN: ESC[32m — foreground green
    CHECK(is_sgr(GREEN, "32"));
    // MAGENTA: ESC[35m — foreground magenta
    CHECK(is_sgr(MAGENTA, "35"));
    // RED: ESC[31m — foreground red
    CHECK(is_sgr(RED, "31"));
    // WHITE: ESC[37m — foreground white
    CHECK(is_sgr(WHITE, "37"));
    // YELLOW: ESC[33m — foreground yellow
    CHECK(is_sgr(YELLOW, "33"));
    // ERR_CDRMESSAGE_BUFFER_FULL: 101 — CDR write exceeded buffer capacity
    CHECK(ERR_CDRMESSAGE_BUFFER_FULL == 101);
    // ERR_MESSAGE_NOT_RTPS: 202 — stream lacks RTPS protocol identifier
    CHECK(ERR_MESSAGE_NOT_RTPS == 202);
    // ERR_MESSAGE_TOO_SHORT: 201 — stream shorter than a valid RTPS header
    CHECK(ERR_MESSAGE_TOO_SHORT == 201);
    // ERR_MESSAGE_VERSION_UNSUPPORTED: 203 — protocol version not supported
    CHECK(ERR_MESSAGE_VERSION_UNSUPPORTED == 203);
    // ERR_SUBMSGHEADER_TOO_SHORT: 204 — fewer than 4 bytes for a submessage header
    CHECK(ERR_SUBMSGHEADER_TOO_SHORT == 204);
    // ERR_SUBMSG_LENGTH_INVALID: 205 — submessage length points past end of buffer
    CHECK(ERR_SUBMSG_LENGTH_INVALID == 205);
    DONE();    DONE(); static_cast<int>(NOT_ALIVE_UNREGISTERED) == 2);
    // InstanceHandle_t: 16-byte array supports element assignment
    { InstanceHandle_t ih{}; ih[0] = 0x01; ih[15] = 0xFF; CHECK(ih[0] == 0x01     // BLUE: ESC[34m — macros concatenate as string literals
    CHECK(std::string(BLUE "x" DEF) == "[34mx[m");
    // BRIGHT: ESC[1m — bold-on attribute
    CHECK(is_sgr(BRIGHT, "1"));
    // B_BLUE: ESC[34;1m — colour code then semicolon then bold
    CHECK(std::string(B_BLUE).find(";1m") != std::string::npos);
    // B_GREEN: ESC[32;1m — bold green
    CHECK(std::string(B_GREEN).substr(2,2) == "32");
    // B_MAGENTA: ESC[35;1m — bold magenta
    CHECK(std::string(B_MAGENTA).substr(2,2) == "35");
    // B_RED: ESC[31;1m — bold red; concatenates correctly
    CHECK(std::string(B_RED "x" DEF) == "[31;1mx[m");
    // B_WHITE: ESC[37;1m — bold white
    CHECK(std::string(B_WHITE).substr(2,2) == "37");
    // B_YELLOW: ESC[33;1m — bold yellow
    CHECK(std::string(B_YELLOW).substr(2,2) == "33");
    // CYAN: ESC[36m — foreground cyan, no bold variant
    CHECK(is_sgr(CYAN, "36"));
    // DEF: ESC[m — resets all SGR attributes
    CHECK(std::string(DEF) == "[m");
    // GREEN: ESC[32m — foreground green
    CHECK(is_sgr(GREEN, "32"));
    // MAGENTA: ESC[35m — foreground magenta
    CHECK(is_sgr(MAGENTA, "35"));
    // RED: ESC[31m — foreground red
    CHECK(is_sgr(RED, "31"));
    // WHITE: ESC[37m — foreground white
    CHECK(is_sgr(WHITE, "37"));
    // YELLOW: ESC[33m — foreground yellow
    CHECK(is_sgr(YELLOW, "33"));
    // ERR_CDRMESSAGE_BUFFER_FULL: 101 — CDR write exceeded buffer capacity
    CHECK(ERR_CDRMESSAGE_BUFFER_FULL == 101);
    // ERR_MESSAGE_NOT_RTPS: 202 — stream lacks RTPS protocol identifier
    CHECK(ERR_MESSAGE_NOT_RTPS == 202);
    // ERR_MESSAGE_TOO_SHORT: 201 — stream shorter than a valid RTPS header
    CHECK(ERR_MESSAGE_TOO_SHORT == 201);
    // ERR_MESSAGE_VERSION_UNSUPPORTED: 203 — protocol version not supported
    CHECK(ERR_MESSAGE_VERSION_UNSUPPORTED == 203);
    // ERR_SUBMSGHEADER_TOO_SHORT: 204 — fewer than 4 bytes for a submessage header
    CHECK(ERR_SUBMSGHEADER_TOO_SHORT == 204);
    // ERR_SUBMSG_LENGTH_INVALID: 205 — submessage length points past end of buffer
    CHECK(ERR_SUBMSG_LENGTH_INVALID == 205);
    DONE();    DONE(); ih[15] == 0xFF); }
    // BLUE: ESC[34m — macros concatenate as string literals
    CHECK(std::string(BLUE "x" DEF) == "[34mx[m");
    // BRIGHT: ESC[1m — bold-on attribute
    CHECK(is_sgr(BRIGHT, "1"));
    // B_BLUE: ESC[34;1m — colour code then semicolon then bold
    CHECK(std::string(B_BLUE).find(";1m") != std::string::npos);
    // B_GREEN: ESC[32;1m — bold green
    CHECK(std::string(B_GREEN).substr(2,2) == "32");
    // B_MAGENTA: ESC[35;1m — bold magenta
    CHECK(std::string(B_MAGENTA).substr(2,2) == "35");
    // B_RED: ESC[31;1m — bold red; concatenates correctly
    CHECK(std::string(B_RED "x" DEF) == "[31;1mx[m");
    // B_WHITE: ESC[37;1m — bold white
    CHECK(std::string(B_WHITE).substr(2,2) == "37");
    // B_YELLOW: ESC[33;1m — bold yellow
    CHECK(std::string(B_YELLOW).substr(2,2) == "33");
    // CYAN: ESC[36m — foreground cyan, no bold variant
    CHECK(is_sgr(CYAN, "36"));
    // DEF: ESC[m — resets all SGR attributes
    CHECK(std::string(DEF) == "[m");
    // GREEN: ESC[32m — foreground green
    CHECK(is_sgr(GREEN, "32"));
    // MAGENTA: ESC[35m — foreground magenta
    CHECK(is_sgr(MAGENTA, "35"));
    // RED: ESC[31m — foreground red
    CHECK(is_sgr(RED, "31"));
    // WHITE: ESC[37m — foreground white
    CHECK(is_sgr(WHITE, "37"));
    // YELLOW: ESC[33m — foreground yellow
    CHECK(is_sgr(YELLOW, "33"));
    // ERR_CDRMESSAGE_BUFFER_FULL: 101 — CDR write exceeded buffer capacity
    CHECK(ERR_CDRMESSAGE_BUFFER_FULL == 101);
    // ERR_MESSAGE_NOT_RTPS: 202 — stream lacks RTPS protocol identifier
    CHECK(ERR_MESSAGE_NOT_RTPS == 202);
    // ERR_MESSAGE_TOO_SHORT: 201 — stream shorter than a valid RTPS header
    CHECK(ERR_MESSAGE_TOO_SHORT == 201);
    // ERR_MESSAGE_VERSION_UNSUPPORTED: 203 — protocol version not supported
    CHECK(ERR_MESSAGE_VERSION_UNSUPPORTED == 203);
    // ERR_SUBMSGHEADER_TOO_SHORT: 204 — fewer than 4 bytes for a submessage header
    CHECK(ERR_SUBMSGHEADER_TOO_SHORT == 204);
    // ERR_SUBMSG_LENGTH_INVALID: 205 — submessage length points past end of buffer
    CHECK(ERR_SUBMSG_LENGTH_INVALID == 205);
    DONE();
}
