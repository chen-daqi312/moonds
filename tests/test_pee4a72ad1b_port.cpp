// tests/test_pee4a72ad1b_port.cpp - unit pee4a72ad1b corrected via heredoc.
// 25 definitions: CacheChange_t, ChangeKind_t, InstanceHandle_t, 15 colors, 7 errors.
#include "moonds/rtps/CacheChange.hpp"
#include "moonds/colors.h"
#include "moonds/rtps_error_codes.h"
#include "moonds/rtps/Participant.hpp"
#include "check.hpp"
#include <array>
#include <string>
#include <type_traits>
static_assert(std::is_class<moonds::rtps::CacheChange_t>::value,"CacheChange_t");
static_assert(std::is_enum<moonds::rtps::ChangeKind_t>::value,"ChangeKind_t");
static_assert(moonds::rtps::ALIVE==0,"ALIVE=0");
static_assert(moonds::rtps::NOT_ALIVE_DISPOSED==1,"NOT_ALIVE_DISPOSED=1");
static_assert(moonds::rtps::NOT_ALIVE_UNREGISTERED==2,"NOT_ALIVE_UNREGISTERED=2");
static_assert(sizeof(moonds::rtps::InstanceHandle_t)==16,"InstanceHandle_t 16B");
static_assert((std::is_same<moonds::rtps::InstanceHandle_t,
               std::array<moonds::rtps::octet,16>>::value),"InstanceHandle_t alias");
static_assert(sizeof(DEF)==4,"DEF");
static_assert(sizeof(BRIGHT)==5,"BRIGHT");
static_assert(sizeof(BLUE)==6,"BLUE");
static_assert(sizeof(GREEN)==6,"GREEN");
static_assert(sizeof(YELLOW)==6,"YELLOW");
static_assert(sizeof(MAGENTA)==6,"MAGENTA");
static_assert(sizeof(CYAN)==6,"CYAN");
static_assert(sizeof(WHITE)==6,"WHITE");
static_assert(sizeof(RED)==6,"RED");
static_assert(sizeof(B_RED)==8,"B_RED");
static_assert(sizeof(B_GREEN)==8,"B_GREEN");
static_assert(sizeof(B_YELLOW)==8,"B_YELLOW");
static_assert(sizeof(B_BLUE)==8,"B_BLUE");
static_assert(sizeof(B_MAGENTA)==8,"B_MAGENTA");
static_assert(sizeof(B_WHITE)==8,"B_WHITE");
static bool is_sgr(const char* s, const char* p) {
    return std::string(s) == std::string("\x1b[") + p + "m";
}
int main() {
    using namespace moonds::rtps;
    CacheChange_t c;
    CHECK(c.kind == ALIVE);
    CHECK(c.data.empty());
    CHECK(ALIVE != NOT_ALIVE_DISPOSED);
    CHECK(ALIVE != NOT_ALIVE_UNREGISTERED);
    CHECK(NOT_ALIVE_DISPOSED != NOT_ALIVE_UNREGISTERED);
    InstanceHandle_t ih{};
    CHECK(ih[0] == 0);
    CHECK(ih[15] == 0);
    CHECK(is_sgr(BLUE,"34"));
    CHECK(is_sgr(BRIGHT,"1"));
    CHECK(is_sgr(B_BLUE,"34;1"));
    CHECK(is_sgr(B_GREEN,"32;1"));
    CHECK(is_sgr(B_MAGENTA,"35;1"));
    CHECK(is_sgr(B_RED,"31;1"));
    CHECK(is_sgr(B_WHITE,"37;1"));
    CHECK(is_sgr(B_YELLOW,"33;1"));
    CHECK(is_sgr(CYAN,"36"));
    CHECK(is_sgr(DEF,""));
    CHECK(is_sgr(GREEN,"32"));
    CHECK(is_sgr(MAGENTA,"35"));
    CHECK(is_sgr(RED,"31"));
    CHECK(is_sgr(WHITE,"37"));
    CHECK(is_sgr(YELLOW,"33"));
    CHECK(ERR_CDRMESSAGE_BUFFER_FULL==101);
    CHECK(ERR_MESSAGE_NOT_RTPS==202);
    CHECK(ERR_MESSAGE_TOO_SHORT==201);
    CHECK(ERR_MESSAGE_VERSION_UNSUPPORTED==203);
    CHECK(ERR_SUBMSGHEADER_TOO_SHORT==204);
    CHECK(ERR_SUBMSG_LENGTH_INVALID==205);
    // CacheChange_t (CacheChange.h, struct)
    { CacheChange_t x; x.kind=NOT_ALIVE_DISPOSED; CHECK(x.kind==NOT_ALIVE_DISPOSED); }
    // ChangeKind_t (CacheChange.h, enum ALIVE=0)
    CHECK(static_cast<int>(ALIVE)==0);
    // ChangeKind_t NOT_ALIVE_DISPOSED=1
    CHECK(static_cast<int>(NOT_ALIVE_DISPOSED)==1);
    // ChangeKind_t NOT_ALIVE_UNREGISTERED=2
    CHECK(static_cast<int>(NOT_ALIVE_UNREGISTERED)==2);
    // InstanceHandle_t (CacheChange.h, alias array<octet,16>)
    { InstanceHandle_t x{}; x[7]=0xAB; CHECK(x[7]==0xAB); }
    // BLUE (colors.h, ESC[34m)
    CHECK(is_sgr(BLUE,"34"));
    // BRIGHT (colors.h, ESC[1m)
    CHECK(is_sgr(BRIGHT,"1"));
    // B_BLUE (colors.h, ESC[34;1m)
    CHECK(is_sgr(B_BLUE,"34;1"));
    // B_GREEN (colors.h, ESC[32;1m)
    CHECK(is_sgr(B_GREEN,"32;1"));
    // B_MAGENTA (colors.h, ESC[35;1m)
    CHECK(is_sgr(B_MAGENTA,"35;1"));
    // B_RED (colors.h, ESC[31;1m)
    CHECK(is_sgr(B_RED,"31;1"));
    // B_WHITE (colors.h, ESC[37;1m)
    CHECK(is_sgr(B_WHITE,"37;1"));
    // B_YELLOW (colors.h, ESC[33;1m)
    CHECK(is_sgr(B_YELLOW,"33;1"));
    // CYAN (colors.h, ESC[36m)
    CHECK(is_sgr(CYAN,"36"));
    // DEF (colors.h, ESC[m)
    CHECK(is_sgr(DEF,""));
    // GREEN (colors.h, ESC[32m)
    CHECK(is_sgr(GREEN,"32"));
    // MAGENTA (colors.h, ESC[35m)
    CHECK(is_sgr(MAGENTA,"35"));
    // RED (colors.h, ESC[31m)
    CHECK(is_sgr(RED,"31"));
    // WHITE (colors.h, ESC[37m)
    CHECK(is_sgr(WHITE,"37"));
    // YELLOW (colors.h, ESC[33m)
    CHECK(is_sgr(YELLOW,"33"));
    // ERR_CDRMESSAGE_BUFFER_FULL (rtps_error_codes.h, 101)
    CHECK(ERR_CDRMESSAGE_BUFFER_FULL==101);
    // ERR_MESSAGE_NOT_RTPS (rtps_error_codes.h, 202)
    CHECK(ERR_MESSAGE_NOT_RTPS==202);
    // ERR_MESSAGE_TOO_SHORT (rtps_error_codes.h, 201)
    CHECK(ERR_MESSAGE_TOO_SHORT==201);
    // ERR_MESSAGE_VERSION_UNSUPPORTED (rtps_error_codes.h, 203)
    CHECK(ERR_MESSAGE_VERSION_UNSUPPORTED==203);
    // ERR_SUBMSGHEADER_TOO_SHORT (rtps_error_codes.h, 204)
    CHECK(ERR_SUBMSGHEADER_TOO_SHORT==204);
    // ERR_SUBMSG_LENGTH_INVALID (rtps_error_codes.h, 205)
    CHECK(ERR_SUBMSG_LENGTH_INVALID==205);
    // ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE (rtps_error_codes.h, 301): returned by the participant
    CHECK(ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE==301);
    {
        GuidPrefix_t prefix{};
        Participant p(prefix);
        GUID_t wg; wg.guidPrefix = prefix; wg.entityId = EntityId_t(0, 0, 1, 0x02);  // user writer, keyed
        GUID_t rg; rg.guidPrefix = prefix; rg.entityId = EntityId_t(0, 0, 2, 0x07);  // user reader, keyed
        GUID_t bw; bw.guidPrefix = prefix; bw.entityId = EntityId_t(0, 1, 0, 0xC2);  // built-in writer
        Endpoint w(wg, WITH_KEY, BEST_EFFORT, STATELESS, {}, {});
        Endpoint r(rg, WITH_KEY, BEST_EFFORT, STATELESS, {}, {});
        Endpoint b(bw, WITH_KEY, BEST_EFFORT, STATELESS, {}, {});
        CHECK(p.addWriter(&r) == ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE);
        CHECK(p.addReader(&w) == ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE);
        CHECK(p.addWriter(nullptr) == ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE);
        CHECK(p.addReader(nullptr) == ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE);
        CHECK(p.writers().empty() && p.readers().empty());
        CHECK(p.addWriter(&w) == 0);
        CHECK(p.addWriter(&b) == 0);
        CHECK(p.addReader(&r) == 0);
        CHECK(p.writers().size() == 2 && p.readers().size() == 1);
    }
    DONE();
}
