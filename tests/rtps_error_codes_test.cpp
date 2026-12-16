// rtps_error_codes_test.cpp — unit pcf1f959e16
// One block per statement in rtps_error_codes.h:
//   ERR_CDRMESSAGE_BUFFER_FULL is a #define (macro) with integer value 10.
//   Writers throw it (as int) when the buffer has no room.
//   Callers catch it and return false (createHeader, createSubmessageHeader).
// Exits 0 on success, non-zero on failure.

#include "eprosimartps/rtps_error_codes.h"
#include "eprosimartps/CDRMessageCreator.h"
#include "eprosimartps/rtps_messages.h"

#include <cstdio>
#include <cstdlib>

#define EXPECT(cond, msg) \
    do { if (!(cond)) { fprintf(stderr, "FAIL: %s\n", msg); exit(1); } } while (0)

// Helper: call f(); return true if it threw (int)ERR_CDRMESSAGE_BUFFER_FULL.
template <typename F>
static bool catches_full(F f)
{
    try { f(); return false; }
    catch (int e) { return e == ERR_CDRMESSAGE_BUFFER_FULL; }
}

int main()
{
    // -----------------------------------------------------------------------
    // E1. ERR_CDRMESSAGE_BUFFER_FULL is a macro with integer value 10.
    //     The preprocessor replaces it with the constant before compilation,
    //     so a switch() with a case for the value must compile and match.
    // -----------------------------------------------------------------------
    {
        int code = ERR_CDRMESSAGE_BUFFER_FULL;
        EXPECT(code == 10, "E1: ERR_CDRMESSAGE_BUFFER_FULL must equal 10");

        // Usable as a case label (required for a macro that expands to a constant).
        switch (code) {
            case ERR_CDRMESSAGE_BUFFER_FULL:
                break;  // expected path
            default:
                EXPECT(false, "E1: switch on ERR_CDRMESSAGE_BUFFER_FULL must match");
        }
    }

    // -----------------------------------------------------------------------
    // E2. addData throws ERR_CDRMESSAGE_BUFFER_FULL (as int) on buffer overflow.
    //     The thrown value is exactly ERR_CDRMESSAGE_BUFFER_FULL; no other int
    //     is thrown.
    // -----------------------------------------------------------------------
    {
        CDRMessage_t m;
        CDRMessageCreator::initCDRMsg(&m, 2u);

        octet three[3] = {0x11, 0x22, 0x33};
        bool threw_correct = catches_full([&] {
            CDRMessageCreator::addData(&m, three, 3u);
        });
        EXPECT(threw_correct, "E2: addData overflow must throw ERR_CDRMESSAGE_BUFFER_FULL");
    }

    // -----------------------------------------------------------------------
    // E3. addOctet throws ERR_CDRMESSAGE_BUFFER_FULL on a full buffer.
    // -----------------------------------------------------------------------
    {
        CDRMessage_t m;
        CDRMessageCreator::initCDRMsg(&m, 0u);  // zero capacity: every write overflows
        EXPECT(catches_full([&] { CDRMessageCreator::addOctet(&m, 0xFFu); }),
               "E3: addOctet on zero-capacity buffer must throw ERR_CDRMESSAGE_BUFFER_FULL");
    }

    // -----------------------------------------------------------------------
    // E4. addUshort throws ERR_CDRMESSAGE_BUFFER_FULL on a full buffer.
    //     Both endianness paths are covered.
    // -----------------------------------------------------------------------
    {
        CDRMessage_t m;

        m.msg_endian = LITTLEEND;
        CDRMessageCreator::initCDRMsg(&m, 0u);
        EXPECT(catches_full([&] { CDRMessageCreator::addUshort(&m, 0x1234u); }),
               "E4: addUshort LITTLEEND on empty buffer must throw ERR_CDRMESSAGE_BUFFER_FULL");

        m.msg_endian = BIGEND;
        CDRMessageCreator::initCDRMsg(&m, 0u);
        EXPECT(catches_full([&] { CDRMessageCreator::addUshort(&m, 0x1234u); }),
               "E4: addUshort BIGEND on empty buffer must throw ERR_CDRMESSAGE_BUFFER_FULL");
    }

    // -----------------------------------------------------------------------
    // E5. appendMsg throws ERR_CDRMESSAGE_BUFFER_FULL when the source bytes
    //     do not fit in the destination.  The exception propagates; callers
    //     that need a bool result catch it themselves (createHeader,
    //     createSubmessageHeader).
    // -----------------------------------------------------------------------
    {
        CDRMessage_t first, second;
        CDRMessageCreator::initCDRMsg(&first, 2u);
        CDRMessageCreator::initCDRMsg(&second, 8u);
        octet payload[5] = {1, 2, 3, 4, 5};
        CDRMessageCreator::addData(&second, payload, 5u);

        // first has only 2 free bytes; second has 5 written bytes: overflow.
        EXPECT(catches_full([&] { CDRMessageCreator::appendMsg(&first, &second); }),
               "E5: appendMsg overflow must throw ERR_CDRMESSAGE_BUFFER_FULL");
        // first must remain untouched after the failed append.
        EXPECT(first.w_pos == 0u,
               "E5: failed appendMsg must leave destination w_pos unchanged");
    }

    // -----------------------------------------------------------------------
    // E6. The exception is an int — a catch (int) block catches it and a
    //     catch (const char*) block does not.
    // -----------------------------------------------------------------------
    {
        CDRMessage_t m;
        CDRMessageCreator::initCDRMsg(&m, 0u);

        bool caught_int = false;
        bool caught_other = false;
        try {
            CDRMessageCreator::addOctet(&m, 0u);
        } catch (int) {
            caught_int = true;
        } catch (...) {
            caught_other = true;
        }
        EXPECT(caught_int && !caught_other,
               "E6: buffer-full exception must be caught as int, not as anything else");
    }

    // -----------------------------------------------------------------------
    // E7. ERR_CDRMESSAGE_BUFFER_FULL is distinct from the other codes
    //     defined in rtps_error_codes.h (ERR_WRITER_INCORRECT_DATATYPE,
    //     ERR_READER_INCORRECT_DATATYPE).
    // -----------------------------------------------------------------------
    {
        EXPECT(ERR_CDRMESSAGE_BUFFER_FULL != ERR_WRITER_INCORRECT_DATATYPE,
               "E7: ERR_CDRMESSAGE_BUFFER_FULL must differ from ERR_WRITER_INCORRECT_DATATYPE");
        EXPECT(ERR_CDRMESSAGE_BUFFER_FULL != ERR_READER_INCORRECT_DATATYPE,
               "E7: ERR_CDRMESSAGE_BUFFER_FULL must differ from ERR_READER_INCORRECT_DATATYPE");
        EXPECT(ERR_WRITER_INCORRECT_DATATYPE != ERR_READER_INCORRECT_DATATYPE,
               "E7: ERR_WRITER_INCORRECT_DATATYPE must differ from ERR_READER_INCORRECT_DATATYPE");
    }

    printf("OK: rtps_error_codes E1-E7\n");
    return 0;
}
