// Sentence: refman.tex documents 33 distinct classes and structures, including every class
// declared in the headers of this snapshot.
#include "check.hpp"
#include "moonds/docs/doc_structure.hpp"
#include "moonds/rtps/CDRMessage.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
#include "moonds/rtps/HistoryCache.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
#include "moonds/rtps/Participant.hpp"
#include "moonds/rtps/StatelessWriter.hpp"
#include "moonds/rtps/rtps_messages.hpp"
using namespace moonds::docs;
namespace r = moonds::rtps;

// every header class of the snapshot is declared in moonds as well
template <class... T> constexpr int declared() { return sizeof...(T); }
static_assert(declared<r::CDRMessage, r::CDRMessageCreator, r::HistoryCache, r::MessageReceiver,
                       r::Participant, r::Header_t, r::SubmessageHeader_t, r::SubmsgData_t,
                       r::SubmsgHeartbeat_t, r::SubmsgAcknack_t, r::SubmsgGap_t, r::SubmsgInfoTS_t,
                       r::CDRMessage_t, r::StatelessWriter>() == 14, "14 header classes");

int main() {
    CHECK(refmanClasses().size() == 33);
    CHECK(distinctCount(refmanClasses()) == 33);
    CHECK(headerClasses().size() == 14);
    CHECK(coversAll(refmanClasses(), headerClasses()));
    CHECK(!coversAll(refmanClasses(), {"NotAClass"}));
    DONE();
}
