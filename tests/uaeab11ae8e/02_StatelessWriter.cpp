// Row: StatelessWriter.h StatelessWriter -> StatelessWriter.hpp StatelessWriter (type). A stateless writer is a
// writer endpoint that keeps a list of reader locators (not per-reader state) and a send hook plus send mutex.
#include <mutex>
#include <type_traits>
#include "uaeab11ae8e/common.hpp"
using namespace ua;

static_assert(std::is_base_of<RTPSWriter, StatelessWriter>::value, "a StatelessWriter is an RTPSWriter");
static_assert(std::is_same<decltype(StatelessWriter::reader_locators), std::vector<ReaderLocator>>::value, "locator list");
static_assert(std::is_same<decltype(StatelessWriter::sendMutex), std::mutex>::value, "send mutex");

int main() {
    std::vector<Sent> out;
    StatelessWriter* w = makeWriter(4, out);
    RTPSWriter* base = w;                           // usable through the writer interface
    CHECK(base->guid == mkguid());
    CHECK(base->stateKind == STATELESS);
    CHECK(w->reader_locators.empty());              // no locators until one is added
    CHECK(static_cast<bool>(w->send_fn));
    delete w;
    return done("02_StatelessWriter");
}
