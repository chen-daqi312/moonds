// Row: StatelessWriter.cpp StatelessWriter::~StatelessWriter. The writer forgets every reader locator before its
// history goes away and sends nothing while doing so.
#include <type_traits>
#include "uaeab11ae8e/common.hpp"
using namespace ua;

static_assert(std::is_nothrow_destructible<StatelessWriter>::value, "destructor must not throw");
static_assert(std::has_virtual_destructor<RTPSWriter>::value, "deleting through the base reaches ~StatelessWriter");

int main() {
    std::vector<Sent> s;
    {
        StatelessWriter* w = makeWriter(4, s);
        w->writer_cache.changes = {chg(1), chg(2)};
        w->reader_locator_add(loc(1), false);
        w->reader_locator_add(loc(2), true);
        RTPSWriter* base = w;
        delete base;                                                    // destroyed through the base pointer
    }
    CHECK(s.empty());                                                   // no send during destruction
    {
        StatelessWriter local(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 2);
        local.reader_locator_add(loc(5), false);
        local.reader_locators[0].unsent_changes = {chg(1)};
    }                                                                   // scope exit with queued work is fine
    return done("17_StatelessWriter__dtor_StatelessWriter");
}
