// Row: StatelessWriter.cpp StatelessWriter::~StatelessWriter. Forgets every reader locator with its queues; nothing is
// sent on destruction.
#include <type_traits>
#include "u4f6a463312/common.hpp"
using namespace uf;
static_assert(std::has_virtual_destructor<StatelessWriter>::value, "destroyed through a writer pointer");
int main() {
    std::vector<Sent> s;
    RTPSWriter* w = makeWriter(4, s);
    static_cast<StatelessWriter*>(w)->reader_locator_add(loc(1), false);
    static_cast<StatelessWriter*>(w)->reader_locators[0].unsent_changes = {chg(1)};
    delete w;                                                          // through the base pointer
    CHECK(s.empty());
    return done("28_StatelessWriter__dtor_StatelessWriter");
}
