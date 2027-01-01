// Row: ReaderLocator.cpp ReaderLocator::~ReaderLocator. The change lists are values: destroying the locator frees them
// and leaves the writer's history untouched.
#include <memory>
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    HistoryCache h(4); h.add_change(chg(1));
    std::unique_ptr<ReaderLocator> rl(new ReaderLocator(loc(1), false));
    rl->requested_changes_set({sn(1)}, h);
    rl->unsent_changes = h.changes;
    rl.reset();
    CHECK(rl == nullptr && h.changes.size() == 1 && h.get_change(sn(1), nullptr));
    return done("20_ReaderLocator__dtor_ReaderLocator");
}
