// ua53376377d · ParticipantTestChecks [S8]: the second and third writers share one locator list, so one
// listen thread serves both.
#include "ParticipantTest.hpp"
#include "check.hpp"
using namespace moonds;
using namespace moonds::pctest;
inline rtps::GuidPrefix_t pfx() { rtps::GuidPrefix_t g; for (unsigned i = 0; i < 12; ++i) g.value[i] = static_cast<rtps::octet>(i + 1); return g; }
int main() {
    rtps::Participant p(pfx());
    const std::size_t before = p.listenThreads().size();
    rtps::WriterParams shared = testWriterParams();
    shared.unicastLocatorList.push_back(testLocator());
    rtps::StatelessWriter* w2 = p.createStatelessWriter(shared);
    rtps::StatelessWriter* w3 = p.createStatelessWriter(shared);
    CHECK(w2 != nullptr && w3 != nullptr && w2 != w3);
    CHECK(p.listenThreads().size() == before + 1);            // writers_share_thread
    CHECK(p.isServed(w2, 'W', testLocator()) && p.isServed(w3, 'W', testLocator()));
    DONE();
}
