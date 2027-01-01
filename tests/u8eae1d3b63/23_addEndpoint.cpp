// Row: addEndpoint. Theorems: parse_spec, parse_reject, attach_locs, attach_mem, attach_keeps.
#include "u8eae1d3b63/common.hpp"
using namespace ub;

int main() {
    RTPSWriter w(guid(1, 0x03), NO_KEY, BEST_EFFORT, STATELESS, {loc(1)}, {}, true, 2);
    RTPSReader r(guid(2, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(1)}, {}, false, 2);
    ListenThread t;
    t.locList = {loc(1), loc(2)};
    // parse_spec: 'W' and 'R' are accepted; attach_mem: the endpoint joins the set of its own type
    CHECK(addEndpoint(t, &w, 'W') == 0 && t.assocWriters.size() == 1 && t.assocWriters[0] == &w && t.assocReaders.empty());
    CHECK(addEndpoint(t, &r, 'R') == 0 && t.assocReaders.size() == 1 && t.assocReaders[0] == &r);
    // attach_keeps: every endpoint already attached, of either type, is kept
    RTPSWriter w2(guid(3, 0x03), NO_KEY, BEST_EFFORT, STATELESS, {loc(1)}, {}, true, 2);
    CHECK(addEndpoint(t, &w2, 'W') == 0 && t.assocWriters.size() == 2 && t.assocWriters[0] == &w && t.assocReaders[0] == &r);
    // attach_locs: attaching keeps the thread's locators
    CHECK(t.locList.size() == 2 && t.locList[0] == loc(1) && t.locList[1] == loc(2));
    // parse_spec ('X') / parse_reject: any other character is the incorrect-endpoint-type error, nothing attached
    const std::size_t nw = t.assocWriters.size(), nr = t.assocReaders.size();
    for (char c : {'X', 'w', 'r', '\0', 'Z', ' '}) CHECK(addEndpoint(t, &w, c) == ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE);
    CHECK(t.assocWriters.size() == nw && t.assocReaders.size() == nr);
    // a null endpoint is refused as well
    CHECK(addEndpoint(t, nullptr, 'W') == ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE && t.assocWriters.size() == nw);
    // live: a thread with an attached endpoint is live, an empty one is not
    ListenThread empty;
    CHECK(t.live() && !empty.live());
    return done("23_addEndpoint");
}
