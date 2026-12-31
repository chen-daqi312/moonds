// tests/test_p03745736ad_port.cpp — unit p03745736ad: one self-registering check group per row of
// .einsteinOS/port/p03745736ad.tsv. CHECK (tests/check.hpp), not assert, so it runs in Release.
#include "moonds/rtps/Endpoint.hpp"
#include "moonds/rtps/RTPSWriter.hpp"
#include "moonds/rtps/ReaderLocator.hpp"
#include "moonds/rtps/StatelessWriter.hpp"
#include "moonds/rtps/rtps_messages.hpp"
#include "moonds/version.h"
#include "check.hpp"
#include <cstring>
#include <string>
#include <type_traits>
#include <vector>

using namespace moonds::rtps;

static std::vector<void (*)()>& rows() { static std::vector<void (*)()> r; return r; }
struct Row { explicit Row(void (*f)()) { rows().push_back(f); } };
int main() { for (auto f : rows()) f(); DONE(); }

inline GUID_t make_guid(octet tag) { GUID_t g{}; g.guidPrefix.value.fill(tag); g.entityId.value = {0,0,tag,0x02}; return g; }
inline Locator_t make_locator(uint32_t port, octet last) { Locator_t l; l.port=port; l.address[15]=last; return l; }
inline bool same_time(const Time_t& a, const Time_t& b) { return a.seconds==b.seconds && a.fraction==b.fraction; }
inline CacheChange_t change_with_sn(int64_t sn) { CacheChange_t c; c.sequenceNumber=fromInt64(sn); return c; }

// Row: Endpoint.h Endpoint — an endpoint keeps the GUID, topic kind, reliability, state kind and
// both locator lists it was built with, and is polymorphic (writers derive from it).
static void row_endpoint() {
    LocatorList_t uni{make_locator(7400,1)}, multi{make_locator(7401,2),make_locator(7402,3)};
    Endpoint e(make_guid(0x11),WITH_KEY,RELIABLE,STATEFUL,uni,multi);
    CHECK(e.guid==make_guid(0x11)); CHECK(e.topicKind==WITH_KEY); CHECK(e.reliabilityKind==RELIABLE);
    CHECK(e.stateKind==STATEFUL); CHECK(e.unicastLocatorList.size()==1&&e.unicastLocatorList[0]==uni[0]);
    CHECK(e.multicastLocatorList.size()==2&&e.multicastLocatorList[1]==multi[1]);
    CHECK(std::has_virtual_destructor<Endpoint>::value);
    CHECK(NO_KEY!=WITH_KEY&&BEST_EFFORT!=RELIABLE&&STATELESS!=STATEFUL);
}
static Row reg_endpoint(row_endpoint);
// end row 1

// Row: RTPSWriter.h WriterParams — defaults are no key, best effort, stateless, push mode, the
// HistoryCache default depth and the RTPS default timing; a writer built from params takes every field.
static void row_writer_params() {
    WriterParams d;
    CHECK(d.topicKind==NO_KEY); CHECK(d.reliabilityKind==BEST_EFFORT); CHECK(d.stateKind==STATELESS);
    CHECK(d.pushMode); CHECK(d.historySize==HISTORYCACHE_DEFAULT_CAPACITY);
    CHECK(d.unicastLocatorList.empty()&&d.multicastLocatorList.empty());
    CHECK(same_time(d.heartbeatPeriod,HEARTBEAT_PERIOD_DEFAULT));
    CHECK(same_time(d.nackResponseDelay,NACK_RESPONSE_DELAY_DEFAULT));
    CHECK(same_time(d.nackSuppressionDuration,NACK_SUPPRESSION_DURATION_DEFAULT));
    WriterParams p; p.topicKind=WITH_KEY; p.reliabilityKind=RELIABLE; p.stateKind=STATEFUL;
    p.pushMode=false; p.historySize=3; p.unicastLocatorList={make_locator(7410,9)};
    p.heartbeatPeriod=Time_t{1,5u}; p.nackResponseDelay=Time_t{0,7u}; p.nackSuppressionDuration=Time_t{2,0u};
    RTPSWriter w(make_guid(0x22),p);
    CHECK(w.guid==make_guid(0x22)); CHECK(w.topicKind==WITH_KEY&&w.reliabilityKind==RELIABLE&&w.stateKind==STATEFUL);
    CHECK(!w.pushMode); CHECK(w.writer_cache.get_capacity()==3);
    CHECK(w.unicastLocatorList.size()==1&&w.unicastLocatorList[0]==make_locator(7410,9));
    CHECK(w.multicastLocatorList.empty());
    CHECK(same_time(w.heartbeatPeriod,Time_t{1,5u})); CHECK(same_time(w.nackResponseDelay,Time_t{0,7u}));
    CHECK(same_time(w.nackSuppressionDuration,Time_t{2,0u})); CHECK(toInt64(w.lastChangeSequenceNumber)==0);
}
static Row reg_writer_params(row_writer_params);
// end row 2

// Row: RTPSWriter.h RTPSWriter — a writer is an Endpoint; new_change issues 1, 2, 3, ... and stamps the
// writer's GUID, kind, handle and data on the change, without adding it to the writer's history.
static void row_rtps_writer() {
    CHECK((std::is_base_of<Endpoint,RTPSWriter>::value));
    LocatorList_t none; RTPSWriter w(make_guid(0x33),NO_KEY,BEST_EFFORT,STATELESS,none,none,true,5);
    CHECK(w.pushMode); CHECK(w.writer_cache.get_capacity()==5);
    CHECK(same_time(w.heartbeatPeriod,HEARTBEAT_PERIOD_DEFAULT)); CHECK(toInt64(w.lastChangeSequenceNumber)==0);
    InstanceHandle_t h{}; h[0]=0x5A;
    CacheChange_t c1=w.new_change(ALIVE,{1,2,3},h), c2=w.new_change(NOT_ALIVE_DISPOSED,{},h);
    CHECK(toInt64(c1.sequenceNumber)==1); CHECK(toInt64(c2.sequenceNumber)==2);
    CHECK(toInt64(w.lastChangeSequenceNumber)==2); CHECK(c1.writerGUID==make_guid(0x33));
    CHECK(c1.kind==ALIVE&&c2.kind==NOT_ALIVE_DISPOSED);
    CHECK(c1.data==std::vector<octet>({1,2,3})&&c2.data.empty()); CHECK(c1.instanceHandle[0]==0x5A);
    CHECK(w.writer_cache.changes.empty()); CHECK(w.writer_cache.add_change(c1));
    CHECK(w.writer_cache.changes.size()==1); CHECK(toInt64(w.writer_cache.get_seq_num_max())==1);
}
static Row reg_rtps_writer(row_rtps_writer);
// end row 3

// Row: ReaderLocator.h ReaderLocator — starts with nothing unsent or requested; next_* hand out the lowest
// sequence number first and remove it; requested_changes_set replaces the requested list with one entry
// per listed sequence number (the history need not hold it) and reports whether the list is non-empty.
static void row_reader_locator() {
    ReaderLocator rl(make_locator(7420,4),true);
    CHECK(rl.locator==make_locator(7420,4)); CHECK(rl.expectsInlineQos);
    CHECK(rl.unsent_changes.empty()&&rl.requested_changes.empty());
    CacheChange_t out; CHECK(!rl.next_unsent_change(out)); CHECK(!rl.next_requested_change(out));
    rl.unsent_changes={change_with_sn(3),change_with_sn(1),change_with_sn(2)};
    CHECK(rl.next_unsent_change(out)&&toInt64(out.sequenceNumber)==1);
    CHECK(rl.next_unsent_change(out)&&toInt64(out.sequenceNumber)==2); CHECK(rl.unsent_changes.size()==1);
    HistoryCache hist(10); CHECK(hist.add_change(change_with_sn(5))); CHECK(hist.add_change(change_with_sn(6)));
    CHECK(rl.requested_changes_set({fromInt64(6),fromInt64(9),fromInt64(5)},hist));
    CHECK(rl.requested_changes.size()==3);  // one entry per requested number, even 9 which the history lacks
    CHECK(rl.requested_changes_set({fromInt64(5)},hist)); CHECK(rl.requested_changes.size()==1);  // old list replaced
    CHECK(rl.requested_changes_set({fromInt64(6),fromInt64(5)},hist));
    CHECK(rl.next_requested_change(out)&&toInt64(out.sequenceNumber)==5);
    CHECK(rl.next_requested_change(out)&&toInt64(out.sequenceNumber)==6); CHECK(!rl.next_requested_change(out));
}
static Row reg_reader_locator(row_reader_locator);
// end row 4

// Row: StatelessWriter.h StatelessWriter — an RTPSWriter whose state kind is always STATELESS; it adds
// each locator once, removes only present ones, and unsent_changes_reset makes every change in the
// history unsent again for every locator and sends it.
static void row_stateless_writer() {
    CHECK((std::is_base_of<RTPSWriter,StatelessWriter>::value));
    LocatorList_t none; StatelessWriter w(make_guid(0x44),NO_KEY,BEST_EFFORT,none,none,true,8);
    CHECK(w.stateKind==STATELESS); CHECK(w.reader_locators.empty());
    WriterParams p; p.stateKind=STATEFUL; p.historySize=4; StatelessWriter wp(make_guid(0x45),p);
    CHECK(wp.stateKind==STATELESS); CHECK(wp.writer_cache.get_capacity()==4);
    CHECK(w.reader_locator_add(make_locator(7430,1),false));
    CHECK(!w.reader_locator_add(make_locator(7430,1),true));
    CHECK(w.reader_locator_add(make_locator(7431,2),true)); CHECK(w.reader_locators.size()==2);
    CHECK(!w.reader_locators[0].expectsInlineQos);
    int sent=0; w.send_fn=[&](const Locator_t&,const CDRMessage_t&){++sent;return true;};
    CHECK(w.writer_cache.add_change(w.new_change(ALIVE,{1},InstanceHandle_t{})));
    CHECK(w.writer_cache.add_change(w.new_change(ALIVE,{2},InstanceHandle_t{})));
    CHECK(sent==4);                              // each add is sent to both locators at once
    w.unsent_changes_reset(); CHECK(sent==8);    // reset re-sends the whole history to every locator
    for (const ReaderLocator& rl : w.reader_locators) CHECK(rl.unsent_changes.empty());
    CHECK(w.reader_locator_remove(make_locator(7430,1)));
    CHECK(!w.reader_locator_remove(make_locator(7430,1)));
    CHECK(w.reader_locators.size()==1&&w.reader_locators[0].locator==make_locator(7431,2));
}
static Row reg_stateless_writer(row_stateless_writer);
// end row 5

// Row: eprosimartps_version.h VERSION_MAJOR — the major number is the integer constant 0.
static void row_version_major() { static_assert(VERSION_MAJOR==0,""); CHECK(VERSION_MAJOR==0); }
static Row reg_version_major(row_version_major);
// end row 6

// Row: eprosimartps_version.h VERSION_MINOR — the minor number is the integer constant 0.
static void row_version_minor() { static_assert(VERSION_MINOR==0,""); CHECK(VERSION_MINOR==0); }
static Row reg_version_minor(row_version_minor);
// end row 7

// Row: eprosimartps_version.h VERSION_RELEA — the release number is the integer constant 1.
static void row_version_relea() { static_assert(VERSION_RELEA==1,""); CHECK(VERSION_RELEA==1); }
static Row reg_version_relea(row_version_relea);
// end row 8

// Row: eprosimartps_version.h VERSION_STR — the string is "0.0.1", i.e. MAJOR.MINOR.RELEA spelled out.
static void row_version_str() {
    CHECK(std::strcmp(VERSION_STR,"0.0.1")==0);
    CHECK(std::to_string(VERSION_MAJOR)+"."+std::to_string(VERSION_MINOR)+"."+std::to_string(VERSION_RELEA)==VERSION_STR);
}
static Row reg_version_str(row_version_str);
// end row 9

// Row: rtps_all.h Endianness_t — an enum of two distinct byte orders, little = 0 and big = 1, and the
// host default is the order this machine actually stores a 16-bit integer in.
static void row_endianness() {
    CHECK(std::is_enum<Endianness_t>::value); CHECK(LITTLEEND==0&&BIGEND==1);
    const uint16_t probe=0x0102; unsigned char first; std::memcpy(&first,&probe,1);
    CHECK(DEFAULT_ENDIAN==(first==0x01?BIGEND:LITTLEEND));
}
static Row reg_endianness(row_endianness);
// end row 10
