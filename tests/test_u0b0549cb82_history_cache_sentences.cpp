// Unit u0b0549cb82 -- HistoryCache.lean sentences (25 theorems).
#include "check.hpp"
#include "moonds/rtps/HistoryCache.hpp"
using namespace moonds::rtps;
static CacheChange_t ch(int64_t n){CacheChange_t c;c.sequenceNumber=make_seq_num(n);return c;}
static bool has(const HistoryCache&h,int64_t n){for(const auto&c:h.changes)if(to_int64(c.sequenceNumber)==n)return true;return false;}
int main(){
  // addChange_none_iff_full
  {HistoryCache h(2);h.add_change(ch(1));h.add_change(ch(2));
   CHECK(!h.add_change(ch(3)));CHECK(h.changes.size()==2&&!has(h,3));}
  // addChange_some_iff_room
  {HistoryCache h(1);CHECK(h.add_change(ch(7)));CHECK(h.changes.size()==1);}
  // addChange_succ_length
  {HistoryCache h(5);size_t b=h.changes.size();CHECK(h.add_change(ch(42)));CHECK(h.changes.size()==b+1);}
  // addChange_mem
  {HistoryCache h(3);h.add_change(ch(10));CHECK(has(h,10));}
  // addChange_prior_preserved
  {HistoryCache h(5);h.add_change(ch(1));h.add_change(ch(2));h.add_change(ch(3));
   CHECK(has(h,1)&&has(h,2)&&has(h,3));}
  // addChange_maxS
  {HistoryCache h(5);h.add_change(ch(100));CHECK(to_int64(h.get_seq_num_max())==100);
   h.add_change(ch(50));CHECK(to_int64(h.get_seq_num_max())==50);}
  // addChange_wf
  {HistoryCache h(3);h.add_change(ch(1));h.add_change(ch(2));h.add_change(ch(3));
   CHECK(h.changes.size()<=h.get_capacity());}
  // getChange_nil
  {HistoryCache h(5);CacheChange_t o;CHECK(!h.get_change(make_seq_num(1),&o));}
  // getChange_some_iff
  {HistoryCache h(5);h.add_change(ch(7));CacheChange_t o;
   CHECK(h.get_change(make_seq_num(7),&o));CHECK(!h.get_change(make_seq_num(99),&o));}
  // getChange_correct
  {HistoryCache h(5);h.add_change(ch(13));CacheChange_t o;
   CHECK(h.get_change(make_seq_num(13),&o));CHECK(to_int64(o.sequenceNumber)==13);}
  // getChange_mem
  {HistoryCache h(5);h.add_change(ch(21));CacheChange_t o;
   CHECK(h.get_change(make_seq_num(21),&o));CHECK(has(h,to_int64(o.sequenceNumber)));}
  // getChange_none_iff
  {HistoryCache h(5);h.add_change(ch(5));h.add_change(ch(6));CacheChange_t o;
   CHECK(!h.get_change(make_seq_num(99),&o));
   CHECK(h.get_change(make_seq_num(5),&o));CHECK(h.get_change(make_seq_num(6),&o));}
  // remove_by_change_eq_by_seqNum
  {HistoryCache a(5),b(5);a.add_change(ch(8));b.add_change(ch(8));
   CacheChange_t c8=ch(8);CHECK(a.remove_change(c8));CHECK(b.remove_change(make_seq_num(8)));
   CHECK(!has(a,8)&&!has(b,8));}
  // removeFirst_nil
  {HistoryCache h(5);CHECK(!h.remove_change(make_seq_num(1)));}
  // removeFirst_length
  {HistoryCache h(5);h.add_change(ch(3));h.add_change(ch(4));h.add_change(ch(5));
   size_t b=h.changes.size();CHECK(h.remove_change(make_seq_num(4)));CHECK(h.changes.size()+1==b);}
  // removeFirst_none_iff
  {HistoryCache h(5);h.add_change(ch(9));CHECK(!h.remove_change(make_seq_num(42)));CHECK(has(h,9));}
  // listMinMax_singleton
  {HistoryCache h(5);h.add_change(ch(7));h.add_change(ch(3));h.add_change(ch(11));
   h.remove_change(make_seq_num(7));h.remove_change(make_seq_num(3));
   CHECK(to_int64(h.get_seq_num_min())==to_int64(h.get_seq_num_max()));}
  // listMinMax_min_le_max
  {HistoryCache h(5);h.add_change(ch(5));h.add_change(ch(2));h.add_change(ch(8));
   h.remove_change(make_seq_num(5));
   CHECK(to_int64(h.get_seq_num_min())<=to_int64(h.get_seq_num_max()));}
  // listMinMax_nonempty_iff
  {HistoryCache h(2);h.add_change(ch(6));h.remove_change(make_seq_num(6));CHECK(h.changes.empty());}
  // getSeqNumMin_proj
  {HistoryCache h(5);SequenceNumber_t m=h.get_seq_num_min();CHECK(m.high==0&&m.low==0);}
  // getSeqNumMax_proj
  {HistoryCache h(5);h.add_change(ch(99));CHECK(to_int64(h.get_seq_num_max())==99);}
  // getChange_singleton
  {HistoryCache h(5);CacheChange_t c=ch(17);h.add_change(c);CacheChange_t o;
   CHECK(h.get_change(c.sequenceNumber,&o));CHECK(to_int64(o.sequenceNumber)==17);}
  // addChange_empty_then_getChange
  {HistoryCache h(1);CacheChange_t c=ch(55);CHECK(h.add_change(c));CacheChange_t o;
   CHECK(h.get_change(c.sequenceNumber,&o));CHECK(to_int64(o.sequenceNumber)==55);}
  // addChange_then_mem
  {HistoryCache h(5);h.add_change(ch(33));CHECK(has(h,33));}
  // insertion-order preservation
  {HistoryCache h(5);h.add_change(ch(1));h.add_change(ch(2));h.add_change(ch(3));
   CHECK(to_int64(h.changes[0].sequenceNumber)==1);
   CHECK(to_int64(h.changes[1].sequenceNumber)==2);
   CHECK(to_int64(h.changes[2].sequenceNumber)==3);}
  DONE();
}
