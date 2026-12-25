// Unit u2af07f54c6 — RtpsMessageTypes.lean (19 theorems), against RTPS message
// type definitions in rtps_messages.hpp and CDRMessageCreator.hpp.
// One block per sentence from the source semantics.
#include <cstring>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;

int main() {
    // s1: Header_t() sets version=PROTOCOLVERSION(2.1) and vendorId=VENDORID_UNKNOWN({0,0}).
    { Header_t h;
      CHECK(h.version.major==2 && h.version.minor==1);
      CHECK(h.vendorId.v[0]==0 && h.vendorId.v[1]==0); }

    // s2: The guid prefix is 12 octets; wire header = magic(4)+version(2)+vendor(2)+prefix(12)=20.
    { CHECK(RTPSMESSAGE_HEADER_SIZE==20); CHECK(sizeof(GuidPrefix_t)==12); }

    // s3: Submessage ids: PAD=0x01 ACKNACK=0x06 HEARTBEAT=0x07 GAP=0x08 INFO_TS=0x09
    //   INFO_SRC=0x0c INFO_REPLY_IP4=0x0d INFO_DST=0x0e INFO_REPLY=0x0f
    //   NACK_FRAG=0x12 HEARTBEAT_FRAG=0x13 DATA=0x15 DATA_FRAG=0x16.
    { CHECK(PAD==0x01);CHECK(ACKNACK==0x06);CHECK(HEARTBEAT==0x07);CHECK(GAP==0x08);
      CHECK(INFO_TS==0x09);CHECK(INFO_SRC==0x0c);CHECK(INFO_REPLY_IP4==0x0d);
      CHECK(INFO_DST==0x0e);CHECK(INFO_REPLY==0x0f);CHECK(NACK_FRAG==0x12);
      CHECK(HEARTBEAT_FRAG==0x13);CHECK(DATA==0x15);CHECK(DATA_FRAG==0x16); }

    // s4: The 13 codes are pairwise distinct and each fits in one octet. id_injective/id_lt_256
    { const SubmessageKind ks[13]={SUBMSG_PAD,SUBMSG_ACKNACK,SUBMSG_HEARTBEAT,SUBMSG_GAP,
        SUBMSG_INFO_TS,SUBMSG_INFO_SRC,SUBMSG_INFO_REPLY_IP4,SUBMSG_INFO_DST,
        SUBMSG_INFO_REPLY,SUBMSG_NACK_FRAG,SUBMSG_HEARTBEAT_FRAG,SUBMSG_DATA,SUBMSG_DATA_FRAG};
      for (int i=0;i<13;++i) for (int j=i+1;j<13;++j) CHECK(ks[i]!=ks[j]);
      for (int i=0;i<13;++i) CHECK(static_cast<unsigned>(ks[i])<256u); }

    // s5: SubmessageHeader_t=id(1)+length(2)+flags(1)=4 octets; BIT(i) for i<=7 and 0 beyond.
    { CHECK(RTPSMESSAGE_SUBMESSAGEHEADER_SIZE==4);
      CHECK(BIT(0)==1);CHECK(BIT(1)==2);CHECK(BIT(2)==4);CHECK(BIT(3)==8);
      CHECK(BIT(7)==128);CHECK(BIT(8)==0); }

    // s6: Data carries E,Q,D,K (4 flags); Heartbeat E,F,L (3); AckNack E,F (2); Gap only E (1).
    { CHECK(SubmsgData_t::kNumFlags==4);CHECK(SubmsgHeartbeat_t::kNumFlags==3);
      CHECK(SubmsgAcknack_t::kNumFlags==2);CHECK(SubmsgGap_t::kNumFlags==1); }

    // ── Sentence 7: CDRMessage_t() sets pos=0, buffer=NULL, max_size=RTPSMESSAGE_MAX_SIZE(2048),
    //   msg_endian=BIGEND; ~CDRMessage_t() frees the buffer only if non-null (dtorFrees).
    //   ctor_pos_null / ctor_max_size / ctor_big_endian / dtor_null_no_free / dtor_frees_once / max_size_fits_u16
    { CDRMessage_t m;
      CHECK(m.w_pos==0);
      CHECK(!m.hasBuffer());
      CHECK(m.max_size==2048);
      CHECK(m.msg_endian==BIGEND);
      CHECK(m.dtorFrees()==0);
      CDRMessageCreator::initCDRMsg(&m, 64);
      CHECK(m.dtorFrees()==1);
      CHECK(RTPSMESSAGE_MAX_SIZE < 65536u); }

    DONE();
}
