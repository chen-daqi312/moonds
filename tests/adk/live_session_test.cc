// Unit uc77548bb9c, module LiveSession (agent/live.go).
#include <string>
#include <vector>
#include "moonds/adk/live_session.h"
#include "check.h"
using namespace moonds::adk;
int main(){
  auto blob=RealtimeInput::Blob({0x01,0x02});
  CHECK(blob.IsBlob()&&!blob.IsActivityStart()&&!blob.IsActivityEnd());
  auto start=RealtimeInput::ActivityStartInput();CHECK(start.IsActivityStart()&&!start.IsBlob());
  auto end=RealtimeInput::ActivityEndInput();CHECK(end.IsActivityEnd()&&start.kind!=end.kind);
  LiveRequest r1;CHECK(!r1.realtimeInput.has_value()&&!r1.content);
  LiveRequest r2;r2.realtimeInput=blob;CHECK(r2.realtimeInput.has_value()&&r2.realtimeInput->IsBlob());
  LiveRequest r3;r3.content=std::make_shared<moonds::genai::Content>(moonds::genai::Content{"user",{"hi"}});
  CHECK(!r3.realtimeInput.has_value()&&r3.content);
  LiveRunConfig cfg;CHECK(cfg.MaxLLMCalls==0&&!cfg.SaveLiveBlob);
  cfg.MaxLLMCalls=10;cfg.SaveLiveBlob=true;CHECK(cfg.MaxLLMCalls>0&&cfg.SaveLiveBlob);
  CHECK(cfg.ResponseModalities.empty());cfg.ResponseModalities={"audio","text"};CHECK(cfg.ResponseModalities.size()==2);
  ClosedLiveSession sess;LiveRequest req;
  auto err=sess.Send(req);CHECK(err&&err->msg=="session is closed");
  CHECK(!sess.Close());
  CHECK_EXIT("adk_live_session_test");
}
