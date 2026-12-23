// Unit uc77548bb9c, module LiveSession (agent/live.go): a session that works.
#include <cstdint>
#include <memory>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/adk/live_session_impl.h"

using namespace moonds;
using namespace moonds::adk;

int main() {
  LiveRunConfig cfg;
  cfg.ResponseModalities = {"AUDIO"};
  cfg.SaveLiveBlob = true;
  StreamLiveSession s(cfg);
  LiveSession& ls = s;  // used through the interface

  LiveRequest blob;
  blob.realtimeInput = RealtimeInput::Blob({1, 2, 3});
  LiveRequest start, end;
  start.realtimeInput = RealtimeInput::ActivityStartInput();
  end.realtimeInput = RealtimeInput::ActivityEndInput();
  LiveRequest text, reply;
  text.content = std::make_shared<genai::Content>(genai::Content{"user", {"hello"}});
  reply.content = std::make_shared<genai::Content>(genai::Content{"user", {FunctionResponsePart("call-7", "{\"ok\":true}")}});

  CHECK(!ls.Send(start) && !ls.Send(blob) && !ls.Send(end) && !ls.Send(text) && !ls.Send(reply));
  CHECK(ls.Send(LiveRequest{})->msg == "live request is empty");
  auto log = s.Log();
  CHECK(log.Requests.size() == 5 && log.ActivityStarts == 1 && log.ActivityEnds == 1);
  CHECK(log.SavedBlobs.size() == 1 && log.SavedBlobs[0] == std::vector<uint8_t>({1, 2, 3}));
  CHECK(log.FunctionResponses == std::vector<std::string>{"call-7"});
  CHECK(log.Requests[3].content->parts[0] == "hello");

  // Close terminates the stream.
  CHECK(!ls.Close() && s.Log().Closed);
  CHECK(ls.Send(text)->msg == "session is closed" && ls.Close()->msg == "session already closed");
  CHECK(s.Log().Requests.size() == 5);

  // SaveLiveBlob off: blobs are not stored.
  StreamLiveSession nosave{LiveRunConfig{}};
  CHECK(!nosave.Send(blob) && nosave.Log().SavedBlobs.empty() && nosave.Log().Requests.size() == 1);

  // ResponseModalities and MaxLLMCalls (0 = unlimited).
  CHECK(WantsModality(cfg, "AUDIO") && !WantsModality(cfg, "TEXT"));
  LiveRunConfig unlimited, two;
  two.MaxLLMCalls = 2;
  CHECK(AllowsLLMCall(unlimited, 0) && AllowsLLMCall(unlimited, 1000000));
  CHECK(AllowsLLMCall(two, 0) && AllowsLLMCall(two, 1) && !AllowsLLMCall(two, 2));
  CHECK_EXIT("adk_live_session_stream_test");
}
