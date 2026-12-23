// Unit uc77548bb9c, module RunConfig (agent/run_config.go).
#include <string>
#include "moonds/adk/agent.h"
#include "check.h"
using namespace moonds::adk;
int main(){
  CHECK(StreamingModeNone==StreamingMode("none"));
  CHECK(StreamingModeSSE==StreamingMode("sse"));
  CHECK(StreamingModeNone!=StreamingModeSSE);
  CHECK(ParseStreamingMode(StreamingModeNone)==StreamingModeKind::kNone);
  CHECK(ParseStreamingMode(StreamingModeSSE)==StreamingModeKind::kSse);
  CHECK(!ParseStreamingMode(StreamingMode("other")).has_value());
  AgentRunConfig def;CHECK(!def.SaveInputBlobsAsArtifacts&&!def.SupportCFC&&def.MaxLLMCalls==0);
  AgentRunConfig sse;sse.StreamingMode=StreamingModeSSE;sse.SaveInputBlobsAsArtifacts=true;
  CHECK(sse.StreamingMode==StreamingModeSSE&&sse.SaveInputBlobsAsArtifacts);
  AgentRunConfig lim;lim.MaxLLMCalls=5;CHECK(lim.MaxLLMCalls==5);
  CHECK_EXIT("adk_run_config_test");
}
