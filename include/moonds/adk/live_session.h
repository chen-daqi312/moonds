// Port of agent/live.go: LiveSession interface, LiveRequest, LiveRunConfig.
#pragma once
#include <memory>
#include <optional>
#include <string>
#include <vector>
#include "moonds/adk/base.h"
#include "moonds/genai/types.h"
namespace moonds { namespace adk {
enum class RealtimeInputKind{kBlob,kActivityStart,kActivityEnd};
struct RealtimeInput{
  RealtimeInputKind kind=RealtimeInputKind::kBlob;
  std::vector<uint8_t> blob_data;
  static RealtimeInput Blob(std::vector<uint8_t> d){RealtimeInput r;r.kind=RealtimeInputKind::kBlob;r.blob_data=std::move(d);return r;}
  static RealtimeInput ActivityStartInput(){RealtimeInput r;r.kind=RealtimeInputKind::kActivityStart;return r;}
  static RealtimeInput ActivityEndInput(){RealtimeInput r;r.kind=RealtimeInputKind::kActivityEnd;return r;}
  bool IsBlob()const noexcept{return kind==RealtimeInputKind::kBlob;}
  bool IsActivityStart()const noexcept{return kind==RealtimeInputKind::kActivityStart;}
  bool IsActivityEnd()const noexcept{return kind==RealtimeInputKind::kActivityEnd;}
};
struct LiveRequest{std::optional<RealtimeInput>realtimeInput;std::shared_ptr<genai::Content>content;};
struct LiveRunConfig{std::vector<std::string>ResponseModalities;bool SpeechConfig=false;bool InputAudioTranscription=false;bool OutputAudioTranscription=false;bool RealtimeInputConfig=false;bool EnableAffectiveDialog=false;bool Proactivity=false;bool SessionResumption=false;bool SaveLiveBlob=false;int MaxLLMCalls=0;};
class LiveSession{public:virtual~LiveSession()=default;virtual Err Send(const LiveRequest&req)=0;virtual Err Close()=0;};
class ClosedLiveSession:public LiveSession{public:Err Send(const LiveRequest&)override{return GoError{"session is closed"};}Err Close()override{return std::nullopt;}};
}}
