// moonds top-level entry point. Port of runner.go (reference eee4c74bbef9).
#pragma once

#include <memory>
#include <string>
#include <utility>

#include "moonds/agent/agent.h"
#include "moonds/genai/types.h"

namespace moonds {

// (userID,sessionID) pair; equal keys have equal components (sessionKey_injective).
using SessionKey=std::pair<std::string,std::string>;
inline SessionKey MakeSessionKey(const std::string& u,const std::string& s){return{u,s};}
// type Runner interface: exactly AppName and Run (RunLive is a TODO in the
// reference and is not part of the interface).
class Runner {
 public:
  virtual ~Runner() = default;

  virtual std::string AppName() const = 0;

  // Runs one turn of the conversation addressed by (userID, sessionID).
  // newMessage and runConfig may be null. The result is a push iterator: a
  // consumer sees the pairs in order and stops right after the pair on which
  // its yield returns false.
  virtual agent::EventSeq Run(const std::string& userID, const std::string& sessionID,
                              std::shared_ptr<genai::Content> newMessage,
                              std::shared_ptr<agent::RunConfig> runConfig) = 0;
};

}  // namespace moonds
