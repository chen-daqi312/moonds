// moonds top-level entry point. Port of runner.go (reference eee4c74bbef9).
#pragma once

#include <functional>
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

// The signature of Runner::Run as a free function.
using RunFunc = std::function<agent::EventSeq(const std::string& userID, const std::string& sessionID,
                                              std::shared_ptr<genai::Content> newMessage,
                                              std::shared_ptr<agent::RunConfig> runConfig)>;

// Runner.mk: a Runner made of exactly its two methods. AppName() returns the
// name given here (appName_mk); Run forwards its arguments unchanged to run,
// so two runners built from the same name and function behave identically
// (runner_ext) and Run is a function of its arguments whenever run is.
class FuncRunner final : public Runner {
 public:
  FuncRunner(std::string appName, RunFunc run) : appName_(std::move(appName)), run_(std::move(run)) {}
  std::string AppName() const override { return appName_; }
  agent::EventSeq Run(const std::string& userID, const std::string& sessionID,
                      std::shared_ptr<genai::Content> newMessage,
                      std::shared_ptr<agent::RunConfig> runConfig) override {
    if (!run_) return [](const std::function<bool(const event::Event*, const Error*)>&) {};
    return run_(userID, sessionID, std::move(newMessage), std::move(runConfig));
  }

 private:
  std::string appName_;
  RunFunc run_;
};

inline std::unique_ptr<Runner> NewRunner(std::string appName, RunFunc run) {
  return std::make_unique<FuncRunner>(std::move(appName), std::move(run));
}

}  // namespace moonds
