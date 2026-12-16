// moonds top-level entry point. Port of runner.go (reference eee4c74bbef9).
#pragma once

#include <functional>
#include <memory>
#include <string>
#include <type_traits>
#include <utility>

#include "moonds/agent/agent.h"
#include "moonds/genai/types.h"

namespace moonds {

// (userID,sessionID) pair; equal keys have equal components (sessionKey_injective).
using SessionKey=std::pair<std::string,std::string>;
inline SessionKey MakeSessionKey(const std::string& u,const std::string& s){return{u,s};}
// The arguments of Run (context.Context carries no data in the contract).
// newMessage and runConfig may be null.  [RunRequest]
struct RunRequest {
  std::string UserID;
  std::string SessionID;
  std::shared_ptr<genai::Content> NewMessage;
  std::shared_ptr<agent::RunConfig> RunConfig;

  // Equal arguments are equal requests (pointer identity, as Go compares *T).
  bool operator==(const RunRequest& b) const noexcept {
    return UserID == b.UserID && SessionID == b.SessionID && NewMessage == b.NewMessage &&
           RunConfig == b.RunConfig;
  }
  bool operator!=(const RunRequest& b) const noexcept { return !(*this == b); }
};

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

  // The Go call r.Run(ctx, userID, sessionID, newMessage, runConfig) taking
  // its arguments as one request: Call(req) == Run(req's four fields)
  // (call_request); null message and config are accepted (call_nil_args).
  agent::EventSeq Call(const RunRequest& req) {
    return Run(req.UserID, req.SessionID, req.NewMessage, req.RunConfig);
  }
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

// Runner.mk over the request form: any application name together with any
// function of RunRequest is a Runner that exposes exactly them
// (runner_mk_spec). Run builds the RunRequest from its arguments and hands it
// to the function unchanged, so the stream depends only on the arguments
// (call_congr) and two runners with the same name and function behave the
// same (runner_ext).
using RequestFunc = std::function<agent::EventSeq(const RunRequest&)>;

class RequestRunner final : public Runner {
 public:
  RequestRunner(std::string appName, RequestFunc run) : appName_(std::move(appName)), run_(std::move(run)) {}
  std::string AppName() const override { return appName_; }
  const RequestFunc& RunFunction() const noexcept { return run_; }
  agent::EventSeq Run(const std::string& userID, const std::string& sessionID,
                      std::shared_ptr<genai::Content> newMessage,
                      std::shared_ptr<agent::RunConfig> runConfig) override {
    if (!run_) return [](const std::function<bool(const event::Event*, const Error*)>&) {};
    return run_(RunRequest{userID, sessionID, std::move(newMessage), std::move(runConfig)});
  }

 private:
  std::string appName_;
  RequestFunc run_;
};

inline std::unique_ptr<Runner> MakeRunner(std::string appName, RequestFunc run) {
  return std::make_unique<RequestRunner>(std::move(appName), std::move(run));
}

namespace runner_detail {
template <class T, class = void>
struct has_run_live : std::false_type {};
template <class T>
struct has_run_live<T, std::void_t<decltype(&T::RunLive)>> : std::true_type {};
}  // namespace runner_detail

// "TODO(jbd): Add RunLive." — the Runner interface carries no live entry point.
static_assert(!runner_detail::has_run_live<Runner>::value, "Runner must not declare RunLive yet");

}  // namespace moonds
