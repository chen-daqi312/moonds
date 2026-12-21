// Port of internal/runner/runner.go.
#pragma once

#include <memory>
#include <string>
#include <utility>

#include "moonds/adk/agent.h"
#include "moonds/adk/session.h"

namespace moonds {
namespace adk {
namespace runner {

// type Runner struct { AppName; Agent; SessionService }.
struct Runner {
  std::string AppName;
  adk::Agent* Agent = nullptr;
  adk::SessionService* SessionService = nullptr;

  // Run runs the agent. As written in the reference it panics
  // ("unimplemened", sic) for every runner and every input, so it never
  // returns a stream or an error to the caller.
  Result<EventStream> Run(Context& ctx, const std::string& userID, const std::string& sessionID,
                          std::shared_ptr<genai::Content> msg, std::shared_ptr<AgentRunConfig> cfg);
};

inline Result<EventStream> Runner::Run(Context& /*ctx*/, const std::string& /*userID*/,
                                       const std::string& /*sessionID*/, std::shared_ptr<genai::Content> /*msg*/,
                                       std::shared_ptr<AgentRunConfig> /*cfg*/) {
  GoPanic("unimplemened");
}

}  // namespace runner
}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {
namespace runner {

// The agent kind the cfg/agent validation needs.
enum class AgentKind { kLlm, kOther };

// "support_cfc requires Agent to be LLMAgent": compatible unless CFC is on
// and the agent is not an LLM agent.
inline bool IsCompatible(const AgentRunConfig& cfg, AgentKind kind) noexcept {
  return !cfg.SupportCFC || kind == AgentKind::kLlm;
}

}  // namespace runner
}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {
namespace runner {

// The commented-out intended flow of Run:
//   session, err := r.SessionService.Create(r.AppName, userID, nil)
//   if err != nil { return nil, err }
//   invocationCtx := r.newInvocationContext(ctx, session, msg, cfg)
// A Create error is returned unchanged; on success the context holds a fresh
// invocation id, the runner's agent and service, the session, msg and cfg.
inline Result<InvocationContext> RunIntended(const Runner& r, Context& ctx, UuidSource& ids,
                                             const std::string& userID, std::shared_ptr<genai::Content> msg,
                                             std::shared_ptr<AgentRunConfig> cfg) {
  if (!r.SessionService) GoPanic("runner: nil SessionService");
  auto created = r.SessionService->Create(ctx, SessionCreateRequest{r.AppName, userID, "", std::nullopt});
  if (!created.ok()) return Result<InvocationContext>::Fail(*created.error());
  InvocationContext ic;
  ic.InvocationID = NewInvocationID(ids);
  ic.Agent = r.Agent;
  ic.SessionService = r.SessionService;
  ic.Session = created.value();
  ic.UserContent = std::move(msg);
  ic.RunConfig = std::move(cfg);
  return Result<InvocationContext>::Ok(std::move(ic));
}

}  // namespace runner
}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {
namespace runner {

// Proposed layering: "runner imports adk, agent. agent imports adk." adk
// imports neither, so there is no cycle.
enum class Pkg { kAdk = 0, kAgent = 1, kRunner = 2 };

constexpr int Rank(Pkg p) noexcept { return static_cast<int>(p); }

// Does p import q directly?
constexpr bool Imports(Pkg p, Pkg q) noexcept {
  return (p == Pkg::kRunner && (q == Pkg::kAdk || q == Pkg::kAgent)) || (p == Pkg::kAgent && q == Pkg::kAdk);
}

// Is q reachable from p through one or more imports?
constexpr bool Reaches(Pkg p, Pkg q) noexcept {
  for (Pkg m : {Pkg::kAdk, Pkg::kAgent, Pkg::kRunner})
    if (Imports(p, m) && (m == q || (Rank(m) < Rank(p) && Reaches(m, q)))) return true;
  return false;
}

constexpr bool LayeringAcyclic() noexcept {
  for (Pkg p : {Pkg::kAdk, Pkg::kAgent, Pkg::kRunner}) {
    for (Pkg q : {Pkg::kAdk, Pkg::kAgent, Pkg::kRunner})
      if (Imports(p, q) && !(Rank(q) < Rank(p))) return false;
    if (Reaches(p, p)) return false;
  }
  return true;
}

static_assert(LayeringAcyclic(), "package layering must be acyclic");
static_assert(!Imports(Pkg::kAdk, Pkg::kRunner) && !Imports(Pkg::kAdk, Pkg::kAgent), "adk imports nothing");

}  // namespace runner
}  // namespace adk
}  // namespace moonds

namespace moonds {
namespace adk {
namespace runner {
// The planned Run flow end to end: create the session under the runner's own
// AppName for userID; a Create error is returned unchanged and the agent never
// runs; otherwise the invocation context (NewInvocationContext, then the
// runner's agent, service, session, msg and cfg) is built and the agent runs
// on the new session.
inline Result<EventStream> RunPlanned(const Runner& r, Context& ctx, UuidSource& ids, const std::string& userID,
                                      std::shared_ptr<genai::Content> msg, std::shared_ptr<AgentRunConfig> cfg,
                                      InvocationContext* built = nullptr) {
  if (!r.SessionService) GoPanic("runner: nil SessionService");
  if (!r.Agent) GoPanic("runner: nil Agent");
  auto created = r.SessionService->Create(ctx, SessionCreateRequest{r.AppName, userID, "", std::nullopt});
  if (!created.ok()) return Result<EventStream>::Fail(*created.error());
  auto [bound, ic] = NewInvocationContext(ctx, r.Agent, ids);
  ic.Agent = r.Agent;
  ic.SessionService = r.SessionService;
  ic.Session = created.value();
  ic.UserContent = std::move(msg);
  ic.RunConfig = std::move(cfg);
  ic.Branch = r.Agent->Name();
  Context runCtx = bound->AsContext();
  auto out = r.Agent->Run(runCtx, &ic);
  if (built) *built = ic;
  return out;
}
}  // namespace runner
}  // namespace adk
}  // namespace moonds
