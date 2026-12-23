// Port of runner/runner.go: Config, New, NewInMemory, resolveCompactionConfig.
#pragma once
#include <chrono>
#include <cstddef>
#include <functional>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "moonds/adk/agent.h"
#include "moonds/adk/event.h"
#include "moonds/adk/inmemory_session.h"
#include "moonds/adk/llm.h"
#include "moonds/adk/llm_agent.h"
#include "moonds/adk/session.h"
#include "moonds/genai/types.h"

namespace moonds {
namespace adk {
namespace runner {

// artifact.Service: versioned blobs per (app, user, session, file name).
class ArtifactService {
 public:
  virtual ~ArtifactService() = default;
  // Stores a new version and returns its number (0, 1, 2, ...).
  virtual Result<int> Save(const std::string& app, const std::string& user, const std::string& session,
                           const std::string& name, std::string data) = 0;
  // Loads the latest version.
  virtual Result<std::string> Load(const std::string& app, const std::string& user, const std::string& session,
                                   const std::string& name) = 0;
};

class InMemoryArtifactService final : public ArtifactService {
 public:
  Result<int> Save(const std::string& app, const std::string& user, const std::string& session,
                   const std::string& name, std::string data) override {
    std::lock_guard<std::mutex> l(mu_);
    auto& versions = blobs_[Key{app, user, session, name}];
    versions.push_back(std::move(data));
    return Result<int>::Ok(static_cast<int>(versions.size()) - 1);
  }
  Result<std::string> Load(const std::string& app, const std::string& user, const std::string& session,
                           const std::string& name) override {
    std::lock_guard<std::mutex> l(mu_);
    auto it = blobs_.find(Key{app, user, session, name});
    if (it == blobs_.end() || it->second.empty()) return Result<std::string>::Fail(GoError{"artifact not found"});
    return Result<std::string>::Ok(it->second.back());
  }

 private:
  using Key = std::tuple<std::string, std::string, std::string, std::string>;
  std::mutex mu_;
  std::map<Key, std::vector<std::string>> blobs_;
};

// memory.Service: remembers the events of finished sessions per user.
class MemoryService {
 public:
  virtual ~MemoryService() = default;
  virtual Err AddSession(const Session& s, const std::vector<std::shared_ptr<Event>>& events) = 0;
  // Ids of remembered events whose author equals query, for that user.
  virtual Result<std::vector<std::string>> Search(const std::string& app, const std::string& user,
                                                  const std::string& query) = 0;
};

class InMemoryMemoryService final : public MemoryService {
 public:
  Err AddSession(const Session& s, const std::vector<std::shared_ptr<Event>>& events) override {
    std::lock_guard<std::mutex> l(mu_);
    auto& bucket = mem_[{s.AppName, s.UserID}];
    for (const auto& e : events)
      if (e) bucket.push_back(*e);
    return std::nullopt;
  }
  Result<std::vector<std::string>> Search(const std::string& app, const std::string& user,
                                          const std::string& query) override {
    std::lock_guard<std::mutex> l(mu_);
    std::vector<std::string> out;
    auto it = mem_.find({app, user});
    if (it != mem_.end())
      for (const auto& e : it->second)
        if (e.Author == query) out.push_back(e.ID);
    return Result<std::vector<std::string>>::Ok(std::move(out));
  }

 private:
  std::mutex mu_;
  std::map<std::pair<std::string, std::string>, std::vector<Event>> mem_;
};

// A plugin: a named set of lifecycle callbacks.
struct Plugin {
  std::string Name;
  // on_user_message: may replace the incoming user message.
  std::function<std::shared_ptr<genai::Content>(const genai::Content&)> OnUserMessage;
  // before_run: returning content ends the invocation early with it.
  std::function<std::shared_ptr<genai::Content>()> BeforeRun;
  // Told when the invocation ended early (after a before_run exit).
  std::function<void()> OnEarlyExit;
};

struct PluginConfig {
  std::vector<std::shared_ptr<Plugin>> Plugins;
};

// plugininternal.PluginManager.
class PluginManager {
 public:
  static Result<std::shared_ptr<PluginManager>> New(const PluginConfig& cfg) {
    using R = Result<std::shared_ptr<PluginManager>>;
    std::set<std::string> seen;
    for (std::size_t i = 0; i < cfg.Plugins.size(); ++i) {
      const auto& p = cfg.Plugins[i];
      if (!p) return R::Fail(GoError{"plugin at index " + std::to_string(i) + " is nil"});
      if (p->Name.empty()) return R::Fail(GoError{"plugin at index " + std::to_string(i) + " has no name"});
      if (!seen.insert(p->Name).second) return R::Fail(GoError{"duplicate plugin name: \"" + p->Name + "\""});
    }
    auto pm = std::make_shared<PluginManager>();
    pm->plugins_ = cfg.Plugins;
    return R::Ok(std::move(pm));
  }
  std::size_t Size() const noexcept { return plugins_.size(); }

  // Runs every on_user_message in order; each sees the previous one's result.
  genai::Content RunOnUserMessage(genai::Content msg) const {
    for (const auto& p : plugins_)
      if (p->OnUserMessage)
        if (auto r = p->OnUserMessage(msg)) msg = *r;
    return msg;
  }
  // Runs before_run in order; the first content returned is the early exit.
  std::shared_ptr<genai::Content> RunBeforeRun() const {
    for (const auto& p : plugins_)
      if (p->BeforeRun)
        if (auto r = p->BeforeRun()) return r;
    return nullptr;
  }
  // Informs every plugin that the invocation ended early.
  void NotifyEarlyExit() {
    ++earlyExits_;
    for (const auto& p : plugins_)
      if (p->OnEarlyExit) p->OnEarlyExit();
  }
  int EarlyExits() const noexcept { return earlyExits_; }

 private:
  std::vector<std::shared_ptr<Plugin>> plugins_;
  int earlyExits_ = 0;
};

// parentmap.New: agent name -> parent agent for the tree under root. Names
// must be unique and every agent may have only one parent.
class ParentMap {
 public:
  static Result<ParentMap> New(const Agent* root) {
    ParentMap m;
    std::map<std::string, const Agent*> byName;
    if (Err e = m.Walk(root, nullptr, byName)) return Result<ParentMap>::Fail(*e);
    return Result<ParentMap>::Ok(std::move(m));
  }
  const Agent* ParentOf(const std::string& name) const {
    auto it = parents_.find(name);
    return it == parents_.end() ? nullptr : it->second;
  }
  std::size_t Size() const noexcept { return parents_.size(); }

 private:
  Err Walk(const Agent* a, const Agent* parent, std::map<std::string, const Agent*>& byName) {
    if (!a) return std::nullopt;
    auto it = byName.find(a->Name());
    if (it != byName.end()) {
      if (it->second == a) return MakeErr("agent \"" + a->Name() + "\" has more than one parent");
      return MakeErr("duplicate agent name: \"" + a->Name() + "\"");
    }
    byName[a->Name()] = a;
    parents_[a->Name()] = parent;
    for (const auto& sub : SubAgentsOf(a))
      if (Err e = Walk(sub.get(), a, byName)) return e;
    return std::nullopt;
  }
  std::map<std::string, const Agent*> parents_;
};

// compaction.Summarizer: turns a window of events into a summary text.
class Summarizer {
 public:
  virtual ~Summarizer() = default;
  virtual Result<std::string> Summarize(Context& ctx, const std::vector<std::shared_ptr<Event>>& events) = 0;
};

// The default summarizer timeout.
constexpr std::chrono::seconds kDefaultSummarizerTimeout{60};

struct LLMSummarizerConfig {
  adk::Model* Model = nullptr;
  genai::GenerateContentConfig GenerateContentConfig;
  std::chrono::seconds Timeout = kDefaultSummarizerTimeout;
};

// compaction.LLMSummarizer: asks the model for a summary of the events' texts.
class LLMSummarizer final : public Summarizer {
 public:
  explicit LLMSummarizer(LLMSummarizerConfig cfg) : cfg_(std::move(cfg)) {}
  const LLMSummarizerConfig& Config() const noexcept { return cfg_; }

  Result<std::string> Summarize(Context& ctx, const std::vector<std::shared_ptr<Event>>& events) override {
    LLMRequest req;
    req.Model = cfg_.Model;
    req.GenerateConfig = std::make_shared<genai::GenerateContentConfig>(cfg_.GenerateContentConfig);
    genai::Content history{"user", {"Summarize the following conversation."}};
    for (const auto& e : events)
      if (e && e->LLMResponse && e->LLMResponse->Content)
        for (const auto& t : e->LLMResponse->Content->parts) history.parts.push_back(e->Author + ": " + t);
    req.Contents.push_back(std::move(history));
    auto stream = cfg_.Model->GenerateContent(ctx, &req, false);
    if (!stream.ok()) return Result<std::string>::Fail(*stream.error());
    std::string out;
    Err failed;
    stream.value()([&](LLMResponseStream::Elem r, Err e) {
      if (e) {
        failed = e;
        return false;
      }
      if (r && r->Content)
        for (const auto& t : r->Content->parts) out += t;
      return true;
    });
    if (failed) return Result<std::string>::Fail(*failed);
    return Result<std::string>::Ok(std::move(out));
  }

 private:
  LLMSummarizerConfig cfg_;
};

inline Result<std::shared_ptr<Summarizer>> NewLLMSummarizer(LLMSummarizerConfig cfg) {
  using R = Result<std::shared_ptr<Summarizer>>;
  if (!cfg.Model) return R::Fail(GoError{"model is required"});
  if (cfg.Timeout <= std::chrono::seconds::zero()) return R::Fail(GoError{"timeout must be positive"});
  return R::Ok(std::make_shared<LLMSummarizer>(std::move(cfg)));
}

// compaction.Config: compact every CompactionInterval invocations, keeping
// OverlapSize invocations of the previous window in the next summary.
struct CompactionConfig {
  std::shared_ptr<runner::Summarizer> Summarizer;
  int CompactionInterval = 0;
  int OverlapSize = 0;

  Err Validate() const {
    if (CompactionInterval <= 0) return MakeErr("CompactionInterval must be positive");
    if (OverlapSize < 0) return MakeErr("OverlapSize must not be negative");
    if (OverlapSize >= CompactionInterval) return MakeErr("OverlapSize must be smaller than CompactionInterval");
    return std::nullopt;
  }
};

// resolveCompactionConfig: validates cfg and fills in the default summarizer
// built from the root agent's model. The result is a copy; cfg is untouched.
inline Result<std::shared_ptr<CompactionConfig>> ResolveCompactionConfig(const CompactionConfig* cfg,
                                                                         const Agent* root) {
  using R = Result<std::shared_ptr<CompactionConfig>>;
  if (!cfg) return R::Ok(nullptr);
  if (Err e = cfg->Validate()) return R::Fail(GoError{"invalid Compaction: " + e->msg});
  auto copy = std::make_shared<CompactionConfig>(*cfg);
  if (copy->Summarizer) return R::Ok(std::move(copy));
  const std::string name = root ? root->Name() : "";
  const auto* llm = dynamic_cast<const LLMAgent*>(root);
  if (!llm)
    return R::Fail(GoError{"the Compaction config needs a Summarizer: root agent \"" + name +
                           "\" is not an LLM agent, so no default model is available"});
  if (!llm->Model())
    return R::Fail(GoError{"the Compaction config needs a Summarizer: root agent \"" + name + "\" has no model"});
  auto s = NewLLMSummarizer(LLMSummarizerConfig{llm->Model(), llm->GenerateContentConfig(), kDefaultSummarizerTimeout});
  if (!s.ok()) return R::Fail(GoError{"failed to create the default compaction summarizer: " + s.error()->msg});
  copy->Summarizer = s.value();
  return R::Ok(std::move(copy));
}

// runner.Config. Agent and SessionService are required.
struct Config {
  std::string AppName;
  adk::Agent* Agent = nullptr;
  adk::SessionService* SessionService = nullptr;
  std::shared_ptr<runner::ArtifactService> ArtifactService;
  std::shared_ptr<runner::MemoryService> MemoryService;
  runner::PluginConfig PluginConfig;
  bool AutoCreateSession = false;
  const CompactionConfig* Compaction = nullptr;
};

class AppRunner;
Result<std::shared_ptr<AppRunner>> New(Config cfg);
Result<std::shared_ptr<AppRunner>> NewInMemory(std::string appName, std::shared_ptr<adk::Agent> agent);

// runner.Runner (the public one built by New).
class AppRunner {
 public:
  const std::string& AppName() const noexcept { return appName_; }
  adk::Agent* RootAgent() const noexcept { return agent_; }
  adk::SessionService* SessionService() const noexcept { return sessions_; }
  const std::shared_ptr<runner::ArtifactService>& ArtifactService() const noexcept { return artifacts_; }
  const std::shared_ptr<runner::MemoryService>& MemoryService() const noexcept { return memory_; }
  const std::shared_ptr<runner::PluginManager>& Plugins() const noexcept { return plugins_; }
  const ParentMap& Parents() const noexcept { return parents_; }
  bool AutoCreateSession() const noexcept { return autoCreate_; }
  const std::shared_ptr<CompactionConfig>& Compaction() const noexcept { return compaction_; }

 private:
  friend Result<std::shared_ptr<AppRunner>> New(Config cfg);
  friend Result<std::shared_ptr<AppRunner>> NewInMemory(std::string appName, std::shared_ptr<adk::Agent> agent);
  std::string appName_;
  adk::Agent* agent_ = nullptr;
  adk::SessionService* sessions_ = nullptr;
  std::shared_ptr<runner::ArtifactService> artifacts_;
  std::shared_ptr<runner::MemoryService> memory_;
  std::shared_ptr<runner::PluginManager> plugins_;
  ParentMap parents_;
  bool autoCreate_ = false;
  std::shared_ptr<CompactionConfig> compaction_;
  // Owned only by NewInMemory.
  std::shared_ptr<adk::Agent> ownedAgent_;
  std::shared_ptr<adk::SessionService> ownedSessions_;
};

// New validates the config and builds the runner. Compaction is resolved here
// so a misconfigured runner fails at construction, not mid-conversation.
inline Result<std::shared_ptr<AppRunner>> New(Config cfg) {
  using R = Result<std::shared_ptr<AppRunner>>;
  if (!cfg.Agent) return R::Fail(GoError{"root agent is required"});
  if (!cfg.SessionService) return R::Fail(GoError{"session service is required"});
  auto parents = ParentMap::New(cfg.Agent);
  if (!parents.ok()) return R::Fail(GoError{"failed to create agent tree: " + parents.error()->msg});
  auto pm = PluginManager::New(cfg.PluginConfig);
  if (!pm.ok()) return R::Fail(GoError{"failed to create plugin manager: " + pm.error()->msg});
  auto comp = ResolveCompactionConfig(cfg.Compaction, cfg.Agent);
  if (!comp.ok()) return R::Fail(*comp.error());
  auto r = std::shared_ptr<AppRunner>(new AppRunner());
  r->appName_ = std::move(cfg.AppName);
  r->agent_ = cfg.Agent;
  r->sessions_ = cfg.SessionService;
  r->artifacts_ = std::move(cfg.ArtifactService);
  r->memory_ = std::move(cfg.MemoryService);
  r->plugins_ = pm.value();
  r->parents_ = parents.value();
  r->autoCreate_ = cfg.AutoCreateSession;
  r->compaction_ = comp.value();
  return R::Ok(std::move(r));
}

// NewInMemory: in-memory session, artifact and memory services,
// AutoCreateSession on, no plugins, no compaction. For local development and
// tests, not production.
inline Result<std::shared_ptr<AppRunner>> NewInMemory(std::string appName, std::shared_ptr<adk::Agent> agent) {
  auto sessions = std::make_shared<InMemorySessionService>();
  Config cfg;
  cfg.AppName = std::move(appName);
  cfg.Agent = agent.get();
  cfg.SessionService = sessions.get();
  cfg.ArtifactService = std::make_shared<InMemoryArtifactService>();
  cfg.MemoryService = std::make_shared<InMemoryMemoryService>();
  cfg.AutoCreateSession = true;
  auto r = New(std::move(cfg));
  if (r.ok()) {
    r.value()->ownedAgent_ = std::move(agent);
    r.value()->ownedSessions_ = std::move(sessions);
  }
  return r;
}

}  // namespace runner
}  // namespace adk
}  // namespace moonds
