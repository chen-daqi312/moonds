// Port of agent/loader.go: Loader, singleLoader and multiLoader.
#pragma once

#include <map>
#include <memory>
#include <string>
#include <vector>

#include "moonds/adk/agent.h"

namespace moonds {
namespace adk {

// type Loader interface
class Loader {
 public:
  virtual ~Loader() = default;
  virtual std::vector<std::string> ListAgents() const = 0;
  virtual Result<std::shared_ptr<Agent>> LoadAgent(const std::string& name) const = 0;
  virtual std::shared_ptr<Agent> RootAgent() const = 0;
};

// singleLoader: one agent, which is the root.
class singleLoader final : public Loader {
 public:
  explicit singleLoader(std::shared_ptr<Agent> root) : root_(std::move(root)) {}
  std::vector<std::string> ListAgents() const override { return {root_->Name()}; }
  // "" or the root's name -> root; anything else is an error.
  Result<std::shared_ptr<Agent>> LoadAgent(const std::string& name) const override {
    if (name.empty() || name == root_->Name()) return Result<std::shared_ptr<Agent>>::Ok(root_);
    return Result<std::shared_ptr<Agent>>::Fail(GoError{"cannot load agent '" + name +
                                                        "' - provide an empty string or use '" + root_->Name() + "'"});
  }
  std::shared_ptr<Agent> RootAgent() const override { return root_; }

 private:
  std::shared_ptr<Agent> root_;
};

inline std::shared_ptr<Loader> NewSingleLoader(std::shared_ptr<Agent> root) {
  return std::make_shared<singleLoader>(std::move(root));
}

// multiLoader: many agents by unique name, one of them the root.
class multiLoader final : public Loader {
 public:
  std::vector<std::string> ListAgents() const override {
    std::vector<std::string> out;
    out.reserve(agents_.size());
    for (const auto& kv : agents_) out.push_back(kv.first);
    return out;
  }
  Result<std::shared_ptr<Agent>> LoadAgent(const std::string& name) const override {
    auto it = agents_.find(name);
    if (it == agents_.end()) return Result<std::shared_ptr<Agent>>::Fail(GoError{"agent " + name + " not found."});
    return Result<std::shared_ptr<Agent>>::Ok(it->second);
  }
  std::shared_ptr<Agent> RootAgent() const override { return root_; }

 private:
  friend Result<std::shared_ptr<Loader>> NewMultiLoader(std::shared_ptr<Agent>, std::vector<std::shared_ptr<Agent>>);
  std::map<std::string, std::shared_ptr<Agent>> agents_;
  std::shared_ptr<Agent> root_;
};

// NewMultiLoader registers root and agents by name; any name seen twice
// (including the root's) is an error, so each name maps to exactly one agent.
inline Result<std::shared_ptr<Loader>> NewMultiLoader(std::shared_ptr<Agent> root,
                                                      std::vector<std::shared_ptr<Agent>> agents) {
  auto m = std::make_shared<multiLoader>();
  m->root_ = root;
  m->agents_[root->Name()] = root;
  for (auto& a : agents) {
    if (m->agents_.count(a->Name()))
      return Result<std::shared_ptr<Loader>>::Fail(GoError{"duplicate agent name: " + a->Name()});
    m->agents_[a->Name()] = a;
  }
  return Result<std::shared_ptr<Loader>>::Ok(m);
}

}  // namespace adk
}  // namespace moonds
