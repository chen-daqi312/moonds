// moonds agent tree: the registry every ADK agent is a node of.
// Port of the agent-tree contract of agent/agent.go ([§agent_tree] of
// AgentInvocation.lean): agents live in a registry indexed by position, each
// with a name, a description and an optional parent link.
#pragma once

#include <cstddef>
#include <functional>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "moonds/agent/agent.h"

namespace moonds {
namespace agent {

// One registered ADK agent: its name, description and parent link.  [AgentRec]
struct AgentRec {
  std::string Name;
  std::string Description;
  std::optional<std::size_t> Parent;  // nullopt: top-level agent
};

// The set of agents of a process, indexed by position.  [Registry]
using Registry = std::vector<AgentRec>;

// ParentAgent(): nullopt for a top-level agent or an unknown index.  [parentOf]
inline std::optional<std::size_t> ParentOf(const Registry& reg, std::size_t i) {
  if (i >= reg.size()) return std::nullopt;
  return reg[i].Parent;
}

// Agent trees are acyclic: every parent is registered before its children.
// [WellFormed: ∀ i p, parentOf reg i = some p → p < i]
inline bool WellFormed(const Registry& reg) {
  for (std::size_t i = 0; i < reg.size(); ++i) {
    auto p = ParentOf(reg, i);
    if (p && !(*p < i)) return false;
  }
  return true;
}

// Walk parent links with fuel.  [rootAux]
// With fuel > i on a well-formed registry the walk always reaches a
// parentless node, and the result does not depend on how much fuel is given
// (rootAux_fuel, rootAux_parentless). The fuel bound keeps the walk finite
// even on a registry that is not well-formed.
inline std::size_t RootAux(const Registry& reg, std::size_t fuel, std::size_t i) {
  while (fuel > 0) {
    auto p = ParentOf(reg, i);
    if (!p) return i;
    i = *p;
    --fuel;
  }
  return i;
}

// RootAgent(): a parentless agent is its own root, an agent and its parent
// share a root, the root has no parent, and RootOf(RootOf(i)) == RootOf(i).
// [rootOf reg i = rootAux reg (i + 1) i]
inline std::size_t RootOf(const Registry& reg, std::size_t i) { return RootAux(reg, i + 1, i); }

// SubAgents(): every registered agent whose parent is i, in registration
// order — exactly the j < reg.size() with ParentOf(reg, j) == i.  [subAgentsOf]
inline std::vector<std::size_t> SubAgentsOf(const Registry& reg, std::size_t i) {
  std::vector<std::size_t> out;
  for (std::size_t j = 0; j < reg.size(); ++j)
    if (ParentOf(reg, j) == std::optional<std::size_t>(i)) out.push_back(j);
  return out;
}

// Name(): "" for an unknown index.  [nameOf]
inline std::string NameOf(const Registry& reg, std::size_t i) {
  return i < reg.size() ? reg[i].Name : std::string();
}

// Description(): "" for an unknown index.  [descriptionOf]
inline std::string DescriptionOf(const Registry& reg, std::size_t i) {
  return i < reg.size() ? reg[i].Description : std::string();
}

// Run behaviour an implementation supplies for one node.  [implement run runLive]
using RunFn = std::function<EventSeq(InvocationContext* parentCtx)>;
using RunLiveFn = std::function<EventSeq(InvocationContextSeq parentCtxs)>;

class AgentTree;

// An ADK agent implementation: a registry node plus its run behaviour.
// Name, Description, ParentAgent, RootAgent and SubAgents are exactly the
// registry's NameOf, DescriptionOf, ParentOf, RootOf and SubAgentsOf for its
// index; Run and RunLive are the functions it was built with.  [implement_spec]
class TreeAgent final : public Agent {
 public:
  TreeAgent(const AgentTree* tree, std::size_t index, RunFn run, RunLiveFn runLive)
      : tree_(tree), index_(index), run_(std::move(run)), runLive_(std::move(runLive)) {}

  std::size_t Index() const noexcept { return index_; }
  std::string Name() const override;
  std::string Description() const override;
  Agent* ParentAgent() const override;
  Agent* RootAgent() const override;
  std::vector<Agent*> SubAgents() const override;

  // A missing run behaviour is the empty stream.
  EventSeq Run(InvocationContext* parentCtx) override {
    if (!run_) return [](const std::function<bool(const event::Event*, const Error*)>&) {};
    return run_(parentCtx);
  }
  EventSeq RunLive(InvocationContextSeq parentCtxs) override {
    if (!runLive_) return [](const std::function<bool(const event::Event*, const Error*)>&) {};
    return runLive_(std::move(parentCtxs));
  }

 private:
  const AgentTree* tree_;
  std::size_t index_;
  RunFn run_;
  RunLiveFn runLive_;
};

// Owns a well-formed registry and the TreeAgent of every node. Add only
// accepts a parent that is already registered, so the registry stays
// WellFormed by construction (a parent's index is always below its child's).
class AgentTree {
 public:
  AgentTree() = default;
  AgentTree(const AgentTree&) = delete;
  AgentTree& operator=(const AgentTree&) = delete;

  TreeAgent* Add(std::string name, std::string description, std::optional<std::size_t> parent,
                 RunFn run = nullptr, RunLiveFn runLive = nullptr) {
    const std::size_t i = reg_.size();
    if (parent && !(*parent < i))
      throw std::invalid_argument("AgentTree::Add: parent must already be registered");
    reg_.push_back(AgentRec{std::move(name), std::move(description), parent});
    agents_.push_back(std::make_unique<TreeAgent>(this, i, std::move(run), std::move(runLive)));
    return agents_.back().get();
  }

  const Registry& registry() const noexcept { return reg_; }
  std::size_t size() const noexcept { return agents_.size(); }
  TreeAgent* At(std::size_t i) const { return i < agents_.size() ? agents_[i].get() : nullptr; }

 private:
  Registry reg_;
  std::vector<std::unique_ptr<TreeAgent>> agents_;
};

inline std::string TreeAgent::Name() const { return NameOf(tree_->registry(), index_); }
inline std::string TreeAgent::Description() const { return DescriptionOf(tree_->registry(), index_); }
inline Agent* TreeAgent::ParentAgent() const {
  auto p = ParentOf(tree_->registry(), index_);
  return p ? tree_->At(*p) : nullptr;
}
inline Agent* TreeAgent::RootAgent() const { return tree_->At(RootOf(tree_->registry(), index_)); }
inline std::vector<Agent*> TreeAgent::SubAgents() const {
  std::vector<Agent*> out;
  for (std::size_t j : SubAgentsOf(tree_->registry(), index_)) out.push_back(tree_->At(j));
  return out;
}

}  // namespace agent
}  // namespace moonds

