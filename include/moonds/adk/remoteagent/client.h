// Port of agent/remoteagent/v2/client.go: A2AClient, A2AClientProvider and
// NewA2AClientProvider.
#pragma once

#include <functional>
#include <map>
#include <memory>
#include <mutex>
#include <string>
#include <type_traits>
#include <utility>

#include "moonds/a2a/a2a.h"

namespace moonds {
namespace adk {
namespace remoteagent {

// type A2AClient = iremoteagent.A2AClient: an alias, the same type.
using A2AClient = a2a::Client;
using A2AClientResult = Result<std::shared_ptr<A2AClient>>;

// iremoteagent.A2AClientProvider: the interface the remote agent consumes.
class IA2AClientProvider {
 public:
  virtual ~IA2AClientProvider() = default;
  virtual A2AClientResult CreateClient(Context& ctx, const a2a::AgentCard& card) const = 0;
};

// type A2AClientProvider func(ctx, *a2a.AgentCard) (A2AClient, error): a
// first-class function; CreateClient calls it, so it satisfies the interface.
class A2AClientProvider : public IA2AClientProvider {
 public:
  using Fn = std::function<A2AClientResult(Context&, const a2a::AgentCard&)>;
  A2AClientProvider() = default;
  template <class F, class = std::enable_if_t<!std::is_same<std::decay_t<F>, A2AClientProvider>::value>>
  A2AClientProvider(F&& fn) : fn_(std::forward<F>(fn)) {}  // NOLINT: a Go func value converts
  A2AClientResult operator()(Context& ctx, const a2a::AgentCard& card) const { return CreateClient(ctx, card); }
  A2AClientResult CreateClient(Context& ctx, const a2a::AgentCard& card) const override {
    if (!fn_) return A2AClientResult::Fail(GoError{"nil A2AClientProvider"});
    return fn_(ctx, card);
  }
  explicit operator bool() const noexcept { return static_cast<bool>(fn_); }

 private:
  Fn fn_;
};

// a2aclient.Factory: creates clients for the transports it knows.
class ClientFactory {
 public:
  virtual ~ClientFactory() = default;
  virtual A2AClientResult CreateFromCard(Context& ctx, const a2a::AgentCard& card) = 0;
};

// The transports a2aclient.NewFromCard can use, keyed by protocol name.
class TransportRegistry {
 public:
  using Maker = std::function<A2AClientResult(Context&, const std::string& url)>;
  static TransportRegistry& Default() {
    static TransportRegistry r;
    return r;
  }
  void Register(const std::string& transport, Maker m) {
    std::lock_guard<std::mutex> lk(mu_);
    makers_[transport] = std::move(m);
  }
  // NewFromCard: the preferred transport at the card's URL first, then each
  // additional interface in order; fails when no transport is registered.
  A2AClientResult NewFromCard(Context& ctx, const a2a::AgentCard& card) const {
    std::lock_guard<std::mutex> lk(mu_);
    auto try_one = [&](const std::string& t, const std::string& url) -> const Maker* {
      auto it = makers_.find(t);
      return (it != makers_.end() && !url.empty()) ? &it->second : nullptr;
    };
    if (auto* m = try_one(card.PreferredTransport, card.URL)) return (*m)(ctx, card.URL);
    for (const auto& i : card.AdditionalInterfaces)
      if (auto* m = try_one(i.Transport, i.URL)) return (*m)(ctx, i.URL);
    return A2AClientResult::Fail(GoError{"no compatible transports found"});
  }

 private:
  mutable std::mutex mu_;
  std::map<std::string, Maker> makers_;
};

// NewA2AClientProvider(factory): with a factory, each call creates a client
// with factory.CreateFromCard; without one, with a2aclient.NewFromCard.
// Creation is lazy (per call) and a failure is returned as (nil, err).
inline A2AClientProvider NewA2AClientProvider(std::shared_ptr<ClientFactory> factory,
                                              const TransportRegistry* transports = &TransportRegistry::Default()) {
  return A2AClientProvider([factory, transports](Context& ctx, const a2a::AgentCard& card) -> A2AClientResult {
    A2AClientResult r = factory ? factory->CreateFromCard(ctx, card) : transports->NewFromCard(ctx, card);
    if (!r.ok()) return r;
    if (!r.value()) return A2AClientResult::Fail(GoError{"a2a client factory returned a nil client"});
    return r;
  });
}

}  // namespace remoteagent
}  // namespace adk
}  // namespace moonds
