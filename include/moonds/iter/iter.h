// Push iterators, the C++ counterpart of Go's iter.Seq / iter.Seq2.
// A Seq calls yield for each element in order and stops as soon as yield
// returns false: the element on which it returned false is still delivered,
// nothing after it is.
#pragma once

#include <functional>
#include <utility>
#include <vector>

namespace moonds {
namespace iter {

template <class V>
using Seq = std::function<void(const std::function<bool(V)>& yield)>;

template <class K, class V>
using Seq2 = std::function<void(const std::function<bool(K, V)>& yield)>;

// A Seq over a fixed list of elements, honouring early stop.
template <class V>
Seq<V> FromList(std::vector<V> items) {
  return [items = std::move(items)](const std::function<bool(V)>& yield) {
    for (const auto& v : items)
      if (!yield(v)) return;
  };
}

// A Seq2 over a fixed list of pairs, honouring early stop.
template <class K, class V>
Seq2<K, V> FromPairs(std::vector<std::pair<K, V>> items) {
  return [items = std::move(items)](const std::function<bool(K, V)>& yield) {
    for (const auto& kv : items)
      if (!yield(kv.first, kv.second)) return;
  };
}

}  // namespace iter
}  // namespace moonds
