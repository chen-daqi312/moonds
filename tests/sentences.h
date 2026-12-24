// One named group per "Source semantics" sentence (unit uc7d1330714). Each
// test registers its groups and runs them all; the run fails when a check
// fails or when the number of groups is not the number of sentences.
#pragma once
#include <cstdio>
#include <functional>
#include <string>
#include <utility>
#include <vector>

namespace sentences {

inline int& failures() { static int n = 0; return n; }
inline int& checks() { static int n = 0; return n; }

inline std::vector<std::pair<std::string, std::function<void()>>>& registry() {
  static std::vector<std::pair<std::string, std::function<void()>>> r;
  return r;
}
struct Register {
  Register(std::string name, std::function<void()> f) { registry().emplace_back(std::move(name), std::move(f)); }
};

inline int run(const char* name, std::size_t expected) {
  for (auto& [group, f] : registry()) {
    int before = failures();
    f();
    std::printf("%s %s\n", failures() == before ? "ok  " : "FAIL", group.c_str());
  }
  if (registry().size() != expected) {
    std::fprintf(stderr, "%s: %zu group(s), expected %zu\n", name, registry().size(), expected);
    return 1;
  }
  if (failures()) {
    std::fprintf(stderr, "%s: %d of %d check(s) failed\n", name, failures(), checks());
    return 1;
  }
  std::printf("%s: %zu group(s), all %d checks passed\n", name, registry().size(), checks());
  return 0;
}

}  // namespace sentences

#define SCHECK(...)                                                                          \
  do {                                                                                       \
    ++::sentences::checks();                                                                 \
    if (!(__VA_ARGS__)) {                                                                    \
      ++::sentences::failures();                                                             \
      std::fprintf(stderr, "%s:%d: CHECK failed: %s\n", __FILE__, __LINE__, #__VA_ARGS__);  \
    }                                                                                        \
  } while (0)
