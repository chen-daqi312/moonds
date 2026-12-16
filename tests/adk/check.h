// Minimal check harness: every failed CHECK is counted and reported; the
// process exit code is non-zero if any check failed (CHECK_EXIT()).
#pragma once
#include <cstdio>
static int g_failures = 0;
static int g_checks = 0;
#define CHECK(...)                                                            \
  do {                                                                       \
    ++g_checks;                                                              \
    if (!(__VA_ARGS__)) {                                                           \
      ++g_failures;                                                          \
      std::fprintf(stderr, "%s:%d: CHECK failed: %s\n", __FILE__, __LINE__, #__VA_ARGS__); \
    }                                                                        \
  } while (0)
#define CHECK_PANICS(expr, msg)                                              \
  do {                                                                       \
    bool panicked_ = false;                                                  \
    try { expr; } catch (const ::moonds::adk::Panic& p_) {                   \
      panicked_ = std::string(p_.what()) == (msg);                           \
    }                                                                        \
    CHECK(panicked_ && #expr);                                               \
  } while (0)
#define CHECK_EXIT(name)                                                     \
  do {                                                                       \
    if (g_failures) {                                                        \
      std::fprintf(stderr, "%s: %d of %d check(s) failed\n", name, g_failures, g_checks); \
      return 1;                                                              \
    }                                                                        \
    std::printf("%s: all %d checks passed\n", name, g_checks);              \
    return 0;                                                                \
  } while (0)
