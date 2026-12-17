// Minimal CHECK harness shared by the unit u43009f0cab tests.
#pragma once
#include <cstdio>

static int g_failures = 0;
static int g_checks = 0;
#define CHECK(...)                                                                         \
  do {                                                                                     \
    ++g_checks;                                                                            \
    if (!(__VA_ARGS__)) {                                                                  \
      ++g_failures;                                                                        \
      std::fprintf(stderr, "%s:%d: CHECK failed: %s\n", __FILE__, __LINE__, #__VA_ARGS__); \
    }                                                                                      \
  } while (0)

static int finish(const char* name) {
  if (g_failures) {
    std::fprintf(stderr, "%s: %d of %d check(s) failed\n", name, g_failures, g_checks);
    return 1;
  }
  std::printf("%s: all %d checks passed\n", name, g_checks);
  return 0;
}
