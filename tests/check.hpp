#pragma once
#include <cstdio>
#include <cstdlib>
static int g_fail = 0;
#define CHECK(c) do { if (!(c)) { std::printf("FAIL %s:%d: %s\n", __FILE__, __LINE__, #c); ++g_fail; } } while (0)
#define DONE() do { std::printf(g_fail ? "%d failure(s)\n" : "all passed\n", g_fail); return g_fail ? 1 : 0; } while (0)
