// Unit u2689cc8e8f — CdrMessageCreatorImpl.lean § trailing includes: four submessage implementations
// follow the creator, Data first, Gap last, and the library is built in that order.
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>

#include "moonds/rtps/CDRMessageCreator.hpp"

#ifndef MOONDS_SOURCE_DIR
#define MOONDS_SOURCE_DIR "."
#endif

using moonds::rtps::CDRMessageCreator;

static int failures = 0;
#define CHECK(c) do { if (!(c)) { std::printf("FAIL %s:%d %s\n", __FILE__, __LINE__, #c); ++failures; } } while (0)

int main() {
    const auto impls = CDRMessageCreator::submessageImplementations();
    CHECK(impls.size() == 4);                                              // trailing_includes_four
    CHECK(std::string(impls.front()) == "DataMsg");                        // Data first
    CHECK(std::string(impls.back()) == "GapMsg");                          // Gap last
    CHECK(std::string(impls[1]) == "HeartbeatMsg" && std::string(impls[2]) == "AckNackMsg");

    const std::string root = MOONDS_SOURCE_DIR;
    std::ifstream cm(root + "/CMakeLists.txt");
    std::stringstream ss; ss << cm.rdbuf();
    const std::string cmake = ss.str();
    size_t at = cmake.find("src/rtps/CDRMessageCreator.cpp");
    CHECK(at != std::string::npos);
    for (const char* name : impls) {
        const std::string path = std::string("src/rtps/") + name + ".cpp";
        CHECK(std::ifstream(root + "/" + path).good());                    // the implementation exists
        const size_t next = cmake.find(path, at);
        CHECK(next != std::string::npos && next > at);                     // and follows the previous one
        at = next;
    }
    if (failures) { std::printf("%d failure(s)\n", failures); return EXIT_FAILURE; }
    std::printf("test_u2689cc8e8f_trailing_impls: all checks passed\n");
    return EXIT_SUCCESS;
}
