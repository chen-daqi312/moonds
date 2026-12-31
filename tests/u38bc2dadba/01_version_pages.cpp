// Sentence: the version header states VERSION_STR "0.0.1" with major 0, minor 0, release 1,
// and every page shows project "eProsima RTPS", version 0.0.1.
#include <cstring>
#include <string>
#include "check.hpp"
#include "moonds/docs/doc_facts.hpp"
using namespace moonds::docs;

static_assert(VERSION_MAJOR == 0 && VERSION_MINOR == 0 && VERSION_RELEA == 1, "version 0.0.1");

int main() {
    CHECK(std::string(VERSION_STR) == "0.0.1");
    CHECK(versionFromParts() == VERSION_STR);
    CHECK(std::string(kProjectNumber) == VERSION_STR);
    CHECK(sizeof(kPageHeaders) / sizeof(kPageHeaders[0]) == 6);
    for (const auto& p : kPageHeaders) {
        CHECK(std::strcmp(p.projectName, "eProsima RTPS") == 0);
        CHECK(std::strcmp(p.projectNumber, "0.0.1") == 0);
    }
    DONE();
}
