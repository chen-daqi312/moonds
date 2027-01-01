// u471fb7840c · definition 35/36: result_print (utils/pcTests/ParticipantTest/ParticipantTest.cpp)
// u471fb7840c · ParticipantTest.cpp result_print: one padded line, result passed through.
#include <cstring>
#include "ParticipantTest.hpp"
#include "u471fb7840c_check.hpp"
using namespace moonds::pctest;
int main() {
    std::FILE* f = std::tmpfile();
    CHECK(result_print("alpha", true, f) == true);
    CHECK(result_print("beta", false, f) == false);
    std::rewind(f);
    char line[128];
    CHECK(std::fgets(line, sizeof line, f) && std::string(line) == format_result("alpha", true) + "\n");
    CHECK(std::fgets(line, sizeof line, f) && std::string(line) == format_result("beta", false) + "\n");
    std::fclose(f);
    CHECK(result_print("null stream", true, nullptr) == true);
    U471F_DONE();
}
