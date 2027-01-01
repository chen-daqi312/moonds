// u9281ff1ed4 · ParticipantTest.cpp result_print_part: indented line when print_detail_1, result passed through.
#include "ParticipantTest.hpp"
#include "u9281ff1ed4_check.hpp"
using namespace moonds::pctest;
int main() {
    std::FILE* f = std::tmpfile();
    CHECK(result_print_part("part", false, f) == false);
    std::rewind(f);
    char line[128];
    CHECK(std::fgets(line, sizeof line, f) && std::string(line) == "  " + format_result("part", false) + "\n");
    std::fclose(f);
    U9281_DONE();
}
