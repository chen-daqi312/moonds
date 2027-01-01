// Unit u67e296bcc4: every row of .einsteinOS/port/u67e296bcc4.tsv names a definition that exists in
// the file it points to, and the ten reference definitions are usable from C++.
#include <fstream>
#include <sstream>
#include <string>
#include <type_traits>
#include <vector>

#include "check.hpp"
#include "moonds/rtps/rtps_all.hpp"

using namespace moonds::rtps;

static std::string slurp(const std::string& path) {
    std::ifstream f(path);
    std::stringstream ss; ss << f.rdbuf();
    return ss.str();
}

int main() {
    const std::string root = MOONDS_SOURCE_DIR;
    std::ifstream tsv(root + "/.einsteinOS/port/u67e296bcc4.tsv");
    CHECK(tsv.good());
    std::string line;
    int rows = 0;
    while (std::getline(tsv, line)) {
        if (line.empty()) continue;
        std::vector<std::string> c;
        std::stringstream ls(line);
        for (std::string f; std::getline(ls, f, '\t');) c.push_back(f);
        CHECK(c.size() == 4u);
        if (c.size() != 4u) continue;
        ++rows;
        const std::string text = slurp(root + "/" + c[2]);
        CHECK(!text.empty());
        // A qualified name (Class::member) is defined when its member part appears in the file.
        const std::string member = c[3].substr(c[3].rfind(':') == std::string::npos ? 0 : c[3].rfind(':') + 1);
        CHECK(text.find(member) != std::string::npos);
    }
    CHECK(rows == 10);

    // The five Participant.h types and the DomainParticipant definitions are real C++ entities.
    static_assert(std::is_class<Endpoint>::value, "Endpoint");
    static_assert(std::is_class<Participant>::value, "Participant");
    static_assert(std::is_class<RTPSReader>::value, "RTPSReader");
    static_assert(std::is_class<RTPSWriter>::value, "RTPSWriter");
    static_assert(std::is_class<StatelessWriter>::value, "StatelessWriter");
    static_assert(std::is_class<DomainParticipant>::value, "DomainParticipant");
    static_assert(std::is_base_of<RTPSWriter, StatelessWriter>::value, "StatelessWriter is a writer");
    static_assert(std::is_base_of<Endpoint, RTPSReader>::value, "RTPSReader is an endpoint");
    CHECK(DomainParticipant::instanceFlag == false && DomainParticipant::single == nullptr);
    DomainParticipant* d = DomainParticipant::getInstance();
    CHECK(d == DomainParticipant::single && d->getNewId() == 1u);
    DONE();
}
