// Unit ubf7365a761: every row of .einsteinOS/port/ubf7365a761.tsv names a definition present in the file it points to,
// and the 21 reference definitions are usable C++ entities.
#include <fstream>
#include <sstream>
#include <string>
#include <type_traits>
#include <vector>
#include "check.hpp"
#include "moonds/rtps/rtps_all.hpp"
using namespace moonds::rtps;
static std::string slurp(const std::string& p) { std::ifstream f(p); std::stringstream ss; ss << f.rdbuf(); return ss.str(); }
int main() {
    const std::string root = MOONDS_SOURCE_DIR;
    std::ifstream tsv(root + "/.einsteinOS/port/ubf7365a761.tsv");
    CHECK(tsv.good());
    int rows = 0;
    for (std::string line; std::getline(tsv, line);) {
        if (line.empty()) continue;
        std::vector<std::string> c;
        std::stringstream ls(line);
        for (std::string f; std::getline(ls, f, '\t');) c.push_back(f);
        CHECK(c.size() == 4u);
        if (c.size() != 4u) continue;
        ++rows;
        const std::string text = slurp(root + "/" + c[2]);
        CHECK(!text.empty());
        const std::string name = c[3];
        const size_t q = name.rfind("::");
        const std::string cls = q == std::string::npos ? "" : name.substr(0, q);
        const std::string member = q == std::string::npos ? name : name.substr(q + 2);
        // A qualified name is defined out of line as Class::member; a type is defined as "class Name".
        if (q != std::string::npos) CHECK(text.find(cls + "::" + member) != std::string::npos);
        else CHECK(text.find("class " + member) != std::string::npos);
    }
    CHECK(rows == 21);
    static_assert(std::is_class<DomainParticipant>::value && std::is_class<HistoryCache>::value, "types");
    static_assert(std::is_class<MessageReceiver>::value && std::is_class<Participant>::value, "types");
    static_assert(std::is_base_of<Endpoint, RTPSWriter>::value && std::is_base_of<Endpoint, RTPSReader>::value, "endpoints");
    static_assert(std::is_base_of<RTPSWriter, StatelessWriter>::value, "StatelessWriter is a writer");
    static_assert(std::is_same<decltype(&DomainParticipant::getInstance), DomainParticipant* (*)()>::value, "getInstance");
    static_assert(std::is_same<decltype(DomainParticipant::instanceFlag), bool>::value, "instanceFlag");
    static_assert(std::is_same<decltype(DomainParticipant::single), DomainParticipant*>::value, "single");
    (void)&DomainParticipant::getNewId;
    (void)&HistoryCache::add_change; (void)&HistoryCache::get_change; (void)&HistoryCache::updateMaxMinSeqNum;
    (void)&HistoryCache::get_seq_num_min; (void)&HistoryCache::get_seq_num_max;
    (void)static_cast<bool (HistoryCache::*)(SequenceNumber_t)>(&HistoryCache::remove_change);
    static_assert(std::has_virtual_destructor<HistoryCache>::value, "~HistoryCache");
    DONE();
}
