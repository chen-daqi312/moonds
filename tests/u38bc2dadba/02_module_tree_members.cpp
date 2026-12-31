// Sentences: the module tree has one top group, the API reference, with one child, Exceptions;
// the Exceptions page names the API reference as its parent group.
// GUID_t documents exactly the members entityId and guidPrefix; TopicKind_t exactly value.
#include <type_traits>
#include "check.hpp"
#include "moonds/docs/doc_structure.hpp"
#include "moonds/rtps/CacheChange.hpp"
#include "moonds/rtps/Endpoint.hpp"
using namespace moonds::docs;
using moonds::rtps::GUID_t;

// moonds' GUID_t has exactly the two documented members: 12-byte prefix + 4-byte entity id.
static_assert(sizeof(GUID_t{}.guidPrefix) + sizeof(GUID_t{}.entityId) == 16, "GUID is 16 bytes");
static_assert(sizeof(GUID_t) == 16, "GUID_t has no other members");
// TopicKind_t carries one value.
static_assert(sizeof(moonds::rtps::TopicKind_t) == 1, "TopicKind_t is one value");

int main() {
    Group t = moduleTree();
    CHECK(t.name == "eProsima RTPS API Reference");
    CHECK(t.children.size() == 1);
    CHECK(t.children[0].name == "Exceptions");
    CHECK(t.children[0].children.empty());
    CHECK(exceptionsParent() == t.name);
    CHECK(guidMembers().size() == 2);
    CHECK(coversAll(guidMembers(), {"guidPrefix", "entityId"}));
    CHECK(topicKindMembers() == std::vector<std::string>{"value"});
    DONE();
}
