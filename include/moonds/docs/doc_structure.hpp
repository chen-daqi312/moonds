// moonds — the documentation structure stated by the reference doc snapshot:
// module tree, documented member lists, and the classes refman.tex documents.
#pragma once
#include <algorithm>
#include <set>
#include <string>
#include <vector>

namespace moonds {
namespace docs {

/// A documentation group with its child groups (modules.html).
struct Group {
    std::string name;
    std::vector<Group> children;
};

/// The module tree: one top group, the API reference, whose only child is Exceptions.
inline Group moduleTree() { return Group{"eProsima RTPS API Reference", {Group{"Exceptions", {}}}}; }

/// The parent group named by the Exceptions page ("ingroups").
inline std::string exceptionsParent() { return "eProsima RTPS API Reference"; }

/// Documented members of GUID_t and TopicKind_t.
inline std::vector<std::string> guidMembers() { return {"entityId", "guidPrefix"}; }
inline std::vector<std::string> topicKindMembers() { return {"value"}; }

/// The classes and structures refman.tex documents, in input order.
inline std::vector<std::string> refmanClasses() {
    return {"CacheChange_t", "CDRMessage", "CDRMessage_t", "CDRMessageCreator", "Endpoint", "EntityId_t",
            "GUID_t", "GuidPrefix_t", "Header_t", "HistoryCache", "Locator_t", "MessageReceiver",
            "Parameter_t", "Participant", "ProtocolVersion_t", "ReaderLocator", "RTPSReader", "RTPSWriter",
            "SequenceNumber_t", "SequenceNumberSet_t", "SerializedPayload_t", "StatelessWriter",
            "SubmessageHeader_t", "SubmsgAcknack_t", "SubmsgData_t", "SubmsgGap_t", "SubmsgHeartbeat_t",
            "SubmsgInfoTS_t", "ThreadListen", "ThreadSend", "Time_t", "TopicKind_t", "WriterParams_t"};
}

/// Classes declared in the headers of the reference snapshot.
inline std::vector<std::string> headerClasses() {
    return {"CDRMessage", "CDRMessageCreator", "HistoryCache", "MessageReceiver", "Participant",
            "Header_t", "SubmessageHeader_t", "SubmsgData_t", "SubmsgHeartbeat_t", "SubmsgAcknack_t",
            "SubmsgGap_t", "SubmsgInfoTS_t", "CDRMessage_t", "StatelessWriter"};
}

/// The chapters of refman.tex, in order. The class index appears twice:
/// once as the class hierarchy and once as the annotated class list.
inline std::vector<std::string> refmanChapters() {
    return {"eProsima RTPS Implementation", "Module Index", "Class Index", "Class Index",
            "Module Documentation", "Class Documentation"};
}

/// How many times `name` occurs in `v`.
inline size_t occurrences(const std::vector<std::string>& v, const std::string& name) {
    return static_cast<size_t>(std::count(v.begin(), v.end(), name));
}

/// Number of distinct names in a list.
inline size_t distinctCount(const std::vector<std::string>& v) {
    return std::set<std::string>(v.begin(), v.end()).size();
}

/// Whether every name of `sub` appears in `all`.
inline bool coversAll(const std::vector<std::string>& all, const std::vector<std::string>& sub) {
    return std::all_of(sub.begin(), sub.end(), [&](const std::string& s) {
        return std::find(all.begin(), all.end(), s) != all.end();
    });
}

}  // namespace docs
}  // namespace moonds
