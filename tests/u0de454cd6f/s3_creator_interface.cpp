// u0de454cd6f, CdrMessageCreatorInterface.lean: one check per theorem / source sentence.
#include <cstring>
#include <vector>

#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;

namespace {
// createMessageK = RTPS header carrying the guid prefix, then what createSubmessageK writes.
template <typename S>
bool messageIsHeaderPlusSubmessage(S proto) {
    GuidPrefix_t g; for (int i = 0; i < 12; ++i) g.value[i] = static_cast<octet>(0x10 + i);
    S a = proto, b = proto, c = proto;
    CDRMessage_t full, viaTemplate, sub, head;
    CDRMessageCreator::initCDRMsg(&full); CDRMessageCreator::initCDRMsg(&viaTemplate);
    CDRMessageCreator::initCDRMsg(&sub);
    if (!buildMessage(&full, g, &a)) return false;
    if (!BuilderOf<S>::msg(&viaTemplate, g, &b) || viaTemplate.buffer != full.buffer) return false;
    if (!buildSubmessage(&sub, &c)) return false;
    Header_t h; h.guidPrefix = g;
    CDRMessageCreator::createHeader(&head, &h);
    std::vector<octet> expect = head.buffer;
    expect.insert(expect.end(), sub.buffer.begin(), sub.buffer.end());
    return full.buffer == expect;  // the extra parameter is exactly the guid prefix in the header
}
}  // namespace

int main() {
    CHECK(sizeof(kDeclaredMethods) / sizeof(kDeclaredMethods[0]) == 10);   // methods_length
    for (int i = 0; i < 10; ++i)
        for (int j = i + 1; j < 10; ++j)
            CHECK(std::strcmp(kDeclaredMethods[i].name, kDeclaredMethods[j].name) != 0);  // method_names_nodup
#ifdef CDRMESSAGECREATOR_H_
    CHECK(true);                                            // include_guard
#else
    CHECK(false);
#endif
    eprosima::rtps::CDRMessageCreator inNamespace;          // class_namespace: eprosima::rtps
    (void)inNamespace;
    CHECK(std::has_virtual_destructor<CDRMessageCreator>::value);       // destructor_virtual
    CHECK(std::is_default_constructible<CDRMessageCreator>::value);     // default_constructor
    CHECK(declaredArity("createHeader") == 2);              // createHeader_arity
    CHECK(declaredArity("createSubmessageHeader") == 3);    // createSubmessageHeader_arity
    CHECK(declaredArity("noSuchBuilder") == -1);
    for (BuilderKind k : kBuilderKinds) {
        CHECK(declaredArity(messageBuilderName(k)) == 3);                   // message_builder_arity
        CHECK(declaredArity(submessageBuilderName(k)) == 2);                // submessage_builder_arity
        CHECK(declaredArity(messageBuilderName(k)) == declaredArity(submessageBuilderName(k)) + 1);  // message_has_extra_guidprefix
    }
    for (const DeclaredMethod& m : kDeclaredMethods) CHECK(m.returnsBool);  // all_return_bool
    CHECK(BuilderOf<SubmsgData_t>::kind == BuilderKind::data && BuilderOf<SubmsgGap_t>::kind == BuilderKind::gap &&
          BuilderOf<SubmsgHeartbeat_t>::kind == BuilderKind::heartbeat &&
          BuilderOf<SubmsgAcknack_t>::kind == BuilderKind::acknack);        // message/submessage_builders_declared

    SubmsgData_t d; d.dataFlag = true; d.writerSN.low = 3; d.serializedPayload = {1, 2, 3, 4};
    d.readerId = EntityId_t(0, 0, 0, 0); d.writerId = EntityId_t(0, 0, 1, 0x02);
    CHECK(messageIsHeaderPlusSubmessage(d));
    SubmsgHeartbeat_t hb; hb.firstSN.low = 1; hb.lastSN.low = 4; hb.count = 2;
    CHECK(messageIsHeaderPlusSubmessage(hb));
    SubmsgAcknack_t an; an.readerSNState.base.low = 1; an.readerSNState.numBits = 8; an.readerSNState.bitmap = {0x80000000u};
    CHECK(messageIsHeaderPlusSubmessage(an));
    SubmsgGap_t gp; gp.gapStart.low = 2; gp.gapList.base.low = 5;
    CHECK(messageIsHeaderPlusSubmessage(gp));
    DONE();
}
