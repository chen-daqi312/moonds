// Unit u2689cc8e8f — CdrMessageCreatorInterface.lean: the declared shape of CDRMessageCreator.
#include "moonds/rtps/CDRMessageCreator.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"  // the guard makes a second include harmless

#include <cstdio>
#include <cstdlib>
#include <type_traits>

// include_guard: the guard macro is CDRMESSAGECREATOR_H_.
#ifndef CDRMESSAGECREATOR_H_
#error "CDRMessageCreator.hpp must define CDRMESSAGECREATOR_H_"
#endif

// class_namespace: the class lives in eprosima::rtps.
using Creator = eprosima::rtps::CDRMessageCreator;
using namespace eprosima::rtps;

// default_constructor / destructor_virtual.
static_assert(std::is_default_constructible<Creator>::value, "default constructor");
static_assert(std::has_virtual_destructor<Creator>::value, "virtual destructor");

// Parameter count of a free (static) function pointer type.
template <typename F> struct Arity;
template <typename R, typename... A> struct Arity<R (*)(A...)> {
    static constexpr int value = sizeof...(A);
    using Ret = R;
};
#define ARITY(f) Arity<decltype(&Creator::f)>::value
#define RETURNS_BOOL(f) std::is_same<Arity<decltype(&Creator::f)>::Ret, bool>::value

// createHeader takes 2, createSubmessageHeader takes 3.
static_assert(ARITY(createHeader) == 2, "createHeader(msg, H)");
static_assert(ARITY(createSubmessageHeader) == 3, "createSubmessageHeader(msg, SubMH, size)");
// message_builder_arity: createMessageK(msg, guidprefix, SubM) for every kind K.
static_assert(ARITY(createMessageData) == 3 && ARITY(createMessageHeartbeat) == 3 &&
              ARITY(createMessageAcknack) == 3 && ARITY(createMessageGap) == 3, "message builders");
// submessage_builder_arity: createSubmessageK(submsg, SubM).
static_assert(ARITY(createSubmessageData) == 2 && ARITY(createSubmessageHeartbeat) == 2 &&
              ARITY(createSubmessageAcknack) == 2 && ARITY(createSubmessageGap) == 2, "submessage builders");
// message_has_extra_guidprefix: the message builder takes one more parameter, a GuidPrefix_t.
static_assert(ARITY(createMessageData) == ARITY(createSubmessageData) + 1, "Data");
static_assert(ARITY(createMessageHeartbeat) == ARITY(createSubmessageHeartbeat) + 1, "Heartbeat");
static_assert(ARITY(createMessageAcknack) == ARITY(createSubmessageAcknack) + 1, "AckNack");
static_assert(ARITY(createMessageGap) == ARITY(createSubmessageGap) + 1, "Gap");
static_assert(std::is_same<decltype(&Creator::createMessageGap),
                           bool (*)(CDRMessage_t*, const GuidPrefix_t&, SubmsgGap_t*)>::value, "guid prefix param");
// all_return_bool: all ten declared methods return bool.
static_assert(RETURNS_BOOL(createHeader) && RETURNS_BOOL(createSubmessageHeader) &&
              RETURNS_BOOL(createMessageData) && RETURNS_BOOL(createSubmessageData) &&
              RETURNS_BOOL(createMessageHeartbeat) && RETURNS_BOOL(createSubmessageHeartbeat) &&
              RETURNS_BOOL(createMessageAcknack) && RETURNS_BOOL(createSubmessageAcknack) &&
              RETURNS_BOOL(createMessageGap) && RETURNS_BOOL(createSubmessageGap), "bool returns");

int main() {
    // The default constructor and the virtual destructor run.
    Creator* c = new Creator();
    delete c;
    std::printf("test_u2689cc8e8f_creator_interface: all checks passed\n");
    return EXIT_SUCCESS;
}
