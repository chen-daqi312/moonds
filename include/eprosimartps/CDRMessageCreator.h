// Copyright 2016 Proyectos y Sistemas de Mantenimiento SL (eProsima).
// Ported to moonds (C++ DDS layer).
//
// CDRMessageCreator: static helpers that build RTPS wire bytes into a
// CDRMessage_t buffer.  Modelled by CdrMessageBuffer.lean (S1-S16) and
// RtpsHeaderEncoding.lean (H1-H13).

#ifndef EPROSIMARTPS_CDRMESSAGECREATOR_H_
#define EPROSIMARTPS_CDRMESSAGECREATOR_H_

#include "rtps_messages.h"
#include "rtps_error_codes.h"

// ---------------------------------------------------------------------------
// CDRMessageCreator
// ---------------------------------------------------------------------------
// All member functions are static; the class exists only as a namespace.
// Writers (addData … appendMsg) throw ERR_CDRMESSAGE_BUFFER_FULL (an int)
// when the buffer has no room; callers that need a bool result catch that
// exception (see createHeader, createSubmessageHeader).
class CDRMessageCreator {
public:
    CDRMessageCreator();
    ~CDRMessageCreator();

    // S3/S4: (re-)initialise msg, allocating `size` bytes.
    // Keeps msg->msg_endian; resets w_pos to 0.
    static bool initCDRMsg(CDRMessage_t* msg,
                           uint32_t size = RTPSMESSAGE_MAX_SIZE);

    // S5/S6: append `length` bytes from `data`; throw on overflow.
    static void addData(CDRMessage_t* msg, const octet* data, uint32_t length);

    // S8: append `length` bytes in reverse order; throw on overflow.
    static void addDataReversed(CDRMessage_t* msg, const octet* data, uint32_t length);

    // S9: append one octet; throw on overflow.
    static void addOctet(CDRMessage_t* msg, octet o);

    // S11/S12: append a uint16 in msg_endian byte order; throw on overflow.
    static void addUshort(CDRMessage_t* msg, uint16_t u);

    // S13: append a 4-byte entity id in msg_endian byte order; throw on overflow.
    static void addEntityId(CDRMessage_t* msg, const EntityId_t* id);

    // S14: append a parameter (id ushort + length ushort + value bytes);
    // throw on overflow.
    static void addParameter(CDRMessage_t* msg, const Parameter_t* p);

    // S15: append the first second->w_pos bytes of `second` into `first`;
    // throw on overflow.
    static void appendMsg(CDRMessage_t* first, CDRMessage_t* second);

    // H1-H5: (re-)init msg to RTPSMESSAGE_HEADER_SIZE, write the 20-octet
    // RTPS header; return true on success, false if size is too small.
    static bool createHeader(CDRMessage_t* msg, Header_t* header);

    // H7-H12: (re-)init msg to RTPSMESSAGE_SUBMESSAGEHEADER_SIZE, write
    // id + flags-byte + submsgsize ushort; return true iff 4 bytes fit.
    static bool createSubmessageHeader(CDRMessage_t* msg,
                                       SubmessageHeader_t* smh,
                                       uint32_t submsgsize);

    // D1-D9: build a DATA submessage body in a fresh internal buffer and
    // write (submessage header + body) into `msg`.
    // Returns false when the body overflows RTPSMESSAGE_MAX_SIZE (D6).
    // A throw from the final appendMsg is NOT caught (D7); it propagates to
    // the caller, leaving `msg` with only the 4-octet submessage header (D9).
    static bool createSubmessageData(CDRMessage_t* msg, DataSubM_t* DataSubM);

    // D11-D15: write the 20-octet RTPS header (default Header_t with guidPrefix
    // replaced) then the DATA submessage into `msg`.
    // Returns false if any exception is thrown (D11/D13).
    // With the RTPS size constants this always returns false for a body that fits,
    // leaving only the 20 header octets (D13).
    static bool createMessageData(CDRMessage_t* msg,
                                  const GuidPrefix_t& guidPrefix,
                                  DataSubM_t* DataSubM);
};

#endif /* EPROSIMARTPS_CDRMESSAGECREATOR_H_ */

