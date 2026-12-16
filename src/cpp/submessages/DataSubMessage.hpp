// Copyright 2016 Proyectos y Sistemas de Mantenimiento SL (eProsima).
// Ported to moonds (C++ DDS layer).
//
// Inline definitions of CDRMessageCreator::createSubmessageData and
// CDRMessageCreator::createMessageData.
//
// Theory: DataSubmessageEncoding.lean (D1-D15).
// Sources: src/cpp/CDRMessageCreator.cpp, include/eprosimartps/CDRMessageCreator.h,
//          include/eprosimartps/rtps_messages.h
//
// This file is #included at the bottom of CDRMessageCreator.cpp; it must not be
// included independently (it uses types and declarations from that translation unit).

#ifndef EPROSIMARTPS_DATASUBMESSAGE_HPP_
#define EPROSIMARTPS_DATASUBMESSAGE_HPP_

#include "eprosimartps/CDRMessageCreator.h"
#include "eprosimartps/rtps_messages.h"
#include "eprosimartps/rtps_error_codes.h"
#include "eprosimartps/rtps_common.h"

// ---------------------------------------------------------------------------
// DSM_NATIVE_ENDIAN: same preprocessor cascade as DEFAULT_ENDIAN in
// CDRMessageCreator.cpp (CdrMessageBuffer.lean S1).
// Defined in an anonymous namespace so each including TU gets its own copy
// without ODR issues.
// ---------------------------------------------------------------------------
namespace {
#if defined(__LITTLE_ENDIAN__)
  const Endianness_t DSM_NATIVE_ENDIAN = LITTLEEND;
#elif defined(__BIG_ENDIAN__)
  const Endianness_t DSM_NATIVE_ENDIAN = BIGEND;
#else
  // S1: gcc/Linux defines neither → default is LITTLEEND.
  const Endianness_t DSM_NATIVE_ENDIAN = LITTLEEND;
#endif
} // anonymous namespace

// ---------------------------------------------------------------------------
// CDRMessageCreator::createSubmessageData  (DataSubmessageEncoding.lean D1-D9)
// ---------------------------------------------------------------------------
// D1: build body in a fresh CDRMessage_t sized RTPSMESSAGE_MAX_SIZE; its
//     endianness is BIGEND when flags[0] is set, LITTLEEND otherwise.
// D2: body starts with ushort 0 (extra flags), ushort
//     RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG, reader id, writer id — 12 octets.
// D3: when flags[1] is set, write each inline-QoS parameter in list order,
//     then PID_SENTINEL and 0 as ushorts; otherwise no QoS octets.
// D4: when flags[2] or flags[3] is set, write the serialized payload;
//     reversed when body endianness ≠ DEFAULT_ENDIAN; otherwise no payload.
// D5: every part is written in the body's endianness.
// D6: if the body does not fit, catch the int exception, return false and
//     leave `msg` (the target) completely untouched.
// D7: on body success, write the submessage header (sized by body w_pos) into
//     `msg` via createSubmessageHeader, then append the body via appendMsg;
//     a throw from appendMsg is NOT caught — it propagates to the caller.
// D8: body w_pos is passed as uint16_t → size field is body length % 65536.
// D9: with RTPSMESSAGE_SUBMESSAGEHEADER_SIZE = 4 and body ≥ 12 octets,
//     createSubmessageHeader reinits `msg` to 4 bytes, then appendMsg always
//     throws ERR_CDRMESSAGE_BUFFER_FULL; `msg` retains only those 4 octets.
bool CDRMessageCreator::createSubmessageData(CDRMessage_t* msg,
                                              DataSubM_t* DataSubM)
{
    // D1: body is a fresh RTPSMESSAGE_MAX_SIZE buffer.
    CDRMessage_t submsg;
    initCDRMsg(&submsg, RTPSMESSAGE_MAX_SIZE);
    // D1: body endianness from flags[0] (BIGEND when set, LITTLEEND otherwise).
    submsg.msg_endian = DataSubM->SubmessageHeader.flags[0] ? BIGEND : LITTLEEND;

    try {
        // D2: extra flags ushort = 0 (5 octets total; starts the 12-octet fixed part).
        // D5: written in body's endianness.
        addUshort(&submsg, static_cast<uint16_t>(0));
        // D2: octets-to-inline-QoS ushort.
        addUshort(&submsg, RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG);
        // D2: reader entity id (4 octets in body's endianness — S13).
        addEntityId(&submsg, &DataSubM->readerId);
        // D2: writer entity id (4 octets in body's endianness — S13).
        addEntityId(&submsg, &DataSubM->writerId);

        // D3: inline-QoS block when flags[1] is set.
        if (DataSubM->SubmessageHeader.flags[1]) {
            // D3: each parameter in list order (S14).
            for (const Parameter_t& p : DataSubM->inlineQos)
                addParameter(&submsg, const_cast<Parameter_t*>(&p));
            // D3: PID_SENTINEL then 0 as ushorts.
            addUshort(&submsg, PID_SENTINEL);
            addUshort(&submsg, static_cast<uint16_t>(0));
        }

        // D4: serialized payload when flags[2] or flags[3] is set.
        if (DataSubM->SubmessageHeader.flags[2] || DataSubM->SubmessageHeader.flags[3]) {
            // D4: reversed when body endianness ≠ DEFAULT_ENDIAN.
            if (submsg.msg_endian == DSM_NATIVE_ENDIAN) {
                addData(&submsg,
                        DataSubM->serializedPayload.data.data(),
                        DataSubM->serializedPayload.length);
            } else {
                addDataReversed(&submsg,
                                DataSubM->serializedPayload.data.data(),
                                DataSubM->serializedPayload.length);
            }
        }
    } catch (int) {
        // D6: body overflow — catch, return false; `msg` (target) is untouched.
        return false;
    }

    // D7: write submessage header into `msg`, sized by body w_pos.
    // D8: cast to uint16_t → size field = body length % 65536.
    createSubmessageHeader(msg,
                           &DataSubM->SubmessageHeader,
                           static_cast<uint16_t>(submsg.w_pos));

    // D7: append body into `msg`; throw from appendMsg is NOT caught here.
    // D9: with RTPSMESSAGE_SUBMESSAGEHEADER_SIZE = 4 this always throws for
    //     RTPS bodies (body ≥ 12 octets), leaving `msg` with only 4 octets.
    appendMsg(msg, &submsg);
    return true;
}

// ---------------------------------------------------------------------------
// CDRMessageCreator::createMessageData  (DataSubmessageEncoding.lean D10-D15)
// ---------------------------------------------------------------------------
// D10: if size constants were large enough the target would hold the submessage
//      header followed by the body after createSubmessageData.
// D11: writes the RTPS header built from the default Header_t with only guidPrefix
//      replaced, builds the DATA submessage in a fresh local CDRMessage_t, appends
//      it into `msg`, and returns false if anything throws.
// D12: the local submessage target is fresh (default-constructed → BIGEND), so the
//      submessage header is written big-endian regardless of flags[0].
// D13: with RTPSMESSAGE_HEADER_SIZE ≥ 20 and subHdr size 4, a body that fits in
//      RTPSMESSAGE_MAX_SIZE makes the appendMsg inside createSubmessageData throw;
//      that throw propagates out of createSubmessageData, is caught here, and
//      createMessageData returns false leaving only the 20 header octets.
// D14: a body that does not fit makes createSubmessageData return false with the
//      local submsgTarget untouched (w_pos=0); appendMsg of 0 bytes succeeds, so
//      createMessageData returns true with only the 20 header octets.
// D15: if all size constants were large enough, createMessageData would return true
//      with header, submessage header and body concatenated.
bool CDRMessageCreator::createMessageData(CDRMessage_t* msg,
                                           const GuidPrefix_t& guidPrefix,
                                           DataSubM_t* DataSubM)
{
    // D11: build header from default Header_t with only guidPrefix replaced (R2/R3).
    Header_t hdr;             // R2: defaults: PROTOCOLVERSION, VENDORID_UNKNOWN, GUIDPREFIX_UNKNOWN
    hdr.guidPrefix = guidPrefix; // D11: only the GUID prefix is changed
    // H1-H5: (re-)inits `msg` to RTPSMESSAGE_HEADER_SIZE, writes 20 header octets.
    createHeader(msg, &hdr);

    // D12: fresh default-constructed CDRMessage_t: buffer=nullptr, w_pos=0, BIGEND.
    CDRMessage_t submsgTarget;

    try {
        // D11: build DATA submessage into the fresh local target.
        // D6: body overflow → createSubmessageData returns false, submsgTarget untouched (w_pos=0).
        // D7/D9: body fits → appendMsg inside createSubmessageData throws → propagates here.
        createSubmessageData(&submsgTarget, DataSubM);

        // D11/D15: append submessage (or 0 bytes on body overflow — D14) to main msg.
        // D14: when submsgTarget.w_pos=0, this is a no-op → return true (header only).
        appendMsg(msg, &submsgTarget);
        return true;
    } catch (int) {
        // D11/D13: any throw → return false with only the header written.
        return false;
    }
}

#endif /* EPROSIMARTPS_DATASUBMESSAGE_HPP_ */

