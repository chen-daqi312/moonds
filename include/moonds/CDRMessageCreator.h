#ifndef MOONDS_CDRMESSAGECREATOR_H
#define MOONDS_CDRMESSAGECREATOR_H

#include "rtps_common.h"
#include "rtps_messages.h"

namespace moonds {
namespace rtps {

class CDRMessageCreator {
public:
    CDRMessageCreator();
    ~CDRMessageCreator();

    static bool initCDRMsg(CDRMessage_t* msg, uint32_t size);
    static bool initCDRMsg(CDRMessage_t* msg);

    static bool addData(CDRMessage_t* msg, const octet* data, uint32_t length);
    static bool addDataReversed(CDRMessage_t* msg, const octet* data, uint32_t length);
    static bool addOctet(CDRMessage_t* msg, octet o);
    static bool addUshort(CDRMessage_t* msg, uint16_t us);
    static bool addEntityId(CDRMessage_t* msg, const EntityId_t* id);
    static bool addParameter(CDRMessage_t* msg, const Parameter_t* param);

    static bool appendMsg(CDRMessage_t* first, CDRMessage_t* second);

    static bool createHeader(CDRMessage_t* msg, const Header_t* header);
    static bool createSubmessageHeader(CDRMessage_t* msg, const SubmessageHeader_t* smh,
                                        unsigned short octetsToNextHeader);
};

} // namespace rtps
} // namespace moonds

#endif // MOONDS_CDRMESSAGECREATOR_H

