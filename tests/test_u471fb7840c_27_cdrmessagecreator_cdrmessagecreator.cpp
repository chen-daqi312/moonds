// u471fb7840c · definition 27/36: CDRMessageCreator::~CDRMessageCreator (src/cpp/CDRMessageCreator.cpp)
#include "u471fb7840c_check.hpp"
#include <cstring>
using namespace u471f;
int main() {
    // Destroying a creator (also through a base pointer) releases nothing owned elsewhere.
    CDRMessage_t m;
    CDRMessage::addOctet(&m, 0x42);
    { CDRMessageCreator c; (void)c; }
    CDRMessageCreator* p = new CDRMessageCreator();
    delete p;
    CHECK(m.w_pos == 1 && m.buffer[0] == 0x42);
    U471F_DONE();
}
