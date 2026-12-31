#include "u9281ff1ed4_check.hpp"
#include <cstring>
using namespace u9281;
int main() {
    // Destroying a creator (also through a base pointer) releases nothing owned elsewhere.
    CDRMessage_t m;
    CDRMessage::addOctet(&m, 0x42);
    { CDRMessageCreator c; (void)c; }
    CDRMessageCreator* p = new CDRMessageCreator();
    delete p;
    CHECK(m.w_pos == 1 && m.buffer[0] == 0x42);
    U9281_DONE();
}
