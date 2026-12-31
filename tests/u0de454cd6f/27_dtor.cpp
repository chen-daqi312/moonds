#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CDRMessageCreator* p = new CDRMessageCreator(); CHECK(p != nullptr); delete p;
    CDRMessage_t m; CDRMessageCreator::addOctet(&m, 7); CHECK(m.w_pos == 1);
    DONE();
}
