#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CDRMessageCreator c; (void)c;
    CDRMessageCreator* p = new CDRMessageCreator(); CHECK(p != nullptr); delete p;
    DONE();
}
