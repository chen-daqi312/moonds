// u471fb7840c · definition 24/36: CDRMessageCreator::CDRMessageCreator (src/cpp/CDRMessageCreator.cpp)
#include "u471fb7840c_check.hpp"
#include <cstring>
using namespace u471f;
int main() {
    // The creator holds no state: constructing one allocates nothing and leaves messages untouched.
    CDRMessage_t m;
    CDRMessageCreator c;
    (void)c;
    CHECK(m.w_pos == 0 && m.buffer.empty());
    CHECK(sizeof(CDRMessageCreator) == sizeof(void*));  // only the vtable pointer
    U471F_DONE();
}
