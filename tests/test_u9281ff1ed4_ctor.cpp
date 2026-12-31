#include "u9281ff1ed4_check.hpp"
#include <cstring>
using namespace u9281;
int main() {
    // The creator holds no state: constructing one allocates nothing and leaves messages untouched.
    CDRMessage_t m;
    CDRMessageCreator c;
    (void)c;
    CHECK(m.w_pos == 0 && m.buffer.empty());
    CHECK(sizeof(CDRMessageCreator) == sizeof(void*));  // only the vtable pointer
    U9281_DONE();
}
