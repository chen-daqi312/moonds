// u471fb7840c · definition 21/36: SubmsgInfoTS_t (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    SubmsgInfoTS_t ts;
    CHECK(ts.SubmessageHeader.submessageId == INFO_TS);
    CHECK(ts.timestamp.seconds == 0 && ts.timestamp.fraction == 0);
    CHECK(SubmsgInfoTS_t::kNumFlags == 0);
    U471F_DONE();
}
