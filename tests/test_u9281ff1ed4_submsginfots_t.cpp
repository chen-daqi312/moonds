#include "u9281ff1ed4_check.hpp"
using namespace u9281;
int main() {
    SubmsgInfoTS_t ts;
    CHECK(ts.SubmessageHeader.submessageId == INFO_TS);
    CHECK(ts.timestamp.seconds == 0 && ts.timestamp.fraction == 0);
    CHECK(SubmsgInfoTS_t::kNumFlags == 0);
    U9281_DONE();
}
