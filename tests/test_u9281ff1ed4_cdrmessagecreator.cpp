#include "u9281ff1ed4_check.hpp"
#include <string>
using namespace u9281;
int main() {
    // CDRMessageCreator: stateless; the four submessage implementations follow it, Data first, Gap last.
    CDRMessageCreator* c = new CDRMessageCreator();
    delete c;
    auto impls = CDRMessageCreator::submessageImplementations();
    CHECK(std::string(impls[0]) == "DataMsg" && std::string(impls[1]) == "HeartbeatMsg");
    CHECK(std::string(impls[2]) == "AckNackMsg" && std::string(impls[3]) == "GapMsg");
    U9281_DONE();
}
