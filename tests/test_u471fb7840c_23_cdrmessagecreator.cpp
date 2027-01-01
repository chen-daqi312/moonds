// u471fb7840c · definition 23/36: CDRMessageCreator (include/eprosimartps/CDRMessageCreator.h)
#include "u471fb7840c_check.hpp"
#include <string>
using namespace u471f;
int main() {
    // CDRMessageCreator: stateless; the four submessage implementations follow it, Data first, Gap last.
    CDRMessageCreator* c = new CDRMessageCreator();
    delete c;
    auto impls = CDRMessageCreator::submessageImplementations();
    CHECK(std::string(impls[0]) == "DataMsg" && std::string(impls[1]) == "HeartbeatMsg");
    CHECK(std::string(impls[2]) == "AckNackMsg" && std::string(impls[3]) == "GapMsg");
    U471F_DONE();
}
