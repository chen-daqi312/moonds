#include "uf25acd142f_harness.hpp"
int main() {
    for (auto& t : uf_tests()) t.second();
    std::printf("%zu tests, %d failures\n", uf_tests().size(), uf_fails());
    return uf_fails() ? 1 : 0;
}
