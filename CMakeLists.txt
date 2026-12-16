cmake_minimum_required(VERSION 3.10)
project(moonds CXX)

set(CMAKE_CXX_STANDARD 14)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

include_directories(${CMAKE_SOURCE_DIR}/include)

# ---------------------------------------------------------------------------
# libmoonds_rtps: CDR message layer
# ---------------------------------------------------------------------------
add_library(moonds_rtps STATIC
    src/cpp/CDRMessageCreator.cpp
)
target_include_directories(moonds_rtps PUBLIC
    ${CMAKE_SOURCE_DIR}/include
)

# ---------------------------------------------------------------------------
# Smoke test (run by test.sh)
# ---------------------------------------------------------------------------
add_executable(smoke_test tests/smoke_test.cpp)
target_link_libraries(smoke_test moonds_rtps)

