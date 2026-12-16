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


# ---------------------------------------------------------------------------
# Undersized-header variant: exercises the overflow branches of createHeader
# (H5) and createSubmessageHeader (H12), unreachable with the default sizes.
# ---------------------------------------------------------------------------
add_library(moonds_rtps_small STATIC src/cpp/CDRMessageCreator.cpp)
target_compile_definitions(moonds_rtps_small PUBLIC
    RTPSMESSAGE_HEADER_SIZE=8u RTPSMESSAGE_SUBMESSAGEHEADER_SIZE=3u)
add_executable(smoke_test_small tests/smoke_test_small.cpp)
target_link_libraries(smoke_test_small moonds_rtps_small)

# ---------------------------------------------------------------------------
# Per-statement tests: one block per theory statement
# ---------------------------------------------------------------------------
add_executable(cdr_message_buffer_test tests/cdr_message_buffer_test.cpp)
target_link_libraries(cdr_message_buffer_test moonds_rtps)
add_executable(rtps_header_encoding_test tests/rtps_header_encoding_test.cpp)
target_link_libraries(rtps_header_encoding_test moonds_rtps)
