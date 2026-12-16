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

# ---------------------------------------------------------------------------
# DATA submessage encoding tests (DataSubmessageEncoding.lean D1-D15)
# ---------------------------------------------------------------------------
add_executable(data_submessage_test tests/data_submessage_test.cpp)
target_link_libraries(data_submessage_test moonds_rtps)

# Small-constant variant: RTPSMESSAGE_MAX_SIZE=10 triggers D6/D14 paths.
# RTPSMESSAGE_SUBMESSAGEHEADER_SIZE and RTPSMESSAGE_HEADER_SIZE left at their
# overridable defaults from rtps_common.h (20 and 4 respectively) since the
# "small" behaviour we need here is only the tiny MAX_SIZE for body overflow.
add_library(moonds_rtps_dsm_small STATIC src/cpp/CDRMessageCreator.cpp)
target_compile_definitions(moonds_rtps_dsm_small PUBLIC
    RTPSMESSAGE_MAX_SIZE=10u
    RTPSMESSAGE_HEADER_SIZE=64u
    RTPSMESSAGE_SUBMESSAGEHEADER_SIZE=64u)
add_executable(data_submessage_test_small tests/data_submessage_test_small.cpp)
target_link_libraries(data_submessage_test_small moonds_rtps_dsm_small)

# ---------------------------------------------------------------------------
# Error-code test (unit pcf1f959e16): ERR_CDRMESSAGE_BUFFER_FULL macro
# Tests E1-E6: value==10, thrown as int on overflow, caught by callers.
# ---------------------------------------------------------------------------
add_executable(rtps_error_codes_test tests/rtps_error_codes_test.cpp)
target_link_libraries(rtps_error_codes_test moonds_rtps)
