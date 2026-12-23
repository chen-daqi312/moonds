cmake_minimum_required(VERSION 3.10)
project(moonds CXX)
set(CMAKE_CXX_STANDARD 14)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
if(NOT CMAKE_BUILD_TYPE)
  set(CMAKE_BUILD_TYPE Release)
endif()
add_compile_options(-Wall -Wextra)

add_library(moonds_rtps
  src/rtps/CDRMessage.cpp
  src/rtps/CDRMessageCreator.cpp
  src/rtps/AckNackMsg.cpp
  src/rtps/DataMsg.cpp
  src/rtps/GapMsg.cpp)
target_include_directories(moonds_rtps PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/include)

enable_testing()
foreach(t test_cdr_message_buffer test_acknack_submessage test_data_submessage test_gap_submessage)
  add_executable(${t} tests/${t}.cpp)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# Debug/makefile (the generated Debug configuration) is checked with GNU make.
add_test(NAME test_debug_makefile COMMAND bash ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_debug_makefile.sh)
