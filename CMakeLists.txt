cmake_minimum_required(VERSION 3.16)
project(moonds CXX)
set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

add_library(moonds_rtps
  src/rtps/MessageReceiver.cpp
  src/rtps/CDRMessageCreator.cpp
  src/rtps/submessages/AckNackMsg.cpp
  src/rtps/submessages/DataMsg.cpp
  src/rtps/submessages/GapMsg.cpp
  src/rtps/submessages/HeartbeatMsg.cpp)
target_include_directories(moonds_rtps PUBLIC include)
target_compile_options(moonds_rtps PRIVATE -Wall -Wextra)

enable_testing()
add_executable(message_receiver_test tests/message_receiver_test.cpp)
target_link_libraries(message_receiver_test PRIVATE moonds_rtps)
add_test(NAME message_receiver_test COMMAND message_receiver_test)

add_executable(cdr_message_creator_test tests/cdr_message_creator_test.cpp)
target_link_libraries(cdr_message_creator_test PRIVATE moonds_rtps)
add_test(NAME cdr_message_creator_test COMMAND cdr_message_creator_test)

add_executable(data_submessage_test tests/data_submessage_test.cpp)
target_link_libraries(data_submessage_test PRIVATE moonds_rtps)
add_test(NAME data_submessage_test COMMAND data_submessage_test)

add_executable(gap_heartbeat_submessage_test tests/gap_heartbeat_submessage_test.cpp)
target_link_libraries(gap_heartbeat_submessage_test PRIVATE moonds_rtps)
add_test(NAME gap_heartbeat_submessage_test COMMAND gap_heartbeat_submessage_test)

add_executable(acknack_submessage_test tests/acknack_submessage_test.cpp)
target_link_libraries(acknack_submessage_test PRIVATE moonds_rtps)
add_test(NAME acknack_submessage_test COMMAND acknack_submessage_test)

add_executable(pc_message_creator_test
  utils/pcTests/MessageCreatorTest/MessageCreatorTest.cpp)
target_link_libraries(pc_message_creator_test PRIVATE moonds_rtps)
add_test(NAME pc_message_creator_test COMMAND pc_message_creator_test)
