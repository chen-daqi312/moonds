cmake_minimum_required(VERSION 3.16)
project(moonds CXX)
set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

add_library(moonds_rtps src/rtps/MessageReceiver.cpp)
target_include_directories(moonds_rtps PUBLIC include)
target_compile_options(moonds_rtps PRIVATE -Wall -Wextra)

enable_testing()
add_executable(message_receiver_test tests/message_receiver_test.cpp)
target_link_libraries(message_receiver_test PRIVATE moonds_rtps)
add_test(NAME message_receiver_test COMMAND message_receiver_test)
