cmake_minimum_required(VERSION 3.10)
project(moonds CXX)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

add_library(moonds_agent src/agent/agent.cc)
target_include_directories(moonds_agent PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/include)
target_compile_options(moonds_agent PRIVATE -Wall -Wextra)

include(CTest)
if(BUILD_TESTING)
  add_executable(agent_runner_test tests/agent_runner_test.cc)
  target_link_libraries(agent_runner_test PRIVATE moonds_agent)
  target_compile_options(agent_runner_test PRIVATE -Wall -Wextra)
  add_test(NAME agent_runner_test COMMAND agent_runner_test)
endif()
