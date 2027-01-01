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
  # the four submessage implementations follow the creator: Data, Heartbeat, AckNack, Gap
  src/rtps/DataMsg.cpp
  src/rtps/HeartbeatMsg.cpp
  src/rtps/AckNackMsg.cpp
  src/rtps/GapMsg.cpp
  src/rtps/MessageReceiver.cpp
  src/rtps/Participant.cpp
  src/rtps/DomainParticipant.cpp
  src/rtps/Endpoint.cpp
  src/rtps/RTPSWriter.cpp
  src/rtps/RTPSReader.cpp
  src/rtps/StatelessReader.cpp
  src/rtps/ThreadSend.cpp
  src/rtps/ThreadListen.cpp
  src/rtps/ReaderLocator.cpp
  src/rtps/StatelessWriter.cpp
  src/rtps/HistoryCache.cpp)
target_include_directories(moonds_rtps PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/include)

enable_testing()
foreach(t test_cdr_message_buffer test_acknack_submessage test_data_submessage test_gap_submessage test_heartbeat_submessage test_port_headers test_u19c0805d6a_sentences test_ucf599c74c6_data_sentences test_ucf599c74c6_gap_sentences
          test_ub03743258c_heartbeat_sentences
          test_u84ba2789bf_types_sentences test_u84ba2789bf_data_sentences
          test_u16b21b206a_reader_sentences test_u16b21b206a_writer_sentences test_u16b21b206a_heartbeat_sentences
          test_u63167d19aa_acknack_sentences test_u63167d19aa_gap_sentences
          test_u79c2973e99_writer_sentences test_u79c2973e99_reader_sentences test_u79c2973e99_acknack_sentences test_u79c2973e99_data_sentences
          test_u3df8fa3581_gap_sentences test_u3df8fa3581_heartbeat_sentences
          test_p9facbf510a_version
          test_u9efc490542_buffer_sentences test_u9efc490542_types_sentences test_u9efc490542_creator_sentences
          test_u6c21f98c71_receiver_sentences test_u6c21f98c71_creator_contract_sentences
          test_u6c21f98c71_acknack_sentences test_u6c21f98c71_gap_sentences test_u6c21f98c71_heartbeat_sentences
          test_p828a0867bd_port
          test_u912dd08698_buffer_sentences
          test_u912dd08698_acknack_sentences
          test_u912dd08698_data_sentences
          test_u40d97b1eb6_port
          test_ue7253632fe_acknack_theorems test_ue7253632fe_gap_theorems test_ue7253632fe_heartbeat_theorems test_ue7253632fe_receiver_theorems)
  add_executable(${t} tests/${t}.cpp)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# Debug/makefile and Release/makefile (the generated configurations) are checked with GNU make.
add_test(NAME test_debug_makefile COMMAND bash ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_debug_makefile.sh)
add_test(NAME test_release_makefile COMMAND bash ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_debug_makefile.sh Release)
add_test(NAME test_release_equals_debug COMMAND bash ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_release_equals_debug.sh)
add_test(NAME test_ucf599c74c6_debug_makefile COMMAND bash ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_ucf599c74c6_debug_makefile.sh Debug)
add_test(NAME test_ub03743258c_release_makefile COMMAND bash ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_ub03743258c_release_makefile.sh)
add_test(NAME test_u84ba2789bf_makefiles COMMAND bash ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_u84ba2789bf_makefiles.sh)
add_test(NAME test_u3df8fa3581_debug_makefile COMMAND bash ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_u3df8fa3581_debug_makefile.sh)
add_test(NAME test_u912dd08698_debug_makefile COMMAND bash ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_u912dd08698_debug_makefile.sh Debug)
add_test(NAME test_uad49ca4660_release_makefile COMMAND bash ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_uad49ca4660_release_makefile.sh)

# unit uad49ca4660 sentence tests
foreach(t test_uad49ca4660_gap_sentences test_uad49ca4660_heartbeat_sentences test_uad49ca4660_header_encoding_sentences test_uad49ca4660_creator_contract_sentences test_uad49ca4660_receiver_sentences)
  add_executable(${t} tests/${t}.cpp)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit u2ce3915a26: port-definition behaviour test and the creator-contract / receiver sentence tests
foreach(t test_u2ce3915a26_port test_u2ce3915a26_creator_contract_sentences test_u2ce3915a26_receiver_sentences)
  add_executable(${t} tests/${t}.cpp)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit ubbb67b4172: AckNack, Gap, Heartbeat and Data submessage theorem tests
foreach(t test_ubbb67b4172_acknack test_ubbb67b4172_gap test_ubbb67b4172_heartbeat test_ubbb67b4172_data)
  add_executable(${t} tests/${t}.cpp)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit p3288f12ced: Endpoint, RTPSWriter, ReaderLocator and StatelessWriter
add_executable(test_p3288f12ced_port tests/test_p3288f12ced_port.cpp)
target_link_libraries(test_p3288f12ced_port moonds_rtps)
add_test(NAME test_p3288f12ced_port COMMAND test_p3288f12ced_port)

# unit u2af07f54c6: RtpsMessageTypes, RtpsHeaderEncoding, AckNack, Gap, Heartbeat, Data
foreach(t test_u2af07f54c6_types test_u2af07f54c6_header_encoding
          test_u2af07f54c6_acknack test_u2af07f54c6_gap
          test_u2af07f54c6_heartbeat test_u2af07f54c6_data)
  add_executable(${t} tests/${t}.cpp)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit u70b2453c2e: CdrMessage.lean (43), CdrMessageCreator.lean (32), MessageReceiver.lean (44) sentences
foreach(t test_u70b2453c2e_cdr_sentences
          test_u70b2453c2e_creator_sentences
          test_u70b2453c2e_receiver_sentences)
  add_executable(${t} tests/${t}.cpp)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit u829a27061d: HistoryCache (one test per theory section)
foreach(t test_u829a27061d_lifecycle test_u829a27061d_seq_num_proj test_u829a27061d_add_change
          test_u829a27061d_get_change test_u829a27061d_update_min_max test_u829a27061d_remove_by_seqnum
          test_u829a27061d_remove_by_change test_u829a27061d_round_trip)
  add_executable(${t} tests/${t}.cpp)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit p03745736ad: writer-side port rows (Endpoint, RTPSWriter, WriterParams, ReaderLocator,
# StatelessWriter, version macros, Endianness_t)
add_executable(test_p03745736ad_port tests/test_p03745736ad_port.cpp)
target_link_libraries(test_p03745736ad_port moonds_rtps)
add_test(NAME test_p03745736ad_port COMMAND test_p03745736ad_port)

# unit u0b0549cb82: HistoryCache (25), MessageReceiver (44), DebugBuildMakefile (58),
# ReleaseBuildMakefile (58) sentences
foreach(t test_u0b0549cb82_history_cache_sentences test_u0b0549cb82_message_receiver_sentences)
  add_executable(${t} tests/${t}.cpp)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit ub0f13bf4f2: CdrMessage, CdrMessageCreator and DataSubmessageSerialization theorem tests
foreach(t test_ub0f13bf4f2_cdr_message test_ub0f13bf4f2_cdr_message_creator test_ub0f13bf4f2_data_serialization test_ub0f13bf4f2_data_sentences)
  add_executable(${t} tests/${t}.cpp)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()
add_test(NAME test_u0b0549cb82_debug_makefile_sentences
  COMMAND bash ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_u0b0549cb82_debug_makefile_sentences.sh Debug)
add_test(NAME test_u0b0549cb82_release_makefile_sentences
  COMMAND bash ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_u0b0549cb82_release_makefile_sentences.sh Release)

# unit uf25acd142f: HistoryCache, ReaderLocator and StatelessWriter definition tests
find_package(Threads REQUIRED)
target_link_libraries(moonds_rtps PUBLIC Threads::Threads)
foreach(t test_uf25acd142f_history_cache test_uf25acd142f_reader_locator test_uf25acd142f_stateless_writer)
  add_executable(${t} tests/${t}.cpp tests/uf25acd142f_main.cpp)
  target_include_directories(${t} PRIVATE tests)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit pcc6bc39690: Participant (Endpoint, RTPSWriter and Participant definitions)
add_executable(test_pcc6bc39690_participant tests/test_pcc6bc39690_participant.cpp)
target_link_libraries(test_pcc6bc39690_participant moonds_rtps)
add_test(NAME test_pcc6bc39690_participant COMMAND test_pcc6bc39690_participant)

# unit u2689cc8e8f: CdrMessage, CdrMessageCreatorInterface and CdrMessageCreatorImpl sentence tests
foreach(t test_u2689cc8e8f_cdr_message test_u2689cc8e8f_creator_interface test_u2689cc8e8f_creator_impl
          test_u2689cc8e8f_default_endian test_u2689cc8e8f_data_flags test_u2689cc8e8f_trailing_impls)
  add_executable(${t} tests/${t}.cpp)
  target_link_libraries(${t} moonds_rtps)
  target_compile_definitions(${t} PRIVATE MOONDS_SOURCE_DIR="${CMAKE_CURRENT_SOURCE_DIR}")
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit p3825877c06: port rows for Endpoint, Participant, RTPSWriter, WriterParams, version macros, Endianness_t
add_executable(test_p3825877c06_port tests/test_p3825877c06_port.cpp)
target_link_libraries(test_p3825877c06_port moonds_rtps)
target_include_directories(test_p3825877c06_port PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/tests)
add_test(NAME test_p3825877c06_port COMMAND test_p3825877c06_port)

# unit u0d32789f83: one definition test per port row of HistoryCache, ReaderLocator and StatelessWriter
add_executable(test_u0d32789f83_definitions tests/test_u0d32789f83_definitions.cpp tests/uf25acd142f_main.cpp)
target_include_directories(test_u0d32789f83_definitions PRIVATE tests)
target_link_libraries(test_u0d32789f83_definitions moonds_rtps)
add_test(NAME test_u0d32789f83_definitions COMMAND test_u0d32789f83_definitions)

# unit u0de454cd6f: one test per port row (tests/u0de454cd6f/NN_<definition>.cpp -> test_u0de454cd6f_NN_<definition>)
file(GLOB U0DE454CD6F_TESTS CONFIGURE_DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/tests/u0de454cd6f/*.cpp)
foreach(src ${U0DE454CD6F_TESTS})
  get_filename_component(stem ${src} NAME_WE)
  set(t test_u0de454cd6f_${stem})
  add_executable(${t} ${src})
  target_include_directories(${t} PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/tests)
  target_link_libraries(${t} moonds_rtps)
  target_compile_definitions(${t} PRIVATE MOONDS_SOURCE_DIR="${CMAKE_CURRENT_SOURCE_DIR}")
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# Unit u9281ff1ed4: the ParticipantTest smoke program (utils/pcTests/ParticipantTest), built as a
# program and, without its main, as a library the per-definition tests call into.
find_package(Threads REQUIRED)
add_library(moonds_pctest STATIC utils/pcTests/ParticipantTest/ParticipantTest.cpp)
target_compile_definitions(moonds_pctest PRIVATE MOONDS_PARTICIPANT_TEST_NO_MAIN)
target_include_directories(moonds_pctest PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/utils/pcTests/ParticipantTest)
target_link_libraries(moonds_pctest PUBLIC moonds_rtps Threads::Threads)
add_executable(ParticipantTest utils/pcTests/ParticipantTest/ParticipantTest.cpp)
target_link_libraries(ParticipantTest moonds_rtps Threads::Threads)
add_test(NAME test_u9281ff1ed4_participanttest_main COMMAND ParticipantTest)

# Unit ua53376377d (ParticipantTestBuild.lean): the smoke program in both variants, as the
# ParticipantTest Makefile builds it. [S1] bin/<target>/ParticipantTestd (debug) and
# bin/<target>/ParticipantTest (release); [S2] each linked against its own RTPS library
# (moonds_rtpsd / moonds_rtps) plus the thread runtime; [S3] one shared language standard.
set(MOONDS_TARGET "${CMAKE_SYSTEM_PROCESSOR}-linux-gcc" CACHE STRING "platform directory under bin/")
get_target_property(MOONDS_RTPS_SOURCES moonds_rtps SOURCES)
add_library(moonds_rtpsd STATIC ${MOONDS_RTPS_SOURCES})
target_include_directories(moonds_rtpsd PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/include)
target_compile_options(moonds_rtpsd PRIVATE -g -O0)
target_compile_definitions(moonds_rtpsd PRIVATE __DEBUG)
add_executable(ParticipantTestd utils/pcTests/ParticipantTest/ParticipantTest.cpp)
target_compile_options(ParticipantTestd PRIVATE -g -O0)
target_compile_definitions(ParticipantTestd PRIVATE __DEBUG)
target_link_libraries(ParticipantTestd moonds_rtpsd Threads::Threads)
set_target_properties(ParticipantTest ParticipantTestd PROPERTIES
  RUNTIME_OUTPUT_DIRECTORY ${CMAKE_BINARY_DIR}/bin/${MOONDS_TARGET})
add_test(NAME test_ua53376377d_participanttestd_main COMMAND ParticipantTestd)

# Unit ua53376377d: one test per theory sentence (tests/ua53376377d/NN_<sentence>.sh|.cpp).
file(GLOB UA53376377D_SH CONFIGURE_DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/tests/ua53376377d/[0-9]*.sh)
foreach(src ${UA53376377D_SH})
  get_filename_component(stem ${src} NAME_WE)
  add_test(NAME test_ua53376377d_${stem} COMMAND bash ${src})
  set_tests_properties(test_ua53376377d_${stem} PROPERTIES
    ENVIRONMENT "MOONDS_BIN=${CMAKE_BINARY_DIR}/bin/${MOONDS_TARGET};CXX=${CMAKE_CXX_COMPILER}")
endforeach()
file(GLOB UA53376377D_CPP CONFIGURE_DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/tests/ua53376377d/[0-9]*.cpp)
foreach(src ${UA53376377D_CPP})
  get_filename_component(stem ${src} NAME_WE)
  set(t test_ua53376377d_${stem})
  add_executable(${t} ${src})
  target_include_directories(${t} PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/tests)
  target_link_libraries(${t} moonds_pctest)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# Unit u9281ff1ed4: one test executable per ported definition (tests/test_u9281ff1ed4_*.cpp).
file(GLOB U9281FF1ED4_TESTS ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_u9281ff1ed4_*.cpp)
foreach(src ${U9281FF1ED4_TESTS})
  get_filename_component(t ${src} NAME_WE)
  add_executable(${t} ${src})
  target_link_libraries(${t} moonds_rtps moonds_pctest)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit u9904e0a709: one test per theory module (HistoryCache, HistoryCacheSequenceIndex, ReaderLocator,
# StatelessWriterReaderLocators)
foreach(t test_u9904e0a709_history_cache test_u9904e0a709_history_cache_sequence_index test_u9904e0a709_reader_locator test_u9904e0a709_stateless_writer)
  add_executable(${t} tests/${t}.cpp tests/uf25acd142f_main.cpp)
  target_include_directories(${t} PRIVATE tests)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit u38bc2dadba: documentation facts (tests/u38bc2dadba/NN_<sentence>.cpp -> test_u38bc2dadba_NN_<sentence>)
file(GLOB U38BC2DADBA_TESTS CONFIGURE_DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/tests/u38bc2dadba/*.cpp)
foreach(src ${U38BC2DADBA_TESTS})
  get_filename_component(stem ${src} NAME_WE)
  set(t test_u38bc2dadba_${stem})
  add_executable(${t} ${src})
  target_include_directories(${t} PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/tests)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit p31b375833d: one test per port row (tests/p31b375833d/NN_<definition>.cpp -> test_p31b375833d_NN_<definition>)
file(GLOB P31B375833D_TESTS CONFIGURE_DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/tests/p31b375833d/*.cpp)
foreach(src ${P31B375833D_TESTS})
  get_filename_component(stem ${src} NAME_WE)
  set(t test_p31b375833d_${stem})
  add_executable(${t} ${src})
  target_include_directories(${t} PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/tests)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit uaeab11ae8e: one test per port row (tests/uaeab11ae8e/NN_<definition>.cpp -> test_uaeab11ae8e_NN_<definition>)
file(GLOB UAEAB11AE8E_TESTS CONFIGURE_DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/tests/uaeab11ae8e/*.cpp)
foreach(src ${UAEAB11AE8E_TESTS})
  get_filename_component(stem ${src} NAME_WE)
  set(t test_uaeab11ae8e_${stem})
  add_executable(${t} ${src})
  target_include_directories(${t} PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/tests)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit u8eae1d3b63: one test per port row (tests/u8eae1d3b63/NN_<definition>.cpp -> test_u8eae1d3b63_NN_<definition>)
file(GLOB U8EAE1D3B63_TESTS CONFIGURE_DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/tests/u8eae1d3b63/[0-9]*.cpp)
foreach(src ${U8EAE1D3B63_TESTS})
  get_filename_component(stem ${src} NAME_WE)
  set(t test_u8eae1d3b63_${stem})
  add_executable(${t} ${src})
  target_include_directories(${t} PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/tests)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit u038ed50d19: one test per theory sentence (tests/u038ed50d19/NN_<sentence>.sh -> test_u038ed50d19_NN_<sentence>)
file(GLOB U038ED50D19_TESTS CONFIGURE_DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/tests/u038ed50d19/[0-9]*.sh)
foreach(src ${U038ED50D19_TESTS})
  get_filename_component(stem ${src} NAME_WE)
  add_test(NAME test_u038ed50d19_${stem} COMMAND bash ${src})
endforeach()

# unit u4f6a463312: one test per port row (tests/u4f6a463312/NN_<definition>.cpp -> test_u4f6a463312_NN_<definition>)
file(GLOB U4F6A463312_TESTS CONFIGURE_DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/tests/u4f6a463312/[0-9]*.cpp)
foreach(src ${U4F6A463312_TESTS})
  get_filename_component(stem ${src} NAME_WE)
  set(t test_u4f6a463312_${stem})
  add_executable(${t} ${src})
  target_include_directories(${t} PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/tests)
  target_link_libraries(${t} moonds_rtps)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit u67e296bcc4: one test per theory sentence (tests/u67e296bcc4/NN_<sentence>.cpp -> test_u67e296bcc4_NN_<sentence>)
file(GLOB U67E296BCC4_TESTS CONFIGURE_DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/tests/u67e296bcc4/[0-9]*.cpp)
foreach(src ${U67E296BCC4_TESTS})
  get_filename_component(stem ${src} NAME_WE)
  set(t test_u67e296bcc4_${stem})
  add_executable(${t} ${src})
  target_include_directories(${t} PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/tests)
  target_link_libraries(${t} moonds_rtps)
  target_compile_definitions(${t} PRIVATE MOONDS_SOURCE_DIR="${CMAKE_CURRENT_SOURCE_DIR}")
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit ubf7365a761: one test per theory sentence (tests/ubf7365a761/NN_<sentence>.cpp -> test_ubf7365a761_NN_<sentence>)
file(GLOB UBF7365A761_TESTS CONFIGURE_DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/tests/ubf7365a761/[0-9]*.cpp)
foreach(src ${UBF7365A761_TESTS})
  get_filename_component(stem ${src} NAME_WE)
  set(t test_ubf7365a761_${stem})
  add_executable(${t} ${src})
  target_include_directories(${t} PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/tests)
  target_link_libraries(${t} moonds_rtps)
  target_compile_definitions(${t} PRIVATE MOONDS_SOURCE_DIR="${CMAKE_CURRENT_SOURCE_DIR}")
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# unit u602c2a444a: one test per port definition (HistoryCache, ReaderLocator, StatelessWriter,
# Participant, DomainParticipant, ThreadListen)
add_executable(test_u602c2a444a_definitions tests/test_u602c2a444a_definitions.cpp tests/uf25acd142f_main.cpp)
target_include_directories(test_u602c2a444a_definitions PRIVATE tests)
target_link_libraries(test_u602c2a444a_definitions moonds_rtps)
add_test(NAME test_u602c2a444a_definitions COMMAND test_u602c2a444a_definitions)

# Unit u471fb7840c: one test executable per ported definition (tests/test_u471fb7840c_*.cpp).
file(GLOB U471FB7840C_TESTS CONFIGURE_DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_u471fb7840c_*.cpp)
foreach(src ${U471FB7840C_TESTS})
  get_filename_component(t ${src} NAME_WE)
  add_executable(${t} ${src})
  target_link_libraries(${t} moonds_rtps moonds_pctest)
  add_test(NAME ${t} COMMAND ${t})
endforeach()

# Unit u471fb7840c: one test executable per ported definition (tests/test_u471fb7840c_*.cpp).
file(GLOB U471FB7840C_TESTS CONFIGURE_DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/tests/test_u471fb7840c_*.cpp)
foreach(src ${U471FB7840C_TESTS})
  get_filename_component(t ${src} NAME_WE)
  add_executable(${t} ${src})
  target_link_libraries(${t} moonds_rtps moonds_pctest)
  add_test(NAME ${t} COMMAND ${t})
endforeach()
