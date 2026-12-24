cmake_minimum_required(VERSION 3.10)

# Refuse in-source builds: ctest always writes Testing/Temporary/{CTestCostData.txt,LastTest.log}
# into the binary directory. If the binary dir is the source dir the kernel-verified tree is
# modified during review, making the review PASS not of the tree the kernel verified.
if("${CMAKE_SOURCE_DIR}" STREQUAL "${CMAKE_BINARY_DIR}")
  message(FATAL_ERROR
    "In-source builds are not allowed. "
    "Run cmake from an out-of-tree directory: cmake -S . -B /path/to/build")
endif()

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

if(BUILD_TESTING)
  add_executable(runner_test tests/runner_test.cc)
  target_link_libraries(runner_test PRIVATE moonds_agent)
  target_compile_options(runner_test PRIVATE -Wall -Wextra)
  add_test(NAME runner_test COMMAND runner_test)
endif()

if(BUILD_TESTING)
  add_executable(agent_tree_runner_test tests/agent_tree_runner_test.cc)
  target_link_libraries(agent_tree_runner_test PRIVATE moonds_agent)
  target_compile_options(agent_tree_runner_test PRIVATE -Wall -Wextra)
  add_test(NAME agent_tree_runner_test COMMAND agent_tree_runner_test)
endif()

# adk port (agent.go, event.go, llm.go, session.go, internal/runner/runner.go)
add_library(moonds_adk src/adk/inmemory_session.cc)
target_include_directories(moonds_adk PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/include)
target_compile_options(moonds_adk PRIVATE -Wall -Wextra -Werror)

if(BUILD_TESTING)
  foreach(t agent event llm session runner)
    add_executable(adk_${t}_test tests/adk/${t}_test.cc)
    target_link_libraries(adk_${t}_test PRIVATE moonds_adk)
    target_compile_options(adk_${t}_test PRIVATE -Wall -Wextra -Werror)
    add_test(NAME adk_${t}_test COMMAND adk_${t}_test)
  endforeach()
endif()

# util port (internal/util/util.go)
add_library(moonds_util src/util/util.cc)
target_include_directories(moonds_util PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/include)
target_compile_options(moonds_util PRIVATE -Wall -Wextra -Werror)

# jsonschema port (internal/jsonschema/schema.go, validate.go, resolve.go)
add_library(moonds_jsonschema src/jsonschema/json.cc src/jsonschema/schema.cc
            src/jsonschema/resolve.cc src/jsonschema/validate.cc
            src/jsonschema/annotations.cc src/jsonschema/util.cc
            src/jsonschema/go_value.cc
            src/jsonschema/json_pointer.cc
            src/jsonschema/infer.cc
            )
target_include_directories(moonds_jsonschema PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/include)
target_compile_options(moonds_jsonschema PRIVATE -Wall -Wextra -Werror)
target_link_libraries(moonds_jsonschema PUBLIC moonds_util)

if(BUILD_TESTING)
  add_executable(jsonschema_test tests/jsonschema/jsonschema_test.cc)
  target_link_libraries(jsonschema_test PRIVATE moonds_jsonschema)
  target_compile_options(jsonschema_test PRIVATE -Wall -Wextra -Werror)
  target_compile_definitions(jsonschema_test PRIVATE
    JSONSCHEMA_TESTDATA="${CMAKE_CURRENT_SOURCE_DIR}/tests/jsonschema/unevaluated_properties.json")
  add_test(NAME jsonschema_test COMMAND jsonschema_test)
endif()

# unit u43009f0cab: annotations.go, util.go, json_pointer.go
if(BUILD_TESTING)
  foreach(t annotations util json_pointer)
    add_executable(jsonschema_${t}_test tests/jsonschema/${t}_test.cc)
    target_link_libraries(jsonschema_${t}_test PRIVATE moonds_jsonschema)
    target_compile_options(jsonschema_${t}_test PRIVATE -Wall -Wextra -Werror)
    add_test(NAME jsonschema_${t}_test COMMAND jsonschema_${t}_test)
  endforeach()
endif()

# unit u1044db70e8: resolve.go (SchemaResolution), infer.go (SchemaInference,
# InferenceTestCases)
if(BUILD_TESTING)
  foreach(t resolve infer)
    add_executable(jsonschema_${t}_test tests/jsonschema/${t}_test.cc)
    target_link_libraries(jsonschema_${t}_test PRIVATE moonds_jsonschema)
    target_compile_options(jsonschema_${t}_test PRIVATE -Wall -Wextra -Werror)
    add_test(NAME jsonschema_${t}_test COMMAND jsonschema_${t}_test)
  endforeach()
endif()

# unit u59cd9fe6fa: resolve.go (SchemaReferenceResolution), validate.go
# (SchemaInstanceValidation), schema_test.go (SchemaObjectModelConformance);
# one test group per sentence of each module's semantics.
if(BUILD_TESTING)
  foreach(t reference_resolution instance_validation object_model_conformance)
    add_executable(jsonschema_${t}_test tests/jsonschema/${t}_test.cc)
    target_link_libraries(jsonschema_${t}_test PRIVATE moonds_jsonschema)
    target_compile_options(jsonschema_${t}_test PRIVATE -Wall -Wextra -Werror)
    add_test(NAME jsonschema_${t}_test COMMAND jsonschema_${t}_test)
  endforeach()
endif()

# unit ub30ffd1448: agent.go (AgentInvocationContext), event.go
# (ConversationEvent), session.go (SessionStore), llm.go (LlmModelInterface),
# tool.go (ToolInvocation), internal/runner/runner.go (AgentRunner); one test
# group per sentence of each module's semantics.
set(UB30_TESTS invocation_context conversation_event session_store llm_model tool_invocation agent_runner)
if(BUILD_TESTING)
  foreach(t ${UB30_TESTS})
    add_executable(adk_${t}_test tests/adk/${t}_test.cc)
    target_link_libraries(adk_${t}_test PRIVATE moonds_adk)
    target_compile_options(adk_${t}_test PRIVATE -Wall -Wextra -Werror)
    add_test(NAME adk_${t}_test COMMAND adk_${t}_test)
  endforeach()
endif()

# unit ud372946a0c: validate.go (SchemaValidation); one test group per
# sentence of the module's semantics.
if(BUILD_TESTING)
  add_executable(jsonschema_schema_validation_test tests/jsonschema/schema_validation_test.cc)
  target_link_libraries(jsonschema_schema_validation_test PRIVATE moonds_jsonschema)
  target_compile_options(jsonschema_schema_validation_test PRIVATE -Wall -Wextra -Werror)
  add_test(NAME jsonschema_schema_validation_test COMMAND jsonschema_schema_validation_test)
endif()

# unit u47cf55cfbe: validate.go (SchemaValidation behavior theorems); one named
# group per SCOPE item (Lean theorem) covering prefixItems/items/contains/
# unevaluatedItems, properties/patternProperties/additionalProperties/
# unevaluatedProperties, struct properties, dynamic scope (Frame/findDynamic/push),
# ApplyDefaults/validateDefaults, numPropertiesBounds, mapKeyGuard, defaultsGuard,
# DynRef/dynRefStep, DefaultSite, and resolveDefaults.
if(BUILD_TESTING)
  add_executable(jsonschema_schema_validation_props_test
                 tests/jsonschema/schema_validation_props_test.cc)
  target_link_libraries(jsonschema_schema_validation_props_test PRIVATE moonds_jsonschema)
  target_compile_options(jsonschema_schema_validation_props_test PRIVATE -Wall -Wextra -Werror)
  add_test(NAME jsonschema_schema_validation_props_test
           COMMAND jsonschema_schema_validation_props_test)
endif()

# unit u0fc05e2bc1: internal/util/util.go (theory module StructFieldJsonInfo)
if(BUILD_TESTING)
  add_executable(util_test tests/util/util_test.cc)
  target_link_libraries(util_test PRIVATE moonds_util)
  target_compile_options(util_test PRIVATE -Wall -Wextra -Werror)
  add_test(NAME util_test COMMAND util_test)
endif()
if(BUILD_TESTING)
  foreach(t json_pointer_props annotations_props equality_props)
    add_executable(jsonschema_${t}_test tests/jsonschema/${t}_test.cc)
    target_link_libraries(jsonschema_${t}_test PRIVATE moonds_jsonschema)
    target_compile_options(jsonschema_${t}_test PRIVATE -Wall -Wextra -Werror)
    add_test(NAME jsonschema_${t}_test COMMAND jsonschema_${t}_test)
  endforeach()
endif()

# unit ub41b73b92d: RemoteRefResolution ($ref to loader-supplied documents)
if(BUILD_TESTING)
  add_executable(jsonschema_remote_ref_resolution_test tests/jsonschema/remote_ref_resolution_test.cc)
  target_link_libraries(jsonschema_remote_ref_resolution_test PRIVATE moonds_jsonschema)
  target_compile_options(jsonschema_remote_ref_resolution_test PRIVATE -Wall -Wextra -Werror)
  add_test(NAME jsonschema_remote_ref_resolution_test COMMAND jsonschema_remote_ref_resolution_test)
  add_executable(jsonschema_local_ref_resolution_test tests/jsonschema/local_ref_resolution_test.cc)
  target_link_libraries(jsonschema_local_ref_resolution_test PRIVATE moonds_jsonschema)
  target_compile_options(jsonschema_local_ref_resolution_test PRIVATE -Wall -Wextra -Werror)
  add_test(NAME jsonschema_local_ref_resolution_test COMMAND jsonschema_local_ref_resolution_test)
endif()

# unit u3ce9aa2bb5: JsonSchemaCore (schema.go), TypeSchemaInference (infer.go),
# SchemaReferenceResolution (resolve.go); one test group per sentence of each
# module.
set(U3CE_TESTS type_schema_inference json_schema_core schema_reference_resolution)
if(BUILD_TESTING)
  foreach(t ${U3CE_TESTS})
    add_executable(jsonschema_${t}_test tests/jsonschema/${t}_test.cc)
    target_link_libraries(jsonschema_${t}_test PRIVATE moonds_jsonschema)
    target_compile_options(jsonschema_${t}_test PRIVATE -Wall -Wextra -Werror)
    add_test(NAME jsonschema_${t}_test COMMAND jsonschema_${t}_test)
  endforeach()
endif()

# unit u9354b353b7: additionalProperties.json (AdditionalPropertiesValidation);
# AgentInvocationContext / AgentRunner reuse the ub30ffd1448 tests. One test
# group per sentence of each module's semantics.
if(BUILD_TESTING)
  add_executable(jsonschema_additional_properties_validation_test
                 tests/jsonschema/additional_properties_validation_test.cc)
  target_link_libraries(jsonschema_additional_properties_validation_test PRIVATE moonds_jsonschema)
  target_compile_options(jsonschema_additional_properties_validation_test PRIVATE -Wall -Wextra -Werror)
  add_test(NAME jsonschema_additional_properties_validation_test
           COMMAND jsonschema_additional_properties_validation_test)
endif()

# unit ub06bc4f74e: contains.json (ContainsArrayMatching), default.json
# (DefaultAnnotation); ConversationEvent reuses the ub30ffd1448 test. One test
# group per sentence of each module's semantics.
set(UB06_TESTS contains_array_matching default_annotation)
if(BUILD_TESTING)
  foreach(t ${UB06_TESTS})
    add_executable(jsonschema_${t}_test tests/jsonschema/${t}_test.cc)
    target_link_libraries(jsonschema_${t}_test PRIVATE moonds_jsonschema)
    target_compile_options(jsonschema_${t}_test PRIVATE -Wall -Wextra -Werror)
    add_test(NAME jsonschema_${t}_test COMMAND jsonschema_${t}_test)
  endforeach()
endif()

# unit u89fc1fad63: dynamicRef.json (DynamicRefResolution) and annotations.go
# (EvaluationAnnotations); one Register group per sentence of
# DynamicRefResolution's semantics (20 groups total).
if(BUILD_TESTING)
  add_executable(jsonschema_dynamic_ref_resolution_test
                 tests/jsonschema/dynamic_ref_resolution_test.cc)
  target_link_libraries(jsonschema_dynamic_ref_resolution_test PRIVATE moonds_jsonschema)
  target_compile_options(jsonschema_dynamic_ref_resolution_test PRIVATE -Wall -Wextra -Werror)
  add_test(NAME jsonschema_dynamic_ref_resolution_test
           COMMAND jsonschema_dynamic_ref_resolution_test)
endif()

# unit u29fe748f0c: required.json (RequiredProperties). SessionStore and
# SchemaReferenceResolution reuse the ub30ffd1448 / u3ce9aa2bb5 tests. One test
# group per sentence of each module's semantics.
if(BUILD_TESTING)
  add_executable(jsonschema_required_properties_test tests/jsonschema/required_properties_test.cc)
  target_link_libraries(jsonschema_required_properties_test PRIVATE moonds_jsonschema)
  target_compile_options(jsonschema_required_properties_test PRIVATE -Wall -Wextra -Werror)
  add_test(NAME jsonschema_required_properties_test COMMAND jsonschema_required_properties_test)
endif()

# unit u9e20b02f0e: type.json (TypeKeywordValidation). StructFieldJsonInfo and
# ToolInvocation reuse the u0fc05e2bc1 / ub30ffd1448 tests (util_test,
# adk_tool_invocation_test). One test group per sentence of the semantics.
if(BUILD_TESTING)
  add_executable(jsonschema_type_keyword_validation_test tests/jsonschema/type_keyword_validation_test.cc)
  target_link_libraries(jsonschema_type_keyword_validation_test PRIVATE moonds_jsonschema)
  target_compile_options(jsonschema_type_keyword_validation_test PRIVATE -Wall -Wextra -Werror)
  add_test(NAME jsonschema_type_keyword_validation_test COMMAND jsonschema_type_keyword_validation_test)
endif()

# unit u21db8ae5b0: unevaluatedItems.json (UnevaluatedItemsValidation): every
# theorem gN_tK of the module is a test in unevaluated_items.json, run by name
# from one Register group per sentence of the semantics. TypeSchemaInference
# reuses the u3ce9aa2bb5 test (jsonschema_type_schema_inference_test).
if(BUILD_TESTING)
  add_executable(jsonschema_unevaluated_items_validation_test
                 tests/jsonschema/unevaluated_items_validation_test.cc)
  target_link_libraries(jsonschema_unevaluated_items_validation_test PRIVATE moonds_jsonschema)
  target_compile_options(jsonschema_unevaluated_items_validation_test PRIVATE -Wall -Wextra -Werror)
  target_compile_definitions(jsonschema_unevaluated_items_validation_test PRIVATE
    UNEVALUATED_ITEMS_TESTDATA="${CMAKE_CURRENT_SOURCE_DIR}/tests/jsonschema/unevaluated_items.json")
  add_test(NAME jsonschema_unevaluated_items_validation_test
           COMMAND jsonschema_unevaluated_items_validation_test)
endif()

# unit u6c1ab1148d: A2A remote agent, adka2a executors, agent card skills and
# agent transfer (agent/llm_agent.go, agent/agent_transfer.go,
# agent/remoteagent/v2/*, server/adka2a/*). Header-only; one test per module.
set(U6C1_TESTS llm_agent agent_transfer a2a_client_provider workflow_agents agent_card_skills remote_agent remote_agent_utils a2a_run_processor remote_agent_run adka_executor server_a2a_executor)
if(BUILD_TESTING)
  foreach(t ${U6C1_TESTS})
    add_executable(adk_${t}_test tests/adk/${t}_test.cc)
    target_link_libraries(adk_${t}_test PRIVATE moonds_adk moonds_jsonschema)
    target_compile_options(adk_${t}_test PRIVATE -Wall -Wextra -Werror)
    add_test(NAME adk_${t}_test COMMAND adk_${t}_test)
  endforeach()
endif()

# unit u188f399158: JsonValueEquality (util.go over Go values), UniqueItemsValidation
if(BUILD_TESTING)
  foreach(t go_value_equality)
    add_executable(jsonschema_${t}_test tests/jsonschema/${t}_test.cc)
    target_link_libraries(jsonschema_${t}_test PRIVATE moonds_jsonschema)
    target_compile_options(jsonschema_${t}_test PRIVATE -Wall -Wextra -Werror -Wno-unused-function)
    add_test(NAME jsonschema_${t}_test COMMAND jsonschema_${t}_test)
  endforeach()
endif()
# UniqueItemsValidation: every theorem gN_tK of the module is a test in
# unique_items.json, run by name from one Register group per sentence.
if(BUILD_TESTING)
  add_executable(jsonschema_unique_items_validation_test
                 tests/jsonschema/unique_items_validation_test.cc)
  target_link_libraries(jsonschema_unique_items_validation_test PRIVATE moonds_jsonschema)
  target_compile_options(jsonschema_unique_items_validation_test PRIVATE -Wall -Wextra -Werror -Wno-unused-function)
  target_compile_definitions(jsonschema_unique_items_validation_test PRIVATE
    UNIQUE_ITEMS_TESTDATA="${CMAKE_CURRENT_SOURCE_DIR}/tests/jsonschema/unique_items.json")
  add_test(NAME jsonschema_unique_items_validation_test
           COMMAND jsonschema_unique_items_validation_test)
endif()
# unit uc77548bb9c: runner (runner/runner.go, agent_node.go, run_node.go),
# run config, event model, live session. Header-only; one test per module.
if(BUILD_TESTING)
  set(UC77_TESTS run_config event_model live_session runner_run_node runner_agent_node runner_config runner_new runner_agent_node_body runner_run_node_lifecycle runner_entry runner_entry_ext run_config_behavior event_model_behavior live_session_stream)
  foreach(t ${UC77_TESTS})
    add_executable(adk_${t}_test tests/adk/${t}_test.cc)
    target_link_libraries(adk_${t}_test PRIVATE moonds_adk)
    target_compile_options(adk_${t}_test PRIVATE -Wall -Wextra -Werror)
    add_test(NAME adk_${t}_test COMMAND adk_${t}_test)
  endforeach()
endif()

# unit uf506b4edf5: agent registry (agentregistry/types.go, client.go,
# factory.go, resolve.go), agent/loader.go, agent/agent.go (New, callbacks,
# ICDelta), agent/llmagent/llmagent.go (Config, installTaskTools) and
# internal/configurable/configurable.go. Header-only; one test per module,
# one CHECK group per sentence of the module's semantics.
set(UF50_TESTS)
macro(uf50_test name)
  list(APPEND UF50_TESTS ${name})
  if(BUILD_TESTING)
    add_executable(adk_${name}_test tests/adk/${name}_test.cc)
    target_link_libraries(adk_${name}_test PRIVATE moonds_adk moonds_jsonschema)
    target_compile_options(adk_${name}_test PRIVATE -Wall -Wextra -Werror)
    add_test(NAME adk_${name}_test COMMAND adk_${name}_test)
  endif()
endmacro()
uf50_test(agentregistry_types)
uf50_test(agentregistry_factory)
uf50_test(agentregistry_resolve)
uf50_test(agent_loader)

uf50_test(agent_new)

uf50_test(llmagent_config)

uf50_test(configurable_agent)

uf50_test(agentregistry_client)

# unit u468a200690: agent contexts — internal/adkcontext, agent.go
# (InvocationContext/End), agent/context.go, agent/callback_context.go,
# agent/callback_context_wrapper.go, agent/common_context_delta.go,
# agent/tool_context_wrapper.go, tool.go, internal/toolinternal and the
# finish_task tool. Header-only; one test per module, one CHECK group per
# sentence of the module's semantics.
find_package(Threads REQUIRED)
set(U468_TESTS adk_context agent_invocation_context invocation_context_iface invocation_end common_context_delta
    callback_context callback_context_wrapper tool_context_wrapper tool_context tool_interfaces)
if(BUILD_TESTING)
  foreach(t ${U468_TESTS})
    add_executable(adk_${t}_test tests/adk/${t}_test.cc)
    target_link_libraries(adk_${t}_test PRIVATE moonds_adk Threads::Threads)
    target_compile_options(adk_${t}_test PRIVATE -Wall -Wextra -Werror)
    add_test(NAME adk_${t}_test COMMAND adk_${t}_test)
  endforeach()
endif()

# unit u32558a27b2: the model layer — llm.go (adk.Model, LLMRequest,
# LLMResponse, LLMResponseStream), model/genai.go (GeminiModel), the genai
# client it calls, model/llm.go, model/gemini/gemini.go, model/genai_test.go
# and session/compaction/llm_summarizer.go. Header-only; one test per module.
set(U325_TESTS)
macro(u325_test name)
  list(APPEND U325_TESTS ${name})
  if(BUILD_TESTING)
    add_executable(adk_${name}_test tests/adk/${name}_test.cc)
    target_link_libraries(adk_${name}_test PRIVATE moonds_adk Threads::Threads)
    target_compile_options(adk_${name}_test PRIVATE -Wall -Wextra -Werror)
    add_test(NAME adk_${name}_test COMMAND adk_${name}_test)
  endif()
endmacro()
u325_test(gemini_content_stream)
u325_test(genai_model)
u325_test(llm_request_response)
u325_test(model_llm)
u325_test(model_gemini)
u325_test(llm_summarizer)

# unit uffbe501e05: package version (adk.go), CLI utils (oscmd.go,
# flagset_helpers.go, deploy.go), copyright header check (style_test.go),
# Dockerfile text helpers (text_helpers.go), cross-module integration.
# One test per module.
macro(uffb_test name src)
  if(BUILD_TESTING)
    add_executable(${name} ${src})
    target_include_directories(${name} PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/include)
    target_compile_options(${name} PRIVATE -Wall -Wextra -Werror -Wno-unused-function)
    add_test(NAME ${name} COMMAND ${name})
  endif()
endmacro()
# PackageVersion: const Version = "0.1.0" and its BuildInfo alternative.
uffb_test(adk_version_test tests/adk/version_test.cc)
# CLIUtils: oscmd.go, flagset_helpers.go, deploy.go helpers.
uffb_test(cli_utils_test tests/cli/cli_utils_test.cc)
# CopyrightHeaderCheck: style_test.go license header check.
uffb_test(cli_copyright_check_test tests/cli/copyright_check_test.cc)
# gcc 8 keeps std::filesystem in a separate library; gcc >= 9.1 does not.
if(BUILD_TESTING AND CMAKE_CXX_COMPILER_ID STREQUAL "GNU" AND CMAKE_CXX_COMPILER_VERSION VERSION_LESS 9.1)
  target_link_libraries(cli_copyright_check_test PRIVATE stdc++fs)
endif()
# DockerfileTextHelpers: text_helpers.go.
uffb_test(cli_dockerfile_text_test tests/cli/dockerfile_text_test.cc)
# EinsteinOSIntegration: the modules above used together with moonds_adk.
uffb_test(ref_integration_test tests/adk/ref_integration_test.cc)
if(BUILD_TESTING)
  target_link_libraries(ref_integration_test PRIVATE moonds_adk)
endif()

# unit ubd33b6f60c: json_pointer.go, resolve.go, schema.go (AnchorResolution,
# JsonPointerNavigation, SchemaReferenceResolution); one test group per
# sentence of each module's semantics.
if(BUILD_TESTING)
  foreach(t anchor_resolution json_pointer_navigation schema_reference_sentences)
    add_executable(jsonschema_${t}_test tests/jsonschema/${t}_test.cc)
    target_link_libraries(jsonschema_${t}_test PRIVATE moonds_jsonschema)
    target_compile_options(jsonschema_${t}_test PRIVATE -Wall -Wextra -Werror)
    add_test(NAME jsonschema_${t}_test COMMAND jsonschema_${t}_test)
  endforeach()
endif()

# unit uc7d1330714: RunnerEntryExt (internal/runner/runner.go), PackageVersion
# (adk.go), StructFieldJsonInfo (internal/util/util.go), TypeSchemaInference
# (internal/jsonschema/infer.go), JsonSchemaVendorUpdate (internal/gen_test.go).
# One test per module, one named group per sentence of its semantics.
add_library(moonds_vendor src/cli/vendor_update.cc)
target_include_directories(moonds_vendor PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/include)
target_compile_options(moonds_vendor PRIVATE -Wall -Wextra -Werror)
if(CMAKE_CXX_COMPILER_ID STREQUAL "GNU" AND CMAKE_CXX_COMPILER_VERSION VERSION_LESS 9.1)
  target_link_libraries(moonds_vendor PUBLIC stdc++fs)
endif()
macro(uc7d_test name src)
  if(BUILD_TESTING)
    add_executable(${name} ${src})
    target_link_libraries(${name} PRIVATE ${ARGN})
    target_compile_options(${name} PRIVATE -Wall -Wextra -Werror)
    add_test(NAME ${name} COMMAND ${name})
  endif()
endmacro()
uc7d_test(adk_runner_entry_ext_sentences_test tests/adk/runner_entry_ext_sentences_test.cc moonds_adk)
uc7d_test(adk_package_version_sentences_test tests/adk/package_version_sentences_test.cc moonds_adk)
uc7d_test(util_struct_field_json_info_sentences_test tests/util/struct_field_json_info_sentences_test.cc moonds_util)
uc7d_test(jsonschema_type_schema_inference_sentences_test tests/jsonschema/type_schema_inference_sentences_test.cc moonds_jsonschema)
uc7d_test(cli_json_schema_vendor_update_test tests/cli/json_schema_vendor_update_test.cc moonds_vendor)

# unit u6fdaef6a5b: annotations.go, schema.go, validate.go (JsonSchemaItems,
# JsonSchemaPrefixItems, JsonSchemaMaxContains, JsonSchemaMinContains,
# ContainsArrayMatching). One test per module, one named group per sentence.
set(U6FD_TESTS items_sentences prefix_items_sentences max_contains_sentences min_contains_sentences contains_sentences)
if(BUILD_TESTING)
  foreach(t ${U6FD_TESTS})
    add_executable(jsonschema_${t}_test tests/jsonschema/${t}_test.cc)
    target_link_libraries(jsonschema_${t}_test PRIVATE moonds_jsonschema)
    target_compile_options(jsonschema_${t}_test PRIVATE -Wall -Wextra -Werror)
    add_test(NAME jsonschema_${t}_test COMMAND jsonschema_${t}_test)
  endforeach()
endif()
