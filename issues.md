# moonds — feature table

Product-manager view: each row is an issue to implement in order.
"Reference" links the Go source that is being ported (einsteinOS) or the Fast-DDS
2.14.x file that the feature depends on.

| # | Title | Description | einsteinOS reference | Fast-DDS reference | Priority | Status |
|---|-------|-------------|---------------------|-------------------|----------|--------|
| 1 | CMake superbuild scaffold | `CMakeLists.txt` with `ExternalProject_Add` for cmake 3.21 binary, Asio 1.21, foonathan_memory, Fast-CDR 2.2.x, Fast-DDS 2.14.x (commit ebca8835). Outer project requires cmake ≥ 3.10 (Ubuntu 18.04 Apollo image). | — | `cmake_minimum_required(VERSION 3.20)` in Fast-DDS root CMakeLists.txt | P0 | ✅ scaffolded |
| 2 | foonathan_memory_vendor dep | Download and build as ExternalProject inside target environment. Required before Fast-CDR and Fast-DDS. | — | `eProsima/foonathan_memory_vendor` (fastrtps.repos) | P0 | ✅ in CMakeLists |
| 3 | Fast-CDR 2.2.x dep | Download and build; link against foonathan_memory. | — | `eProsima/Fast-CDR branch 2.2.x` | P0 | ✅ in CMakeLists |
| 4 | Fast-DDS 2.14.x build | Build with SECURITY=OFF (avoids OpenSSL ≥ 1.1 on 18.04), COMPILE_EXAMPLES=OFF, EPROSIMA_BUILD_TESTS=OFF, COMPILE_TOOLS=OFF. Project name `fastrtps` → installs `libfastrtps.so`. | — | `src/cpp/CMakeLists.txt` line 471: `add_library(${PROJECT_NAME} ...)` where PROJECT_NAME=fastrtps | P0 | ✅ in CMakeLists |
| 5 | Install layout | After Fast-DDS install: `include/fastrtps/Domain.h` and `lib/libfastrtps.so*` present at `CMAKE_INSTALL_PREFIX`. Acceptance script verifies these two paths. | — | `install_fastdds_compat` target in `CMakeLists.txt` | P0 | ✅ in CMakeLists |
| 6 | Deprecated fastrtps API | Fast-DDS 2.14.x `src/cpp/fastrtps_deprecated/` compiled into libfastrtps.so: `Domain::createParticipant`, `Domain::createPublisher`, `Domain::createSubscriber`, `Participant`, `Publisher`, `Subscriber`, `TopicDataType`. Apollo Cyber's `cyber/transport/rtps/` and `cyber/service_discovery/` use these. | — | `src/cpp/fastrtps_deprecated/Domain.cpp` `src/cpp/fastrtps_deprecated/participant/` etc. | P0 | ✅ built by Fast-DDS |
| 7 | Apollo Cyber acceptance — DDS tests | 21 of 23 DDS-touching Cyber tests (`//cyber/transport`, `//cyber/service_discovery`) pass. The 2 that fail even with Apollo's own RTPS are `shm_transceiver_test` and `shm_dispatcher_test` (SHM-only, not RTPS). | — | `env/acceptance/eProsima__Fast-DDS.sh` → `cyber_baseline.sh accept-src` → `compare` | P0 | 🔲 to verify |
| 8 | Apollo Cyber acceptance — non-DDS tests | All 60 non-DDS Cyber tests continue to pass (they don't use Fast-RTPS but must compile and link against whatever libfastrtps.so moonds installs). | — | Same acceptance script | P0 | 🔲 to verify |
| 9 | AgentMessage C++ port | `include/moonds/AgentMessage.hpp`: struct with `from int32`, `to int32`, `type string`, `payload string`. Ports `kernel/agent_pipe.go:AgentMessage`. | `kernel/agent_pipe.go` lines 7-14 | — | P1 | ✅ header written |
| 10 | AgentPipe C++ port | `include/moonds/AgentPipe.hpp` + `src/AgentPipe.cpp`: DDS-backed pipe. RAII class + global table (`create_pipe`, `pipe_write`, `pipe_read`, `pipe_close`). Topic name = `"moonds_pipe_<id>"`. Uses `fastrtps::Domain::createPublisher/createSubscriber` from the installed Fast-DDS. | `kernel/agent_pipe.go` lines 20-115 | `include/fastrtps/Domain.h`, `include/fastrtps/publisher/Publisher.h` | P1 | ✅ header written / 🔲 impl |
| 11 | AgentSession C++ port | `include/moonds/AgentSession.hpp` + `src/AgentSession.cpp`: session table backed by DDS participant. `touch()` updates `last_active`. Global `SessionTable::instance()`. | `kernel/agent_session.go` | `include/fastrtps/participant/Participant.h` | P1 | ✅ header written / 🔲 impl |
| 12 | Channel<T> generic template | `include/moonds/Channel.hpp`: header-only typed DDS topic wrapper. `write(T)` / `read(T, timeout_ms)`. Uses `ChannelQoS` for RELIABLE/BEST_EFFORT and history depth. | (generalises AgentPipe) | `include/fastrtps/publisher/Publisher.h`, `include/fastrtps/subscriber/Subscriber.h` | P1 | ✅ header written / 🔲 impl |
| 13 | Discovery Server support | `ROS_DISCOVERY_SERVER` environment variable is respected by Fast-DDS when it is set (env-based server-client mode). Acceptance env may use the pod's Discovery Server at `10.233.64.184:11811`. Apollo Cyber does NOT set `ROS_DISCOVERY_SERVER` during the test run (the test notes say not to export it for RTPS tests). Verify Fast-DDS 2.14.x respects this behaviour. | — | `env/network.md`; Fast-DDS docs: `ROS_DISCOVERY_SERVER` env var | P1 | 🔲 to verify |
| 14 | Throughput parity | Between-pod UDP throughput with moonds ≥ 80% of reference Fast-DDS 2.14.x (baseline: 6.5 Gbit/s unpinned, 5.4 Gbit/s cross-NUMA). moonds should achieve the same since it IS Fast-DDS 2.14.x. Verify with `env/scripts/fdds_measure.sh tp-pub/tp-sub`. | — | `env/baseline.md` | P2 | 🔲 to measure |
| 15 | AgentPipe impl — cpp | Implement `src/AgentPipe.cpp`: use `eprosima::fastrtps::Domain` to create a participant, publisher, and subscriber per pipe; use `SampleInfo` and a blocking `Subscriber::readNextData` for `pipe_read`. Listener pattern for `on_message`. | `kernel/agent_pipe.go` lines 50-115 | `src/cpp/fastrtps_deprecated/publisher/Publisher.cpp`, `src/cpp/fastrtps_deprecated/subscriber/Subscriber.cpp` | P1 | 🔲 to implement |
| 16 | AgentSession impl — cpp | Implement `src/AgentSession.cpp`: one `eprosima::fastrtps::Participant` per session. `touch()` increments tokens/turns and updates `last_active`. `SessionTable` stored in a `std::unordered_map` guarded by `std::shared_mutex` (C++17) or `std::mutex` for 18.04/C++14 compat. | `kernel/agent_session.go` lines 32-143 | `include/fastrtps/participant/Participant.h` | P1 | 🔲 to implement |
| 17 | Channel<T> impl | Implement `detail::ChannelBase` in `src/Channel.cpp`: raw byte publisher and subscriber using `eprosima::fastrtps::TopicDataType` with a fixed-size serialisation (memcpy for POD types). QoS from `ChannelQoS` mapped to `fastrtps::PublisherAttributes`/`SubscriberAttributes`. | (new code) | `include/fastrtps/publisher/PublisherHistory.h`, `include/fastrtps/subscriber/SampleInfo.h` | P1 | 🔲 to implement |
| 18 | Build system: moonds IPC lib | Add `src/CMakeLists.txt` that builds `libmoonds.so` from `AgentPipe.cpp`, `AgentSession.cpp`, `Channel.cpp`. Linked against installed libfastrtps.so. Build only after Fast-DDS install step completes. Install to `lib/libmoonds.so` and `include/moonds/`. | — | — | P1 | 🔲 to implement |

## Status legend

| Symbol | Meaning |
|--------|---------|
| ✅ | Done in this PR |
| 🔲 | Planned, not yet implemented |
| ❌ | Blocked |

## Notes for the engineer

- **cmake 3.10 compat**: The outer `CMakeLists.txt` uses only cmake 3.10 features. cmake 3.21 is
  downloaded as the first `ExternalProject_Add` target and used for all sub-builds.

- **Ubuntu 18.04 / glibc 2.27**: moonds must build and produce a library loadable by Ubuntu 18.04's
  glibc 2.27. The acceptance test (`cyber_baseline.sh accept-src`) runs cmake inside the Apollo dev
  image (fakechroot of the Apollo 18.04 image). A library built on the pod (Ubuntu 20.04 / glibc
  2.31) would fail to load in Apollo's tests.

- **Network during build**: The superbuild downloads ~80 MB total (cmake binary + deps). Inside the
  Apollo container, the pod's proxy is available via `ALL_PROXY` / `HTTPS_PROXY`. cmake's
  `ExternalProject_Add` uses libcurl which respects these variables.

- **No `-S`/`-B` flags**: cmake 3.10 doesn't support them as separate arguments. The acceptance
  script does `cd builddir && cmake srcdir` which is the classic form and works with cmake 3.10.

- **Security OFF**: `SECURITY=OFF` in Fast-DDS avoids the OpenSSL ≥ 1.1 requirement. Ubuntu 18.04
  ships OpenSSL 1.1.0, but the build complexity and static-linking risk outweigh the benefit for the
  acceptance test (Apollo Cyber's acceptance env doesn't use TLS).

- **SHM transport OFF**: `SHMT_TRANSPORT_DEFAULT=OFF`. The pod's `/dev/shm` is 64 MB (cannot be
  resized under AppArmor) and Apollo acceptance is UDP-only anyway.

- **einsteinOS commit**: `gong-sisi2131/einsteinOS@ad5cf5ab` (2026-12-08). The Go source ported
  here: `kernel/agent_pipe.go`, `kernel/agent_session.go`. The AgentMessage/AgentPipe/AgentSession
  IPC concepts are preserved; the Go channels and goroutines become DDS listeners and threads.
