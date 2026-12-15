# moonds

**einsteinOS inter-process DDS communication layer — C++**

moonds is the C++ implementation of [einsteinOS](https://github.com/gong-sisi2131/einsteinOS)'s
process-to-process communication layer.  DDS is a hard requirement: every message between
agents crosses a typed, QoS-managed DDS topic backed by
[eProsima/Fast-DDS 2.14.x](https://github.com/eProsima/Fast-DDS) (commit `ebca8835`).

## Two things in one repository

| Layer | What it is | Headers | Library |
|---|---|---|---|
| **Fast-RTPS compat** | Fast-DDS 2.14.x built for the target platform | `include/fastrtps/` | `lib/libfastrtps.so` |
| **einsteinOS IPC** | C++ port of `AgentPipe` / `AgentMessage` / `AgentSession` | `include/moonds/` | `lib/libmoonds.so` |

The Fast-RTPS compat layer is what Apollo Cyber links against.  The einsteinOS IPC layer is what
einsteinOS agents use directly.

## Completion standard

Apollo Cyber's own test suite (`//cyber/...`) with Apollo's own Fast-RTPS 1.5.0 passes
**81 of 83** tests (baseline measured 2026-12-15 on pod `091c4f44`).  moonds is accepted when
those same 81 tests pass with moonds installed in place of Fast-RTPS 1.5.0.

The 2 failing tests (`shm_transceiver_test`, `shm_dispatcher_test`) are Cyber's own shared-memory
transport tests and do not go through RTPS at all; they fail with Apollo's own library too.

Acceptance is run by the einsteinOS kernel at Fast-DDS's last commit via
`env/acceptance/eProsima__Fast-DDS.sh`.

## Build

### Requirements

| Tool | Min version | Note |
|---|---|---|
| cmake | 3.10 | matches Ubuntu 18.04 Apollo dev image |
| g++ | 7.3 | Ubuntu 18.04 image provides this |
| make | any | |
| Internet (or proxy) | — | superbuild downloads ~80 MB total |

cmake ≥ 3.21 is downloaded automatically as the first build step (Fast-DDS 2.14.x requires it;
the outer project requires only 3.10).

### Quick start (pod / Ubuntu 20.04)

```bash
# Fast path: Fast-DDS already installed at /root/fastdds-trial/install
# moonds superbuild reuses that installation and just adds the moonds IPC headers.
mkdir -p build && cd build
cmake .. -DCMAKE_INSTALL_PREFIX=/opt/moonds
make -j$(nproc) && make install
```

### Acceptance build (inside Apollo 18.04 container)

The kernel runs this automatically.  Manually:

```bash
bash env/scripts/cyber_baseline.sh accept-src /path/to/moonds
# or the full acceptance entry point:
bash env/acceptance/eProsima__Fast-DDS.sh /path/to/moonds/build
```

The script:
1. Copies moonds source into the Apollo 18.04 container
2. Runs `cmake /opt/accept-src && make -j$(nproc) && make install` inside the container
3. Rebuilds Apollo Cyber against the new install
4. Runs `//cyber/...` and compares results against the baseline

## Fast-DDS dependency versions

| Package | Version / commit | From |
|---|---|---|
| eProsima/foonathan_memory_vendor | master (347cb675) | `fastrtps.repos` |
| eProsima/Fast-CDR | 2.2.x | `fastrtps.repos` |
| eProsima/Fast-DDS | 2.14.x **ebca8835** | reference commit |
| chriskohlhoff/asio | asio-1-21-0 | Ubuntu 18.04 apt too old |
| cmake binary | 3.21.7 | auto-downloaded (Ubuntu 18.04 ships 3.10) |

## einsteinOS IPC API

```cpp
#include <moonds/moonds.hpp>

// --- AgentMessage (typed DDS sample) ---
auto msg = moonds::make_message(/*from=*/42, /*to=*/0,
                                 "result", "{\"value\":1}");

// --- AgentPipe (DDS-backed channel with an integer ID) ---
int64_t pid = moonds::create_pipe();          // creates DDS topic
moonds::pipe_write(pid, msg);
moonds::AgentMessage out;
moonds::pipe_read(pid, out, 1000 /*ms timeout*/);
moonds::pipe_close(pid);

// --- Named pipe / RAII ---
moonds::AgentPipe pipe("my_topic");
pipe.write(msg);
moonds::AgentMessage reply;
pipe.read(reply, 500);

// --- Generic typed channel ---
moonds::Channel<float> sensor_ch("sensor_frames");
sensor_ch.write(3.14f);
float v = 0.f;
sensor_ch.read(v, 500);

// --- AgentSession (DDS participant lifecycle) ---
auto& table = moonds::SessionTable::instance();
auto session = table.create("sess-001", getpid(), "conv-123", "claude-sonnet");
session->touch(500 /*tokens*/);
table.remove("sess-001");
```

## Feature status

See [issues.md](issues.md) for the product manager's feature table with implementation status
and the mapping to einsteinOS Go source and Fast-DDS 2.14.x.

## Environment

See `env/` for the hardware, build environment, baseline, and acceptance test documentation
measured on the two-pod machine (128 CPUs, 8 × Iluvatar BI-V100).
