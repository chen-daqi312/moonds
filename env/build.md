# Build environment

## Toolchain (measured 12-08, both pods)
- Ubuntu 20.04; `cmake`, `g++`, `libtinyxml2-dev`, `libssl-dev`, `python3`, `git` from apt.
- **Asio must be 1.21** (`chriskohlhoff/asio`, tag `asio-1-21-0`, passed as `-DAsio_INCLUDE_DIR`): Ubuntu
  20.04's `libasio-dev` is 1.12.2 and Fast-DDS 2.14 needs ≥ 1.13.
- clang: the GPU toolchain's clang is at `/usr/local/corex/bin/clang` (Iluvatar CoreX); `cc`/`gcc` are used first.
- `git clone` through the proxy hangs or fails with "curl 16 Error in the HTTP2 framing layer":
  clone with `-c http.version=HTTP/1.1 --depth 1`, through the proxy first, directly second.

## The reference: Fast-DDS 2.14.x and what it is built against
Installed in `/root/fastdds-trial/install` by [scripts/setup_fastdds.sh](scripts/setup_fastdds.sh):

| repository | version | from |
|---|---|---|
| eProsima/foonathan_memory_vendor | default branch (its CI: v1.3.1) | `fastrtps.repos` |
| eProsima/Fast-CDR | 2.2.x | `fastrtps.repos` |
| eProsima/Fast-DDS | 2.14.x (ebca8835) | — |
| chriskohlhoff/asio | asio-1-21-0 | (Ubuntu's is too old) |
| google/googletest | release-1.11.0 | `.github/workflows/config/fastdds_test.repos` (tests only) |

Environment after install (`/etc/profile.d/fastdds.sh`):
```
export PATH="/root/fastdds-trial/install/bin:$PATH"
export LD_LIBRARY_PATH="/root/fastdds-trial/install/lib:$LD_LIBRARY_PATH"
```

## Building the reference with its tests — its CI's recipe
Read from the reference's own files, as einsteinOS's `ref_recipe.go` reads them: the `.meta` files that
`.github/workflows/reusable-ubuntu-ci.yml`'s test step and the build step before it name, and that build
step's own `cmake_args` (`${{ env.security-cmake-flag }}`, `-DSECURITY=ON` by the input's default).
The 18 arguments, measured 12-09:
```
-DBUILD_DOCUMENTATION=OFF -DCOMPILE_EXAMPLES=ON -DFASTDDS_ENFORCE_LOG_INFO=ON -DENABLE_OLD_LOG_MACROS=OFF
-DINSTALL_EXAMPLES=ON -DINTERNAL_DEBUG=ON -DNO_TLS=OFF -DSHM_TRANSPORT_DEFAULT=ON -DSTRICT_REALTIME=OFF
-DMEMORYCHECK_COMMAND_OPTIONS="-q --tool=memcheck --leak-check=yes --show-reachable=yes --num-callers=50 --log-fd=2 --error-exitcode=1"
-DMEMORYCHECK_SUPPRESSIONS_FILE=../../src/fastrtps/valgrind.supp
-DEPROSIMA_BUILD_TESTS=ON -DFASTDDS_PIM_API_TESTS=ON -DPERFORMANCE_TESTS=ON -DPROFILING_TESTS=OFF
-DCOMPILE_TOOLS=ON -DSYSTEM_TESTS=ON -DSECURITY=ON
```
Its CI runs the tests with `ctest --repeat until-pass:3 --timeout 300 --label-exclude xfail`.
`cmake_args_default` (`-Werror -Wall …`, the warnings its CI's compiler is held to) is not taken.

Notes:
- With `-DSYSTEM_TESTS=ON` and no docker, configure fails ("Docker not found") unless
  `-DDOCKER_EXECUTABLE=/bin/false` is given: the docker tests then register and fail here.
- Test names exist only after the build: `gtest_discover_tests` registers `<target>_NOT_BUILT` until then
  (181 tests before the build; `BlackboxTests_DDS_PIM` alone is 2492 cases after it, with `-DSECURITY=ON`).
- Building 4 targets (`BlackboxTests_DDS_PIM BlackboxTests_RTPS ThroughputTest LatencyTest`) took 92 s on a pod.
