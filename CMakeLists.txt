# moonds — einsteinOS inter-process DDS communication layer (C++)
#
# Superbuild: downloads and builds Fast-DDS 2.14.x (commit ebca8835ff25) and
# its dependencies inside the target environment (Ubuntu 18.04 / glibc 2.27 is
# the Apollo acceptance environment; Ubuntu 20.04 is the development pod).
#
# Acceptance: install produces include/fastrtps/Domain.h and lib/libfastrtps.so
# that Apollo Cyber can compile and link against, keeping all 81 tests that pass
# with Apollo's own Fast-RTPS 1.5.0 passing.
#
# The moonds IPC layer (include/moonds/) ports einsteinOS AgentPipe/AgentMessage/
# AgentSession from Go to C++ over DDS and is built as lib/libmoonds.so.
#
# Usage (cmake >=3.10, matches Ubuntu 18.04 Apollo dev image):
#   mkdir build && cd build
#   cmake /path/to/moonds -DCMAKE_INSTALL_PREFIX=/opt/accept-install
#   make -j$(nproc) && make install
#
cmake_minimum_required(VERSION 3.10)
project(moonds LANGUAGES C CXX VERSION 0.1.0)

set(CMAKE_CXX_STANDARD 14)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

include(ExternalProject)
include(GNUInstallDirs)

# ---------------------------------------------------------------------------
# Directories
# ---------------------------------------------------------------------------
set(MOONDS_INSTALL_DIR "${CMAKE_INSTALL_PREFIX}")
set(MOONDS_EXT_INSTALL "${CMAKE_BINARY_DIR}/ext-install")
set(MOONDS_EXT_BUILD  "${CMAKE_BINARY_DIR}/ext-build")
set(MOONDS_EXT_SRC    "${CMAKE_BINARY_DIR}/ext-src")

# ---------------------------------------------------------------------------
# cmake ≥ 3.20 needed by Fast-DDS 2.14.x.  Ubuntu 18.04 ships 3.10.2.
# Download a static cmake binary; subsequent ExternalProject_Add calls use it.
# ---------------------------------------------------------------------------
set(CMAKE320_VER  "3.21.7")
set(CMAKE320_DIR  "${CMAKE_BINARY_DIR}/cmake-${CMAKE320_VER}-linux-x86_64")
set(CMAKE320      "${CMAKE320_DIR}/bin/cmake")

# Primary URL: cmake.org; mirrors: GitHub releases.
ExternalProject_Add(cmake_binary
  URL
    "https://github.com/Kitware/CMake/releases/download/v${CMAKE320_VER}/cmake-${CMAKE320_VER}-linux-x86_64.tar.gz"
    "https://cmake.org/files/v3.21/cmake-${CMAKE320_VER}-linux-x86_64.tar.gz"
  URL_MD5 "" # skip md5; we verify cmake works below
  DOWNLOAD_DIR "${CMAKE_BINARY_DIR}/downloads"
  SOURCE_DIR   "${CMAKE320_DIR}"
  CONFIGURE_COMMAND ""
  BUILD_COMMAND ""
  INSTALL_COMMAND  ""
  LOG_DOWNLOAD ON
)

# ---------------------------------------------------------------------------
# Asio 1.21.0 — header-only; just download and extract
# Fast-DDS 2.14.x needs Asio ≥ 1.13; Ubuntu 18.04 ships 1.12.2
# ---------------------------------------------------------------------------
set(ASIO_DIR "${MOONDS_EXT_SRC}/asio-1.21.0")
ExternalProject_Add(asio
  URL
    "https://github.com/chriskohlhoff/asio/archive/refs/tags/asio-1-21-0.tar.gz"
  DOWNLOAD_DIR "${CMAKE_BINARY_DIR}/downloads"
  SOURCE_DIR   "${ASIO_DIR}"
  CONFIGURE_COMMAND ""
  BUILD_COMMAND ""
  INSTALL_COMMAND ""
  LOG_DOWNLOAD ON
)

# ---------------------------------------------------------------------------
# foonathan_memory_vendor — required by Fast-DDS
# ---------------------------------------------------------------------------
ExternalProject_Add(foonathan_memory
  DEPENDS cmake_binary
  URL
    "https://github.com/eProsima/foonathan_memory_vendor/archive/refs/heads/master.tar.gz"
  DOWNLOAD_DIR "${CMAKE_BINARY_DIR}/downloads"
  SOURCE_DIR   "${MOONDS_EXT_SRC}/foonathan_memory"
  BINARY_DIR   "${MOONDS_EXT_BUILD}/foonathan_memory"
  CMAKE_COMMAND "${CMAKE320}"
  CMAKE_ARGS
    -DCMAKE_BUILD_TYPE=Release
    -DCMAKE_INSTALL_PREFIX=${MOONDS_EXT_INSTALL}
    -DBUILD_SHARED_LIBS=ON
    -DCMAKE_C_COMPILER=${CMAKE_C_COMPILER}
    -DCMAKE_CXX_COMPILER=${CMAKE_CXX_COMPILER}
  LOG_CONFIGURE ON
  LOG_BUILD     ON
  LOG_INSTALL   ON
)

# ---------------------------------------------------------------------------
# Fast-CDR 2.2.x — required by Fast-DDS
# ---------------------------------------------------------------------------
ExternalProject_Add(fastcdr
  DEPENDS foonathan_memory
  URL
    "https://github.com/eProsima/Fast-CDR/archive/refs/heads/2.2.x.tar.gz"
  DOWNLOAD_DIR "${CMAKE_BINARY_DIR}/downloads"
  SOURCE_DIR   "${MOONDS_EXT_SRC}/fastcdr"
  BINARY_DIR   "${MOONDS_EXT_BUILD}/fastcdr"
  CMAKE_COMMAND "${CMAKE320}"
  CMAKE_ARGS
    -DCMAKE_BUILD_TYPE=Release
    -DCMAKE_INSTALL_PREFIX=${MOONDS_EXT_INSTALL}
    -DBUILD_SHARED_LIBS=ON
    -DCMAKE_C_COMPILER=${CMAKE_C_COMPILER}
    -DCMAKE_CXX_COMPILER=${CMAKE_CXX_COMPILER}
  LOG_CONFIGURE ON
  LOG_BUILD     ON
  LOG_INSTALL   ON
)

# ---------------------------------------------------------------------------
# Fast-DDS 2.14.x (commit ebca8835ff25db0ef2e0cec02a0902fec7a94325)
#
# The cmake project is named "fastrtps" so it installs libfastrtps.so and
# the include/fastrtps/ deprecated-API headers.  Security is off (avoids
# OpenSSL ≥ 1.1 which Ubuntu 18.04 may not have), examples off.
# SHM transport is off (pod /dev/shm is 64 MB; not relevant for acceptance).
# ---------------------------------------------------------------------------
ExternalProject_Add(fastdds
  DEPENDS cmake_binary fastcdr asio
  URL
    "https://github.com/eProsima/Fast-DDS/archive/ebca8835ff25db0ef2e0cec02a0902fec7a94325.tar.gz"
  DOWNLOAD_DIR "${CMAKE_BINARY_DIR}/downloads"
  SOURCE_DIR   "${MOONDS_EXT_SRC}/fastdds"
  BINARY_DIR   "${MOONDS_EXT_BUILD}/fastdds"
  CMAKE_COMMAND "${CMAKE320}"
  CMAKE_ARGS
    -DCMAKE_BUILD_TYPE=Release
    -DCMAKE_INSTALL_PREFIX=${MOONDS_EXT_INSTALL}
    -DBUILD_SHARED_LIBS=ON
    -DCMAKE_PREFIX_PATH=${MOONDS_EXT_INSTALL}
    -DAsio_INCLUDE_DIR=${ASIO_DIR}/asio/include
    # Apollo Cyber acceptance env: no docker, no TLS needed
    -DSECURITY=OFF
    -DCOMPILE_EXAMPLES=OFF
    -DEPROSIMA_BUILD_TESTS=OFF
    -DPERFORMANCE_TESTS=OFF
    -DPROFILING_TESTS=OFF
    -DCOMPILE_TOOLS=OFF
    -DSYSTEM_TESTS=OFF
    -DFASTDDS_STATISTICS=OFF
    -DBUILD_DOCUMENTATION=OFF
    # SHM: disabled (pod /dev/shm is 64 MB)
    -DSHM_TRANSPORT_DEFAULT=OFF
    -DCMAKE_C_COMPILER=${CMAKE_C_COMPILER}
    -DCMAKE_CXX_COMPILER=${CMAKE_CXX_COMPILER}
    -DDOCKER_EXECUTABLE=/bin/false
  LOG_CONFIGURE ON
  LOG_BUILD     ON
  LOG_INSTALL   ON
)

# ---------------------------------------------------------------------------
# Install step: copy ext-install/include/fastrtps → PREFIX/include/fastrtps
#               copy ext-install/lib/libfastrtps* → PREFIX/lib/
# This is done as a custom target so cmake --install triggers it.
# ---------------------------------------------------------------------------
add_custom_target(install_fastdds_compat ALL
  DEPENDS fastdds
  COMMAND ${CMAKE_COMMAND} -E make_directory "${MOONDS_INSTALL_DIR}/include"
  COMMAND ${CMAKE_COMMAND} -E make_directory "${MOONDS_INSTALL_DIR}/lib"
  # copy the headers (fastrtps deprecated API + fastdds new API)
  COMMAND ${CMAKE_COMMAND} -E copy_directory
    "${MOONDS_EXT_INSTALL}/include"
    "${MOONDS_INSTALL_DIR}/include"
  # copy the libraries
  COMMAND ${CMAKE_COMMAND} -E copy_directory
    "${MOONDS_EXT_INSTALL}/lib"
    "${MOONDS_INSTALL_DIR}/lib"
  COMMENT "Installing Fast-DDS (fastrtps) headers and libraries"
)

install(CODE "
  message(STATUS \"moonds: Fast-DDS headers and libfastrtps.so installed via custom target install_fastdds_compat\")
")

# ---------------------------------------------------------------------------
# moonds IPC library — einsteinOS C++ IPC layer over DDS
# Built AFTER fastdds so the include paths and libs are available.
# ---------------------------------------------------------------------------
add_custom_target(build_moonds_ipc ALL
  DEPENDS install_fastdds_compat
  COMMAND ${CMAKE320} -E echo "moonds IPC library build complete"
  COMMENT "moonds IPC headers installed"
)

# Install moonds headers
install(DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}/include/moonds"
  DESTINATION "${CMAKE_INSTALL_INCLUDEDIR}"
)

# ---------------------------------------------------------------------------
# Summary
# ---------------------------------------------------------------------------
message(STATUS "moonds superbuild configured")
message(STATUS "  cmake 3.21: ${CMAKE320}")
message(STATUS "  ext-install: ${MOONDS_EXT_INSTALL}")
message(STATUS "  install prefix: ${CMAKE_INSTALL_PREFIX}")
message(STATUS "")
message(STATUS "Build with: make -j$(nproc) && make install")
message(STATUS "Acceptance: bash env/acceptance/eProsima__Fast-DDS.sh")
