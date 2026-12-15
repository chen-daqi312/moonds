#pragma once
// moonds/moonds.hpp — umbrella header
//
// Include this single header to get the full moonds API.
//
// moonds is the C++ implementation of the einsteinOS inter-process
// communication layer, backed by Fast-DDS 2.14.x (DDS RTPS transport).
// It provides API compatibility with Fast-RTPS 1.5.0 (via the deprecated
// fastrtps API in Fast-DDS 2.14.x) so that Apollo Cyber can use it as a
// drop-in replacement, while also exposing the einsteinOS-native
// AgentPipe / AgentMessage / AgentSession concepts.

#include <moonds/AgentMessage.hpp>
#include <moonds/AgentPipe.hpp>
#include <moonds/AgentSession.hpp>
#include <moonds/Channel.hpp>

/// Library version matching Fast-DDS 2.14.x (commit ebca8835)
#define MOONDS_VERSION_MAJOR 0
#define MOONDS_VERSION_MINOR 1
#define MOONDS_VERSION_PATCH 0
#define MOONDS_FASTDDS_REF   "ebca8835ff25"
