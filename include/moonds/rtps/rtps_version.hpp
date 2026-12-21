// moonds — RTPS implementation version.
// Mirrors include/eprosimartps/eprosimartps_version.h from the eProsima reference
// (Fast-RTPS 1.5.x, commit 0983523d4ebe):
//   VERSION_MAJOR, VERSION_MINOR, VERSION_RELEA, VERSION_STR (all macros).
// Apollo Cyber's build expects these four macros; moonds exposes them so that
// downstream code that includes this header compiles unchanged.
#pragma once

#define VERSION_MAJOR 1
#define VERSION_MINOR 5
#define VERSION_RELEA 0
#define VERSION_STR "1.5.0"

