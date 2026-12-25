// moonds - ANSI terminal color escape macros.
// Clean-room port of eprosimartps/common/colors.h (reference at 43aeed6f680a).
// Format: ESC '[' params 'm'.  Bold variants: colour-code first, then ";1".
// sizeof: DEF=4 BRIGHT=5 plain-fg=6 bold-fg=8  (matches test_port_headers.cpp asserts)
#pragma once

/** Reset all SGR attributes: ESC[m (3 bytes + NUL = 4). */
#define DEF       "\x1b[m"

/** Bold / bright on: ESC[1m (4 bytes + NUL = 5). */
#define BRIGHT    "\x1b[1m"

/** Foreground colours SGR 31-37 (5 bytes + NUL = 6 each). */
#define RED       "\x1b[31m"
#define GREEN     "\x1b[32m"
#define YELLOW    "\x1b[33m"
#define BLUE      "\x1b[34m"
#define MAGENTA   "\x1b[35m"
#define CYAN      "\x1b[36m"
#define WHITE     "\x1b[37m"

/** Bold foreground colours: colour-code;1 (7 bytes + NUL = 8 each). No bold cyan. */
#define B_RED     "\x1b[31;1m"
#define B_GREEN   "\x1b[32;1m"
#define B_YELLOW  "\x1b[33;1m"
#define B_BLUE    "\x1b[34;1m"
#define B_MAGENTA "\x1b[35;1m"
#define B_WHITE   "\x1b[37;1m"
