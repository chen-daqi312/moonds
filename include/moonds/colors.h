// moonds — ANSI terminal color escape macros.
// Clean-room implementation; behaviour from RTPS reference colors.h.
#pragma once

/** Reset / default formatting. */
#define DEF     "\x1b[0m"

/** Bold / bright attribute (combine with a colour, e.g. BRIGHT RED). */
#define BRIGHT  "\x1b[1m"

/** Foreground red. */
#define RED     "\x1b[0;31m"

/** Foreground green. */
#define GREEN   "\x1b[0;32m"

/** Foreground yellow. */
#define YELLOW  "\x1b[0;33m"

/** Foreground blue. */
#define BLUE    "\x1b[0;34m"

/** Foreground magenta. */
#define MAGENTA "\x1b[0;35m"

/** Foreground cyan. */
#define CYAN    "\x1b[0;36m"

/** Foreground white. */
#define WHITE   "\x1b[0;37m"

/** Bold foreground red. */
#define B_RED     "\x1b[1;31m"

/** Bold foreground green. */
#define B_GREEN   "\x1b[1;32m"

/** Bold foreground yellow. */
#define B_YELLOW  "\x1b[1;33m"

/** Bold foreground blue. */
#define B_BLUE    "\x1b[1;34m"

/** Bold foreground magenta. */
#define B_MAGENTA "\x1b[1;35m"

/** Bold foreground white. */
#define B_WHITE   "\x1b[1;37m"
