// moonds — ANSI terminal color escape macros.
// Clean-room implementation; each value is the SGR sequence the reference colors.h emits
// (ESC '[' params 'm', with the bold variants written colour-first as "<colour>;1").
#pragma once

/** Reset: ESC [ m (empty parameter list resets all attributes). */
#define DEF       "\x1b[m"

/** Bold / bright attribute on its own. */
#define BRIGHT    "\x1b[1m"

/** Foreground colours (SGR 31..37). */
#define RED       "\x1b[31m"
#define GREEN     "\x1b[32m"
#define YELLOW    "\x1b[33m"
#define BLUE      "\x1b[34m"
#define MAGENTA   "\x1b[35m"
#define CYAN      "\x1b[36m"
#define WHITE     "\x1b[37m"

/** Bold foreground colours: colour first, then the bold attribute. (No bold cyan.) */
#define B_RED     "\x1b[1;31m"
#define B_GREEN   "\x1b[32;1m"
#define B_YELLOW  "\x1b[33;1m"
#define B_BLUE    "\x1b[34;1m"
#define B_MAGENTA "\x1b[35;1m"
#define B_WHITE   "\x1b[37;1m"
