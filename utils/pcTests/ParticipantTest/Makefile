# moonds — build of the ParticipantTest smoke program (GNU make), written for moonds.
# Theory: ParticipantTestBuild.lean [S1]..[S9]. The CMake build (ParticipantTest / ParticipantTestd
# targets in the top-level CMakeLists.txt) follows the same contract.
#
#   make                      -> same as `make all` -> ParticipantTest (both variants)
#   make clean                -> removes objects and dependency files
#
# Variables a caller may override:
#   MOONDS_DIR   root of the moonds tree (default: three levels up)
#   TARGET       platform name used under bin/ (default: <machine>-linux-gcc)
#   OUTDIR       object directory (default: ./output)
#   CXX          compiler (default: g++)

MOONDS_DIR ?= ../../..
TARGET     ?= $(shell uname -m)-linux-gcc
OUTDIR     ?= ./output
CXX        ?= g++
AR         ?= ar

BASEDIR := .
BINDIR  := bin/$(TARGET)

# [S3] One language-standard flag shared by both variants. The reference compiled with -std=c++0x;
# the moonds headers use C++14 (aggregates with member initialisers, loop constexpr), so the common
# flag here is -std=c++14. What the sentence fixes is kept: the debug and release variants use the same one.
PARTICIPANTTEST_STD := -std=c++14
PARTICIPANTTEST_CFLAGS       = -c -Wall -O2 -DNDEBUG $(PARTICIPANTTEST_STD) -I$(MOONDS_DIR)/include -I$(BASEDIR)
PARTICIPANTTEST_CFLAGS_DEBUG = -c -Wall -g -O0 -D__DEBUG $(PARTICIPANTTEST_STD) -I$(MOONDS_DIR)/include -I$(BASEDIR)

# [S1] The debug binary is bin/<target>/ParticipantTestd, the release binary bin/<target>/ParticipantTest.
PARTICIPANTTEST_TARGET_DEBUG = $(BINDIR)/ParticipantTestd
PARTICIPANTTEST_TARGET       = $(BINDIR)/ParticipantTest

# [S2] Each variant links its own RTPS library: debug -> moonds_rtpsd, release -> moonds_rtps.
# The reference added boost_system and boost_thread for its threads; moonds uses std::thread, whose
# runtime library is pthread, so both variants link -lpthread in their place.
PARTICIPANTTEST_LIBS_DEBUG = -L$(BINDIR) -lmoonds_rtpsd -lpthread
PARTICIPANTTEST_LIBS       = -L$(BINDIR) -lmoonds_rtps -lpthread
MOONDS_LIB_DEBUG = $(BINDIR)/libmoonds_rtpsd.a
MOONDS_LIB       = $(BINDIR)/libmoonds_rtps.a

PARTICIPANTTEST_SOURCES = $(BASEDIR)/ParticipantTest.cpp
MOONDS_LIB_SOURCES      = $(wildcard $(MOONDS_DIR)/src/rtps/*.cpp)

# [S4] One object per source per variant, at <outdir>/ParticipantTest/<variant>/<file name>.o.
# The variant is a path component, so a debug and a release object never share a path.
PARTICIPANTTEST_OBJS_DEBUG = $(foreach s,$(PARTICIPANTTEST_SOURCES),$(OUTDIR)/ParticipantTest/debug/$(notdir $(s)).o)
PARTICIPANTTEST_OBJS       = $(foreach s,$(PARTICIPANTTEST_SOURCES),$(OUTDIR)/ParticipantTest/release/$(notdir $(s)).o)
MOONDS_LIB_OBJS_DEBUG = $(foreach s,$(MOONDS_LIB_SOURCES),$(OUTDIR)/ParticipantTest/debug/$(notdir $(s)).o)
MOONDS_LIB_OBJS       = $(foreach s,$(MOONDS_LIB_SOURCES),$(OUTDIR)/ParticipantTest/release/$(notdir $(s)).o)

ALL_OBJS_DEBUG = $(PARTICIPANTTEST_OBJS_DEBUG) $(MOONDS_LIB_OBJS_DEBUG)
ALL_OBJS       = $(PARTICIPANTTEST_OBJS) $(MOONDS_LIB_OBJS)
ALL_DEPS       = $(ALL_OBJS_DEBUG:.o=.d) $(ALL_OBJS:.o=.d)

# [S5] The object directories, sed-escaped ('/' -> '\/'), so they can stand in the replacement of the
# sed command that rewrites the target of each generated dependency rule.
PARTICIPANTTEST_SED_OUTPUT_DIR_DEBUG := $(subst /,\/,$(OUTDIR)/ParticipantTest/debug)
PARTICIPANTTEST_SED_OUTPUT_DIR       := $(subst /,\/,$(OUTDIR)/ParticipantTest/release)

# [S6] Each source directory once (sort | uniq), used as the make search path.
PARTICIPANTTEST_SOURCES_DIRS := $(shell for d in $(dir $(PARTICIPANTTEST_SOURCES) $(MOONDS_LIB_SOURCES)); do echo $$d; done | sort | uniq)
vpath %.cpp $(PARTICIPANTTEST_SOURCES_DIRS)

.PHONY: all ParticipantTest checkParticipantTestDirectories clean

# [S8] `all` names a target this file defines: ParticipantTest (the reference named `Participant`).
all: ParticipantTest

# [S7] The goal depends on the directory check and on both binaries.
ParticipantTest: checkParticipantTestDirectories $(PARTICIPANTTEST_TARGET_DEBUG) $(PARTICIPANTTEST_TARGET)

# [S7] The directory check creates six directories.
checkParticipantTestDirectories:
	@mkdir -p $(OUTDIR)
	@mkdir -p $(OUTDIR)/ParticipantTest
	@mkdir -p $(OUTDIR)/ParticipantTest/debug
	@mkdir -p $(OUTDIR)/ParticipantTest/release
	@mkdir -p bin
	@mkdir -p $(BINDIR)

$(PARTICIPANTTEST_TARGET_DEBUG): $(PARTICIPANTTEST_OBJS_DEBUG) $(MOONDS_LIB_DEBUG) | checkParticipantTestDirectories
	$(CXX) -o $@ $(PARTICIPANTTEST_OBJS_DEBUG) $(PARTICIPANTTEST_LIBS_DEBUG)

$(PARTICIPANTTEST_TARGET): $(PARTICIPANTTEST_OBJS) $(MOONDS_LIB) | checkParticipantTestDirectories
	$(CXX) -o $@ $(PARTICIPANTTEST_OBJS) $(PARTICIPANTTEST_LIBS)

$(MOONDS_LIB_DEBUG): $(MOONDS_LIB_OBJS_DEBUG) | checkParticipantTestDirectories
	$(AR) rcs $@ $^

$(MOONDS_LIB): $(MOONDS_LIB_OBJS) | checkParticipantTestDirectories
	$(AR) rcs $@ $^

# Compile, then write the dependency rule with its target moved into the object directory [S5].
$(OUTDIR)/ParticipantTest/debug/%.cpp.o: %.cpp | checkParticipantTestDirectories
	@$(CXX) $(PARTICIPANTTEST_CFLAGS_DEBUG) -MM $< | sed -e 's/^\([^:]*\)\.o[ :]*/$(PARTICIPANTTEST_SED_OUTPUT_DIR_DEBUG)\/\1.cpp.o : /g' > $(@:.o=.d)
	$(CXX) $(PARTICIPANTTEST_CFLAGS_DEBUG) $< -o $@

$(OUTDIR)/ParticipantTest/release/%.cpp.o: %.cpp | checkParticipantTestDirectories
	@$(CXX) $(PARTICIPANTTEST_CFLAGS) -MM $< | sed -e 's/^\([^:]*\)\.o[ :]*/$(PARTICIPANTTEST_SED_OUTPUT_DIR)\/\1.cpp.o : /g' > $(@:.o=.d)
	$(CXX) $(PARTICIPANTTEST_CFLAGS) $< -o $@

# [S9] clean removes every object and dependency file and nothing else.
clean:
	rm -f $(ALL_OBJS_DEBUG) $(ALL_OBJS) $(ALL_DEPS)

# [S9] Dependency files are read unless the goal is clean.
ifneq ($(MAKECMDGOALS),clean)
-include $(ALL_DEPS)
endif

