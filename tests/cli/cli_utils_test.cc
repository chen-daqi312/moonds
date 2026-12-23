// CLIUtils: ANSI codes, LogStartStop, reprintableStream, LogCommand,
// StripExtension, FormatFlagUsage, DeployCmd.
#include <sstream>
#include <string>
#include "moonds/cli/cli_utils.h"
#include "../adk/check.h"
using namespace moonds::cli;

int main() {
  // ANSI codes.
  CHECK(std::string(Reset) == "\x1B[0m" && std::string(Reset).size() == 4);
  CHECK(std::string(Red) == "\x1B[31m" && std::string(Green) == "\x1B[32m");
  CHECK(std::string(Yellow) == "\x1B[33m" && std::string(Blue) == "\x1B[34m");
  CHECK(std::string(Magenta) == "\x1B[35m" && std::string(Cyan) == "\x1B[36m");
  CHECK(std::string(Gray) == "\x1B[37m" && std::string(White) == "\x1B[97m");

  // LogStartStop success: Starting first, command output, Finished successfully, nil.
  {
    std::ostringstream o;
    int ran = 0;
    Error e = LogStartStop(o, "build", [&](const Printer& p) { ++ran; p("step 1"); return Error{}; });
    CHECK(!e && ran == 1);
    CHECK(o.str() == std::string("build : ") + Green + "Starting" + Reset + "\nbuild : step 1\nbuild : " + Green +
                         "Finished successfully" + Reset + "\n");
  }
  // LogStartStop error: Finished with error + Error: err, and the error is returned.
  {
    std::ostringstream o;
    Error e = LogStartStop(o, "push", [](const Printer&) { return Error{"denied"}; });
    CHECK(e && *e == "denied");
    CHECK(o.str() == std::string("push : ") + Green + "Starting" + Reset + "\npush : " + Red + "Finished with error" +
                         Reset + "\nError: denied\n");
  }

  // reprintableStream: new stream is clean; prefix before the first byte and
  // again for each line after '\n'; Write returns len(p).
  {
    std::ostringstream o;
    ReprintableStream s(o, "> ");
    CHECK(s.clean());
    Error err;
    CHECK(s.Write("ab", &err) == 2 && !err);
    CHECK(!s.clean());
    CHECK(s.Write("c\nd\n\ne") == 6);
    CHECK(o.str() == "> abc\n> d\n> \n> e");
    CHECK(s.Write("") == 0);
    CHECK(s.Write("\n") == 1 && s.clean());
  }

  // LogCommand: stdout and stderr through prefixed streams; Run error returned.
  {
    std::ostringstream out, err;
    Error e = LogCommand({"/bin/sh", "-c", "echo one; echo two; echo bad 1>&2"}, out, err, "| ");
    CHECK(!e);
    CHECK(out.str() == "| one\n| two\n");
    CHECK(err.str() == "| bad\n");
  }
  {
    std::ostringstream out, err;
    Error e = LogCommand({"/bin/sh", "-c", "printf partial; exit 3"}, out, err, "| ");
    CHECK(e && *e == "exit status 3");
    CHECK(out.str() == "| partial");
  }
  {
    std::ostringstream out, err;
    Error e = LogCommand({"/nonexistent/moonds-no-such-binary"}, out, err, "| ");
    CHECK(e && e->find("exec: \"/nonexistent/moonds-no-such-binary\"") == 0);
    CHECK(LogCommand({}, out, err, "") == Error{"exec: no command"});
  }

  // StripExtension.
  CHECK(StripExtension("agent", ".go").err == Error{"Cannot find extension in 'agent'"});
  CHECK(StripExtension("dir.v2/agent", ".go").err == Error{"Cannot find extension in 'dir.v2/agent'"});
  CHECK(StripExtension("agent.py", ".go").err == Error{"Unexpected extension. Found '.py' instead of '.go'"});
  {
    auto r = StripExtension("cmd/agent.go", ".go");
    CHECK(!r.err && r.path == "cmd/agent");
    r = StripExtension("a.tar.gz", ".gz");
    CHECK(!r.err && r.path == "a.tar");
  }

  // FormatFlagUsage: output redirected, PrintDefaults captured, output restored.
  {
    FlagSet fs("deploy");
    std::ostringstream orig, fallback;
    fs.SetOutput(&orig);
    fs.String("project", "", "GCP `project` id");
    fs.String("region", "us-central1", "region to deploy to");
    fs.Int("port", 8080, "port");
    fs.Bool("v", false, "verbose");
    fs.Int("n", 0, "count\nsecond line");
    std::string u = FormatFlagUsage(fs, fallback);
    CHECK(u == "  -n int\n    \tcount\n    \tsecond line\n"
               "  -port int\n    \tport (default 8080)\n"
               "  -project project\n    \tGCP project id\n"
               "  -region string\n    \tregion to deploy to (default \"us-central1\")\n"
               "  -v\tverbose\n");
    CHECK(fs.Output() == &orig);
    CHECK(orig.str().empty() && fallback.str().empty());
  }

  // DeployCmd: Use, Short, no args prints help, registered on RootCmd.
  {
    auto d = NewDeployCmd();
    CHECK(d->Use == "deploy");
    CHECK(d->Short == "Makes deployment to various platforms easy");
    std::ostringstream o;
    d->Run(*d, {}, o);
    CHECK(o.str().find("Makes deployment to various platforms easy") == 0);
    CHECK(o.str().find("Usage:\n  deploy") != std::string::npos);
    std::ostringstream o2;
    d->Run(*d, {"cloudrun"}, o2);
    CHECK(o2.str().empty());
    auto reg = RootCmd().Find("deploy");
    CHECK(reg && reg->Short == d->Short);
    std::ostringstream h;
    RootCmd().Help(h);
    CHECK(h.str().find("deploy\tMakes deployment") != std::string::npos);
  }
  CHECK_EXIT("cli_utils_test");
}
