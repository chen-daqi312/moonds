// Port of internal/cli/util/oscmd.go, flagset_helpers.go and deploy.go.
#pragma once
#include <algorithm>
#include <cerrno>
#include <cstring>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <ostream>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include <fcntl.h>
#include <poll.h>
#include <sys/wait.h>
#include <unistd.h>

namespace moonds {
namespace cli {

// ANSI escape codes.
inline constexpr const char* Reset = "\033[0m";
inline constexpr const char* Red = "\033[31m";
inline constexpr const char* Green = "\033[32m";
inline constexpr const char* Yellow = "\033[33m";
inline constexpr const char* Blue = "\033[34m";
inline constexpr const char* Magenta = "\033[35m";
inline constexpr const char* Cyan = "\033[36m";
inline constexpr const char* Gray = "\033[37m";
inline constexpr const char* White = "\033[97m";

// A Go `error`: nullopt is nil.
using Error = std::optional<std::string>;
// type Printer func(a ...any): prints one line.
using Printer = std::function<void(const std::string&)>;

// LogStartStop prints "msg : Starting", runs command with a printer that
// prefixes its lines with "msg : ", then prints "Finished successfully" or
// "Finished with error" + "Error: err", and returns the command's error.
inline Error LogStartStop(std::ostream& out, const std::string& msg,
                          const std::function<Error(const Printer&)>& command) {
  out << msg << " : " << Green << "Starting" << Reset << "\n";
  Printer p = [&out, &msg](const std::string& line) { out << msg << " : " << line << "\n"; };
  Error err = command(p);
  if (err) {
    out << msg << " : " << Red << "Finished with error" << Reset << "\n";
    out << "Error: " << *err << "\n";
  } else {
    out << msg << " : " << Green << "Finished successfully" << Reset << "\n";
  }
  return err;
}

// reprintableStream: writes `prefix` in front of every line it forwards. The
// `clean` flag (true for a new stream) means "at the start of a line": the
// prefix goes before the next byte; every '\n' sets it again, so the prefix
// is written again for each following line.
class ReprintableStream {
 public:
  ReprintableStream(std::ostream& stream, std::string prefix) : stream_(stream), prefix_(std::move(prefix)) {}
  bool clean() const noexcept { return clean_; }
  // Write always reports len(p) bytes written; the error is the stream's.
  std::size_t Write(std::string_view p, Error* err = nullptr) {
    for (char c : p) {
      if (clean_) {
        stream_ << prefix_;
        clean_ = false;
      }
      stream_.put(c);
      if (c == '\n') clean_ = true;
    }
    if (err) *err = stream_ ? Error{} : Error{"write failed"};
    return p.size();
  }

 private:
  std::ostream& stream_;
  std::string prefix_;
  bool clean_ = true;
};

// LogCommand runs argv with its stdout and stderr redirected through
// prefixed reprintable streams and returns the Run error: nil on exit 0,
// "exit status N", "signal: N", or the start failure.
inline Error LogCommand(const std::vector<std::string>& argv, std::ostream& out, std::ostream& errOut,
                        const std::string& prefix) {
  if (argv.empty()) return Error{"exec: no command"};
  int po[2], pe[2], px[2];
  if (pipe(po) != 0) return Error{std::strerror(errno)};
  if (pipe(pe) != 0) { close(po[0]); close(po[1]); return Error{std::strerror(errno)}; }
  if (pipe(px) != 0) { close(po[0]); close(po[1]); close(pe[0]); close(pe[1]); return Error{std::strerror(errno)}; }
  fcntl(px[1], F_SETFD, FD_CLOEXEC);  // closes on a successful exec
  pid_t pid = fork();
  if (pid < 0) {
    for (int fd : {po[0], po[1], pe[0], pe[1], px[0], px[1]}) close(fd);
    return Error{std::strerror(errno)};
  }
  if (pid == 0) {
    dup2(po[1], 1);
    dup2(pe[1], 2);
    close(po[0]); close(po[1]); close(pe[0]); close(pe[1]); close(px[0]);
    std::vector<char*> args;
    for (const auto& a : argv) args.push_back(const_cast<char*>(a.c_str()));
    args.push_back(nullptr);
    execvp(args[0], args.data());
    int e = errno;
    ssize_t w = write(px[1], &e, sizeof e);
    (void)w;
    _exit(127);
  }
  close(po[1]); close(pe[1]); close(px[1]);
  // px[1] is close-on-exec: after a successful exec the read below sees EOF;
  // after a failed one it carries errno.
  ReprintableStream so(out, prefix), se(errOut, prefix);
  pollfd fds[2] = {{po[0], POLLIN, 0}, {pe[0], POLLIN, 0}};
  int open = 2;
  char buf[4096];
  while (open > 0) {
    if (poll(fds, 2, -1) < 0) {
      if (errno == EINTR) continue;
      break;
    }
    for (int i = 0; i < 2; ++i) {
      if (fds[i].fd < 0 || !(fds[i].revents & (POLLIN | POLLHUP | POLLERR))) continue;
      ssize_t n = read(fds[i].fd, buf, sizeof buf);
      if (n > 0) {
        (i == 0 ? so : se).Write(std::string_view(buf, static_cast<std::size_t>(n)));
      } else if (n == 0 || errno != EINTR) {
        close(fds[i].fd);
        fds[i].fd = -1;
        --open;
      }
    }
  }
  int status = 0;
  while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
  int execErr = 0;
  ssize_t r = read(px[0], &execErr, sizeof execErr);
  close(px[0]);
  if (r == static_cast<ssize_t>(sizeof execErr))
    return Error{"exec: \"" + argv[0] + "\": " + std::strerror(execErr)};
  if (WIFEXITED(status)) {
    if (WEXITSTATUS(status) == 0) return std::nullopt;
    return Error{"exit status " + std::to_string(WEXITSTATUS(status))};
  }
  if (WIFSIGNALED(status)) return Error{"signal: " + std::to_string(WTERMSIG(status))};
  return Error{"unknown wait status"};
}

// filepath.Ext: the suffix beginning at the final dot in the final element;
// empty if there is no dot.
inline std::string FilepathExt(const std::string& p) {
  for (std::size_t i = p.size(); i > 0; --i) {
    char c = p[i - 1];
    if (c == '/') break;
    if (c == '.') return p.substr(i - 1);
  }
  return std::string();
}

// StripExtension returns p without its extension, which must be `expected`.
struct StripResult {
  std::string path;
  Error err;
};
inline StripResult StripExtension(const std::string& p, const std::string& expected) {
  const std::string ex = FilepathExt(p);
  if (ex.empty()) return {std::string(), Error{"Cannot find extension in '" + p + "'"}};
  if (ex != expected)
    return {std::string(), Error{"Unexpected extension. Found '" + ex + "' instead of '" + expected + "'"}};
  return {p.substr(0, p.size() - ex.size()), std::nullopt};
}

// A minimal flag.FlagSet: bool, string and int flags, an output stream and
// PrintDefaults in Go's format.
class FlagSet {
 public:
  enum class Kind { Bool, String, Int };
  struct Flag {
    std::string name, usage, defValue;
    Kind kind;
  };
  explicit FlagSet(std::string name) : name_(std::move(name)) {}
  void Bool(const std::string& n, bool def, const std::string& usage) { add({n, usage, def ? "true" : "false", Kind::Bool}); }
  void String(const std::string& n, const std::string& def, const std::string& usage) { add({n, usage, def, Kind::String}); }
  void Int(const std::string& n, int def, const std::string& usage) { add({n, usage, std::to_string(def), Kind::Int}); }
  // nullptr means the default (stderr, as Go's).
  void SetOutput(std::ostream* w) { out_ = w; }
  std::ostream* Output() const { return out_; }

  // UnquoteUsage: a back-quoted name in the usage is the value name and the
  // quotes are removed; otherwise the type name ("" for bool).
  static std::pair<std::string, std::string> UnquoteUsage(const Flag& f) {
    std::size_t a = f.usage.find('`');
    if (a != std::string::npos) {
      std::size_t b = f.usage.find('`', a + 1);
      if (b != std::string::npos)
        return {f.usage.substr(a + 1, b - a - 1), f.usage.substr(0, a) + f.usage.substr(a + 1, b - a - 1) + f.usage.substr(b + 1)};
    }
    switch (f.kind) {
      case Kind::Bool: return {"", f.usage};
      case Kind::String: return {"string", f.usage};
      case Kind::Int: return {"int", f.usage};
    }
    return {"value", f.usage};
  }

  void PrintDefaults(std::ostream& fallback) const {
    std::ostream& w = out_ ? *out_ : fallback;
    for (const auto& kv : flags_) {
      const Flag& f = kv.second;
      std::string b = "  -" + f.name;
      auto nu = UnquoteUsage(f);
      if (!nu.first.empty()) b += " " + nu.first;
      b += b.size() <= 4 ? "\t" : "\n    \t";
      std::string usage;
      for (char c : nu.second) usage += c == '\n' ? std::string("\n    \t") : std::string(1, c);
      b += usage;
      const bool zero = (f.kind == Kind::Bool && f.defValue == "false") ||
                        (f.kind == Kind::String && f.defValue.empty()) || (f.kind == Kind::Int && f.defValue == "0");
      if (!zero) b += f.kind == Kind::String ? " (default \"" + f.defValue + "\")" : " (default " + f.defValue + ")";
      w << b << "\n";
    }
  }

 private:
  void add(Flag f) { flags_[f.name] = std::move(f); }  // std::map: sorted by name, as Go
  std::string name_;
  std::map<std::string, Flag> flags_;
  std::ostream* out_ = nullptr;
};

// FormatFlagUsage: redirect the set's output to a buffer, PrintDefaults,
// restore the original output, return the captured text.
inline std::string FormatFlagUsage(FlagSet& fs, std::ostream& fallback) {
  std::ostringstream b;
  std::ostream* old = fs.Output();
  fs.SetOutput(&b);
  fs.PrintDefaults(fallback);
  fs.SetOutput(old);
  return b.str();
}

// A minimal cobra.Command.
struct Command {
  std::string Use, Short;
  std::function<void(Command&, const std::vector<std::string>&, std::ostream&)> Run;
  std::vector<std::shared_ptr<Command>> children;
  void AddCommand(std::shared_ptr<Command> c) { children.push_back(std::move(c)); }
  std::shared_ptr<Command> Find(const std::string& use) const {
    for (const auto& c : children)
      if (c->Use == use) return c;
    return nullptr;
  }
  void Help(std::ostream& out) const {
    out << Short << "\n\nUsage:\n  " << Use << (children.empty() ? "" : " [command]") << "\n";
    if (!children.empty()) {
      out << "\nAvailable Commands:\n";
      for (const auto& c : children) out << "  " << c->Use << "\t" << c->Short << "\n";
    }
  }
};

// DeployCmd: with no args it prints its help.
inline std::shared_ptr<Command> NewDeployCmd() {
  auto c = std::make_shared<Command>();
  c->Use = "deploy";
  c->Short = "Makes deployment to various platforms easy";
  c->Run = [](Command& self, const std::vector<std::string>& args, std::ostream& out) {
    if (args.empty()) self.Help(out);
  };
  return c;
}

// RootCmd with init() having registered DeployCmd on it.
inline Command& RootCmd() {
  static Command root = [] {
    Command r;
    r.Use = "adkgo";
    r.Short = "Agent Development Kit CLI";
    r.AddCommand(NewDeployCmd());  // init(): RootCmd.AddCommand(DeployCmd)
    return r;
  }();
  return root;
}

}  // namespace cli
}  // namespace moonds
