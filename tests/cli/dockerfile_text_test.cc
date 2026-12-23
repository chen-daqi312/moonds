// DockerfileTextHelpers: CenterString, ValidateDockerfileSafe, ValidateShellArgSafe.
#include <string>
#include "moonds/cli/dockerfile_text.h"
#include "../adk/check.h"
using namespace moonds::cli;

static bool DS(const std::string& s) { return !ValidateDockerfileSafe(s); }
static bool SS(const std::string& s) { return !ValidateShellArgSafe(s); }

int main() {
  // CenterString: sw = w-len, lw = sw/2, rw = sw-lw.
  CHECK(CenterString("ab", 6) == "  ab  ");
  CHECK(CenterString("ab", 7) == "  ab   ");  // the odd space goes right
  CHECK(CenterString("abc", 4) == "abc ");
  CHECK(CenterString("", 3) == "   ");
  // Length is max(w, len(s)); s is preserved.
  for (std::size_t w = 0; w < 12; ++w) {
    std::string r = CenterString("hello", w);
    CHECK(r.size() == (w > 5 ? w : 5));
    CHECK(r.find("hello") != std::string::npos);
  }
  CHECK(CenterString("toolong", 3) == "toolong");

  // ValidateDockerfileSafe: '"', '`', '\\' rejected.
  CHECK(!DS("a\"b"));
  CHECK(!DS("a`b"));
  CHECK(!DS("a\\b"));
  // Every C0 control byte rejected; 0x20 and above (ASCII) accepted.
  for (int b = 0; b < 0x20; ++b) CHECK(!DS(std::string("x") + static_cast<char>(b)));
  for (int b = 0x20; b < 0x7F; ++b)
    if (b != '"' && b != '`' && b != '\\') CHECK(DS(std::string(1, static_cast<char>(b))));
  // Invalid UTF-8 rejected: stray continuation, truncation, overlong, surrogate, > U+10FFFF.
  CHECK(!DS("\x80"));
  CHECK(!DS("\xC3"));
  CHECK(!DS("\xC0\xAF"));
  CHECK(!DS("\xE0\x80\xAF"));
  CHECK(!DS("\xED\xA0\x80"));
  CHECK(!DS("\xF4\x90\x80\x80"));
  CHECK(!DS("\xFF"));
  // Valid UTF-8 survives unchanged (no U+FFFD substitution needed).
  CHECK(DS("caf\xC3\xA9 \xE4\xB8\xAD\xE6\x96\x87 \xF0\x9F\x90\xB3"));
  CHECK(DS("python main.py --port 8080 $HOME 'x'"));
  // Accepted values embed in exec-form CMD JSON without escaping.
  CHECK(DS("/app/server"));

  // ValidateShellArgSafe: allowlist A-Z a-z 0-9 _ . / -.
  CHECK(SS("ABCxyz019_./-"));
  for (int b = 0; b < 0x80; ++b) {
    char c = static_cast<char>(b);
    bool allowed = (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' ||
                   c == '.' || c == '/' || c == '-';
    CHECK(SS(std::string(1, c)) == allowed);
  }
  // Shell metacharacters and whitespace rejected (COPY splits on whitespace).
  for (const char* m : {";", "|", "&", "$", "`", "(", ")", "<", ">", "*", "?", "'", "\"", "\\", "!", "#", "~", "=", "{", "}", "[", "]"})
    CHECK(!SS(std::string("a") + m));
  CHECK(!SS("a b"));
  CHECK(!SS("a\tb"));
  CHECK(!SS("a\nb"));
  // Non-ASCII allowed when it is valid UTF-8; invalid UTF-8 rejected.
  CHECK(SS("\xE6\x96\x87\xE4\xBB\xB6/data.txt"));
  CHECK(!SS("\xC3"));
  CHECK(!SS("\xED\xB0\x80"));
  CHECK(!SS("\xC1\xBF"));
  // Shell-safe is strictly stronger: every shell-safe value is Dockerfile-safe.
  for (int b = 0; b < 0x100; ++b) {
    std::string s(1, static_cast<char>(b));
    if (SS(s)) CHECK(DS(s));
  }
  CHECK(DS("a b") && !SS("a b"));
  CHECK_EXIT("cli_dockerfile_text_test");
}
