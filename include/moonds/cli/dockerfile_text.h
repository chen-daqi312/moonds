// Port of internal/cli/util/text_helpers.go: CenterString,
// ValidateDockerfileSafe, ValidateShellArgSafe.
#pragma once
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>

namespace moonds {
namespace cli {

// CenterString(s, w): sw = w - len(s), lw = sw/2, rw = sw - lw; returns
// lw spaces + s + rw spaces. Lengths are in bytes, as Go's len. When s is
// already at least w bytes wide it is returned unchanged, so the result is
// max(w, len(s)) bytes long and always contains s.
inline std::string CenterString(const std::string& s, std::size_t w) {
  if (s.size() >= w) return s;
  const std::size_t sw = w - s.size(), lw = sw / 2, rw = sw - lw;
  return std::string(lw, ' ') + s + std::string(rw, ' ');
}

namespace detail {
// Length of the well-formed UTF-8 sequence starting at s[i], or 0 if it is not
// one. Matches Go's utf8.ValidString: rejects overlong encodings, surrogates
// (U+D800..U+DFFF), code points above U+10FFFF and truncated sequences.
inline std::size_t Utf8SeqLen(std::string_view s, std::size_t i) noexcept {
  auto at = [&](std::size_t k) { return static_cast<std::uint8_t>(s[k]); };
  const std::uint8_t b = at(i);
  if (b < 0x80) return 1;
  auto cont = [&](std::size_t k, std::uint8_t lo = 0x80, std::uint8_t hi = 0xBF) {
    return k < s.size() && at(k) >= lo && at(k) <= hi;
  };
  if (b >= 0xC2 && b <= 0xDF) return cont(i + 1) ? 2 : 0;
  if (b == 0xE0) return cont(i + 1, 0xA0) && cont(i + 2) ? 3 : 0;
  if ((b >= 0xE1 && b <= 0xEC) || b == 0xEE || b == 0xEF) return cont(i + 1) && cont(i + 2) ? 3 : 0;
  if (b == 0xED) return cont(i + 1, 0x80, 0x9F) && cont(i + 2) ? 3 : 0;
  if (b == 0xF0) return cont(i + 1, 0x90) && cont(i + 2) && cont(i + 3) ? 4 : 0;
  if (b >= 0xF1 && b <= 0xF3) return cont(i + 1) && cont(i + 2) && cont(i + 3) ? 4 : 0;
  if (b == 0xF4) return cont(i + 1, 0x80, 0x8F) && cont(i + 2) && cont(i + 3) ? 4 : 0;
  return 0;  // 0x80..0xC1, 0xF5..0xFF
}
}  // namespace detail

// Whether s is valid UTF-8 (utf8.ValidString).
inline bool ValidUTF8(std::string_view s) noexcept {
  for (std::size_t i = 0; i < s.size();) {
    const std::size_t n = detail::Utf8SeqLen(s, i);
    if (n == 0) return false;
    i += n;
  }
  return true;
}

// ValidateDockerfileSafe rejects '"', '`', '\\', every C0 control byte
// (< 0x20) and invalid UTF-8. An accepted value can be embedded in a JSON
// string unescaped, so an exec-form CMD stays valid JSON (Docker would
// silently fall back to shell form otherwise), and it reaches the container
// byte for byte (invalid UTF-8 would be replaced with U+FFFD). The check is a
// byte loop: the property is about the bytes written.
inline std::optional<std::string> ValidateDockerfileSafe(std::string_view s) {
  for (std::size_t i = 0; i < s.size(); ++i) {
    const auto b = static_cast<std::uint8_t>(s[i]);
    if (b < 0x20) return std::string("value contains a control character, which is not allowed in a Dockerfile");
    if (b == '"' || b == '`' || b == '\\')
      return std::string("value contains '") + static_cast<char>(b) + "', which is not allowed in a Dockerfile";
  }
  if (!ValidUTF8(s)) return std::string("value is not valid UTF-8");
  return std::nullopt;
}

// Whether byte b is in the shell allowlist: A-Z a-z 0-9 _ . / - , or any
// non-ASCII byte (a component of a multi-byte UTF-8 rune).
constexpr bool ShellSafeByte(std::uint8_t b) noexcept {
  return (b >= 'A' && b <= 'Z') || (b >= 'a' && b <= 'z') || (b >= '0' && b <= '9') || b == '_' ||
         b == '.' || b == '/' || b == '-' || b >= 0x80;
}

// ValidateShellArgSafe: RUN runs as `/bin/sh -c "..."`, so every shell
// metacharacter is live; COPY splits operands on whitespace. Only allowlisted
// bytes are accepted (all other ASCII punctuation and whitespace are
// rejected), and the whole value must be valid UTF-8 or a COPY operand would
// not match the file on disk. Every accepted value is also Dockerfile-safe.
inline std::optional<std::string> ValidateShellArgSafe(std::string_view s) {
  for (std::size_t i = 0; i < s.size(); ++i) {
    const auto b = static_cast<std::uint8_t>(s[i]);
    if (!ShellSafeByte(b)) {
      if (b < 0x20 || b == 0x7F) return std::string("value contains a control character, which is not allowed in a shell argument");
      return std::string("value contains '") + static_cast<char>(b) + "', which is not allowed in a shell argument";
    }
  }
  if (!ValidUTF8(s)) return std::string("value is not valid UTF-8");
  return std::nullopt;
}

}  // namespace cli
}  // namespace moonds
