// Port of internal/util/util.go (non-template parts).
#include "moonds/util/util.h"

#include <cstdarg>
#include <cstdio>

namespace moonds {
namespace util {

CutResult Cut(const std::string& s, char sep) {
  size_t i = s.find(sep);
  if (i == std::string::npos) return {s, "", false};
  return {s.substr(0, i), s.substr(i + 1), true};
}

std::vector<std::string> SplitComma(const std::string& s) {
  std::vector<std::string> out;
  size_t start = 0;
  for (;;) {
    size_t i = s.find(',', start);
    if (i == std::string::npos) {
      out.push_back(s.substr(start));
      return out;
    }
    out.push_back(s.substr(start, i - start));
    start = i + 1;
  }
}

JSONInfo FieldJSONInfo(const StructField& f) {
  if (!f.Exported) return JSONInfo{true, "", std::nullopt};
  if (!f.Tag) return JSONInfo{false, f.Name, std::nullopt};
  CutResult r = Cut(*f.Tag, ',');
  if (r.before == "-" && !r.found) return JSONInfo{true, "", std::nullopt};
  JSONInfo info{false, r.before.empty() ? f.Name : r.before, std::nullopt};
  if (!r.after.empty()) info.Settings = SplitComma(r.after);
  return info;
}

error NewError(std::string msg) {
  return std::make_shared<const ErrorValue>(ErrorValue{std::move(msg), nullptr});
}

void Wrapf(error* errp, const char* format, ...) {
  if (errp == nullptr || *errp == nullptr) return;
  va_list ap;
  va_start(ap, format);
  va_list ap2;
  va_copy(ap2, ap);
  int n = std::vsnprintf(nullptr, 0, format, ap);
  va_end(ap);
  std::string msg;
  if (n > 0) {
    msg.resize(static_cast<size_t>(n) + 1);
    std::vsnprintf(&msg[0], msg.size(), format, ap2);
    msg.resize(static_cast<size_t>(n));
  }
  va_end(ap2);
  *errp = std::make_shared<const ErrorValue>(ErrorValue{std::move(msg), *errp});
}

}  // namespace util
}  // namespace moonds
