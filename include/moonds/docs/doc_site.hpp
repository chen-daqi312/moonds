// moonds — behaviour of the doc site's resize script and the sizes its style sheets set.
#pragma once
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace moonds {
namespace docs {

/// Cookie jar as name/value pairs, newest first.
using Jar = std::vector<std::pair<std::string, std::string>>;

/// The cookie namespace used by resize.js.
constexpr const char* kCookieNamespace = "doxygen";

/// readCookie: the value stored under "doxygen_<name>", or "0" when absent.
inline std::string readCookie(const Jar& jar, const std::string& name) {
    const std::string key = std::string(kCookieNamespace) + "_" + name;
    for (const auto& kv : jar)
        if (kv.first == key) return kv.second;
    return "0";
}

/// writeCookie: nothing for an undefined value (null), otherwise store, overriding older values.
inline Jar writeCookie(Jar jar, const std::string& name, const std::string* val) {
    if (val == nullptr) return jar;
    jar.insert(jar.begin(), {std::string(kCookieNamespace) + "_" + name, *val});
    return jar;
}

/// Default cookie expiry: ten years in ms (the source comment says one week, the code sets ten years).
constexpr uint64_t kDefaultExpiryMs = 10ull * 365 * 24 * 60 * 60 * 1000;
constexpr uint64_t kOneWeekMs = 7ull * 24 * 60 * 60 * 1000;

/// Width of the drag handle beside the side navigation (px).
constexpr unsigned kHandleWidth = 6;

/// resizeWidth / restoreWidth: the content margin is the side-nav width plus the handle.
constexpr unsigned contentMargin(unsigned sidenavWidth) { return sidenavWidth + kHandleWidth; }

/// resizeHeight: window height minus header and footer, never below 0.
constexpr unsigned contentHeight(unsigned window, unsigned header, unsigned footer) {
    return window > header + footer ? window - header - footer : 0;
}

/// navtree.css: side-nav width and resize-handle width (px).
constexpr unsigned kSideNavWidth = 300;
constexpr unsigned kCssHandleWidth = 6;

/// tabs.css font sizes (px) of .tabs, .tabs2, .tabs3.
constexpr unsigned kTabFont[3] = {13, 10, 9};

/// search.css: box width, field width, field margin-left, field padding-left (px).
struct SearchBox { unsigned box, field, marginLeft, paddingLeft; };
constexpr SearchBox kSearchBox{170, 116, 20, 4};

/// Whether the search field, with its margin and padding, fits inside the box.
constexpr bool searchFieldFits(SearchBox s) { return s.field + s.marginLeft + s.paddingLeft <= s.box; }

}  // namespace docs
}  // namespace moonds
