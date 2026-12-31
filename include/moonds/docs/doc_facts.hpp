// moonds — facts the generated reference documentation states about the library.
// None of the doc site is built into the library; these values let moonds' own
// documentation and version header be checked against what the reference pages show.
#pragma once
#include <string>
#include "moonds/version.h"

namespace moonds {
namespace docs {

/// The project name shown on every documentation page.
constexpr const char* kProjectName = "eProsima RTPS";
/// The project number shown on every documentation page (same as VERSION_STR).
constexpr const char* kProjectNumber = VERSION_STR;

/// "MAJOR.MINOR.RELEA" built from the numeric version macros.
inline std::string versionFromParts() {
    return std::to_string(VERSION_MAJOR) + "." + std::to_string(VERSION_MINOR) + "." +
           std::to_string(VERSION_RELEA);
}

/// A documentation page and the project name / number in its header.
struct PageHeader {
    const char* page;
    const char* projectName;
    const char* projectNumber;
};

/// The pages of the reference doc snapshot; each shows the same project and version.
constexpr PageHeader kPageHeaders[] = {
    {"eprosimartps__version_8h_source.html", kProjectName, kProjectNumber},
    {"group___e_x_c_e_p_t_i_o_n_m_o_d_u_l_e.html", kProjectName, kProjectNumber},
    {"index.html", kProjectName, kProjectNumber},
    {"modules.html", kProjectName, kProjectNumber},
    {"structeprosima_1_1rtps_1_1_g_u_i_d__t-members.html", kProjectName, kProjectNumber},
    {"structeprosima_1_1rtps_1_1_topic_kind__t-members.html", kProjectName, kProjectNumber},
};

}  // namespace docs
}  // namespace moonds
