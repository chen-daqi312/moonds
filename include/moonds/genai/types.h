// Carriers for the genai types the agent layer refers to by pointer.
#pragma once

#include <string>
#include <vector>

namespace moonds {
namespace genai {

struct Content {
  std::string role;
  std::vector<std::string> parts;
};

struct SpeechConfig {
  std::string voice;
};

struct AudioTranscriptionConfig {
  std::string tag;
};

}  // namespace genai
}  // namespace moonds
