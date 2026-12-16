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

// genai.GenerateContentConfig (fields the adk port reads).
struct GenerateContentConfig {
  std::string system_instruction;
  float temperature = 0.0f;
  int max_output_tokens = 0;
};

// genai.GroundingMetadata (opaque to the adk port).
struct GroundingMetadata {
  std::vector<std::string> web_search_queries;
};

}  // namespace genai
}  // namespace moonds
