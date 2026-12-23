// An in-process transport playing the Gemini endpoint for the model tests:
// it records every request and answers with a scripted list of chunks.
#pragma once
#include <memory>
#include <string>
#include <utility>
#include <vector>
#include "moonds/genai/client.h"

struct FakeWire {
  std::vector<moonds::genai::HTTPRequest> seen;
  moonds::genai::HTTPResult script;
};

inline std::shared_ptr<moonds::genai::GenerateContentResponse> Chunk(std::string text, std::string finish = "",
                                                                     int ncand = 1) {
  auto r = std::make_shared<moonds::genai::GenerateContentResponse>();
  for (int i = 0; i < ncand; ++i) {
    moonds::genai::Candidate c;
    c.content = std::make_shared<moonds::genai::Content>(moonds::genai::Content{"model", {text + (i ? "#" + std::to_string(i) : "")}});
    c.grounding_metadata = std::make_shared<moonds::genai::GroundingMetadata>();
    c.grounding_metadata->web_search_queries = {"q:" + text};
    c.finish_reason = finish;
    r->candidates.push_back(std::move(c));
  }
  return r;
}

inline moonds::genai::ClientConfig FakeConfig(const std::shared_ptr<FakeWire>& wire, std::string key = "k") {
  moonds::genai::ClientConfig cfg;
  cfg.api_key = std::move(key);
  cfg.http_client = std::make_shared<moonds::genai::HTTPClient>();
  cfg.http_client->transport = [wire](const moonds::genai::HTTPRequest& req) {
    wire->seen.push_back(req);
    return wire->script;
  };
  return cfg;
}
