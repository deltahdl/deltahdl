#include <gtest/gtest.h>

#include <string>
#include <utility>
#include <vector>

#include "common/options_file_words.h"

using namespace delta;

namespace {

using Placed = std::vector<std::pair<std::string, int>>;

Placed PlacedWords(const std::string& text) {
  Placed placed;
  for (const OptionsFileWord& word : OptionsFileWords(text)) {
    placed.emplace_back(word.text, word.line);
  }
  return placed;
}

TEST(OptionsFileWordsOfAText, AreGivenWithTheLineEachStandsOn) {
  EXPECT_EQ(PlacedWords("-f  a\n\n\tb.sv\n"),
            (Placed{{"-f", 1}, {"a", 1}, {"b.sv", 3}}));
}

TEST(OptionsFileWordsOfAText, EndOnALineWhereAWordStartsWithAHash) {
  EXPECT_EQ(PlacedWords("a#b c #d e\n#f g\nh"),
            (Placed{{"a#b", 1}, {"c", 1}, {"h", 3}}));
}

TEST(OptionsFileWordsOfAText, AreNoneInAnEmptyText) {
  EXPECT_EQ(PlacedWords(""), Placed{});
}

}  // namespace
