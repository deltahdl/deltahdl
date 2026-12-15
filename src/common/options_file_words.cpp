#include "common/options_file_words.h"

#include <sstream>
#include <string>
#include <vector>

namespace delta {

std::vector<OptionsFileWord> OptionsFileWords(const std::string& text) {
  std::vector<OptionsFileWord> words;
  std::istringstream lines(text);
  std::string line;
  for (int number = 1; std::getline(lines, line); ++number) {
    std::istringstream words_of_line(line);
    std::string word;
    while (words_of_line >> word && !word.starts_with('#')) {
      words.push_back({word, number});
    }
  }
  return words;
}

}  // namespace delta
