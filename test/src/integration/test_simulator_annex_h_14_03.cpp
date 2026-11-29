#include <gtest/gtest.h>

#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using namespace delta;

namespace {

TEST(SvdpiSrcIncludeFile, TheFileDefinesTheTwoMacrosAndItsGuardOnly) {
  std::filesystem::path root(__FILE__);
  for (int level = 0; level < 4; ++level) root = root.parent_path();
  std::ifstream file(root / "src" / "simulator" / "svdpi_src.h");
  ASSERT_TRUE(file.is_open());
  std::vector<std::string> defined;
  std::string line;
  while (std::getline(file, line)) {
    std::istringstream words(line);
    std::string word;
    words >> word;
    EXPECT_NE(word, "typedef");
    EXPECT_NE(word, "extern");
    if (word != "#define") continue;
    words >> word;
    defined.push_back(word.substr(0, word.find('(')));
  }
  EXPECT_EQ(defined, (std::vector<std::string>{"INCLUDED_SVDPI_SRC",
                                               "SV_BIT_PACKED_ARRAY",
                                               "SV_LOGIC_PACKED_ARRAY"}));
}

}  // namespace
