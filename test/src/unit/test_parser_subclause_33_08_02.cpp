#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <vector>

#include "parser/library_map.h"

using namespace delta;

namespace {

using Files = std::vector<std::string>;

Files MatchedAmong(const Files& files, std::string_view spec,
                   std::string_view base_dir) {
  const std::string kPattern = LibraryMap::ResolveSpec(spec, base_dir);
  Files matched;
  for (const std::string& file : files) {
    if (LibraryMap::PathMatches(kPattern, file)) matched.push_back(file);
  }
  return matched;
}

Files MatchedInTheExample(std::string_view spec, std::string_view base_dir) {
  return MatchedAmong({"/proj/lib1/rtl/a.v", "/proj/lib2/gates/a.v",
                       "/proj/lib1/rtl/b.v", "/proj/lib2/gates/b.v"},
                      spec, base_dir);
}

TEST(FilePathSpecExamples, AreResolvedFromTheProjDirectory) {
  EXPECT_EQ(MatchedInTheExample("/proj/lib*/*/a.v", "/proj"),
            (Files{"/proj/lib1/rtl/a.v", "/proj/lib2/gates/a.v"}));
  EXPECT_EQ(MatchedInTheExample(".../a.v", "/proj"),
            (Files{"/proj/lib1/rtl/a.v", "/proj/lib2/gates/a.v"}));
  EXPECT_EQ(MatchedInTheExample("/proj/.../b.v", "/proj"),
            (Files{"/proj/lib1/rtl/b.v", "/proj/lib2/gates/b.v"}));
  EXPECT_EQ(MatchedInTheExample(".../rtl/*.v", "/proj"),
            (Files{"/proj/lib1/rtl/a.v", "/proj/lib1/rtl/b.v"}));
}

TEST(FilePathSpecExamples, AreResolvedFromTheDirectoryOfOneLibrary) {
  EXPECT_EQ(MatchedInTheExample("../lib2/gates/*.v", "/proj/lib1"),
            (Files{"/proj/lib2/gates/a.v", "/proj/lib2/gates/b.v"}));
  EXPECT_EQ(MatchedInTheExample("./rtl/?.v", "/proj/lib1"),
            (Files{"/proj/lib1/rtl/a.v", "/proj/lib1/rtl/b.v"}));
  EXPECT_EQ(MatchedInTheExample("./rtl/", "/proj/lib1"),
            (Files{"/proj/lib1/rtl/a.v", "/proj/lib1/rtl/b.v"}));
}

TEST(FilePathSpecExamples, TheDirectoryWildcardTakesInNoDirectoryAtAll) {
  EXPECT_EQ(MatchedAmong({"/proj/a.v", "/proj/lib1/a.v", "/proj/lib1/rtl/a.v",
                          "/a.v", "/other/a.v"},
                         ".../a.v", "/proj"),
            (Files{"/proj/a.v", "/proj/lib1/a.v", "/proj/lib1/rtl/a.v"}));
}

}  // namespace
