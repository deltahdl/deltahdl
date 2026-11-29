#include <gtest/gtest.h>

#include <string>

#include "fixture_preprocessor.h"
#include "helpers_include_test_dir.h"
#include "preprocessor/preprocessor.h"

using namespace delta;

namespace {

bool Holds(const std::string& out, const std::string& text) {
  return out.find(text) != std::string::npos;
}

TEST(MacroStringLiteral, AQuotedPathBuiltFromAnActualIsIncluded) {
  IncludeTestDir tmp;
  tmp.WriteFile("myfile", "int from_home = 3;\n");
  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`define home(filename) `\"filename`\"\n"
                           "`include `home(myfile)\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto out = pp.Preprocess(fid);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(Holds(out, "int from_home = 3;")) << out;
}

}  // namespace
