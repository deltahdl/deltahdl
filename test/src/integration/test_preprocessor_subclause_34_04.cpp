#include <gtest/gtest.h>

#include <filesystem>
#include <fstream>
#include <string>

#include "helpers_envelope_probe.h"
#include "helpers_preprocessor_directive_run.h"

using namespace delta;
namespace fs = std::filesystem;

namespace {

struct IncludeTestDir {
  fs::path dir;

  explicit IncludeTestDir(const std::string& name) {
    dir = fs::temp_directory_path() / ("delta_protect_34_04_" + name);
    fs::create_directories(dir);
  }

  ~IncludeTestDir() { fs::remove_all(dir); }

  void WriteFile(const std::string& rel_path, const std::string& content) {
    std::ofstream ofs(dir / rel_path);
    ofs << content;
  }

  std::string TopPath() const { return (dir / "top.sv").string(); }
};

TEST(ProtectPragmaDirectives, AKeywordFromAnIncludedFileSurvivesTheInclude) {
  IncludeTestDir tmp("keyword_from_include");
  tmp.WriteFile("keys.svh", "`pragma protect data_keyowner=\"acme\"\n");
  std::string src =
      "`include \"keys.svh\"\n"
      "module m;\n"
      "endmodule\n";

  DirectiveRun run(tmp.TopPath(), src);
  EXPECT_FALSE(run.diag.HasErrors());
  EXPECT_FALSE(run.ValueOf("data_keyowner").defaulted);
  EXPECT_EQ(run.ValueOf("data_keyowner").value, "acme");
  EXPECT_NE(run.text.find("module m;"), std::string::npos);
}

TEST(ProtectPragmaDirectives, AKeywordReachesIntoTheFileItIncludes) {
  IncludeTestDir tmp("keyword_into_include");
  tmp.WriteFile("keys.svh", "`pragma protect data_method=\"des-cbc\"\n");
  std::string src =
      "`pragma protect data_keyowner=\"acme\"\n"
      "`include \"keys.svh\"\n";

  DirectiveRun run(tmp.TopPath(), src);
  EXPECT_FALSE(run.diag.HasErrors());
  EXPECT_EQ(run.ValueOf("data_keyowner").value, "acme");
  EXPECT_EQ(run.ValueOf("data_method").value, "des-cbc");
}

TEST(ProtectPragmaDirectives, AnEnvelopeOpenedBeforeAnIncludeClosesInsideIt) {
  IncludeTestDir tmp("envelope_into_include");
  std::string body =
      "  wire w;\n"
      "`pragma protect end\n";
  tmp.WriteFile("body.svh", body);
  std::string src =
      "`pragma protect begin\n"
      "`include \"body.svh\"\n";

  DirectiveRun run(tmp.TopPath(), src);
  EXPECT_FALSE(run.diag.HasErrors());
  EXPECT_EQ(run.Open().encryption, 0U);
}

TEST(ProtectPragmaDirectives, AnEnvelopeOpenedInsideAnIncludeClosesAfterIt) {
  IncludeTestDir tmp("envelope_out_of_include");
  std::string body =
      "`pragma protect begin\n"
      "  wire w;\n";
  tmp.WriteFile("body.svh", body);
  std::string src =
      "`include \"body.svh\"\n"
      "`pragma protect end\n";

  DirectiveRun run(tmp.TopPath(), src);
  EXPECT_FALSE(run.diag.HasErrors());
  EXPECT_EQ(OpenEnvelopesAfter("`include \"body.svh\"\n", {}, tmp.TopPath())
                .encryption,
            1U);
  EXPECT_EQ(run.Open().encryption, 0U);
}

TEST(ProtectPragmaDirectives, AKeywordFromAFileIncludedTwoDeepSurvives) {
  IncludeTestDir tmp("keyword_two_deep");
  tmp.WriteFile("leaf.svh", "`pragma protect data_keyowner=\"acme\"\n");
  tmp.WriteFile("mid.svh", "`include \"leaf.svh\"\n");
  std::string src =
      "`include \"mid.svh\"\n"
      "module m;\n"
      "endmodule\n";

  DirectiveRun run(tmp.TopPath(), src);
  EXPECT_FALSE(run.diag.HasErrors());
  EXPECT_FALSE(run.ValueOf("data_keyowner").defaulted);
  EXPECT_EQ(run.ValueOf("data_keyowner").value, "acme");
}

}  // namespace
