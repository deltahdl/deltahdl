#include <gtest/gtest.h>

#include <filesystem>
#include <string>

#include "helpers_envelope_probe.h"
#include "helpers_keyword_probe.h"
#include "helpers_preprocessor_directive_run.h"
#include "helpers_temp_file.h"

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
    SeedFile((dir / rel_path).string(), content);
  }

  std::string TopPath() const { return (dir / "top.sv").string(); }
};

TEST(ProtectPragmaDirectives, AKeywordFromAnIncludedFileSurvivesTheInclude) {
  IncludeTestDir tmp("keyword_from_include");
  tmp.WriteFile("keys.svh", ProbeNames());
  std::string src =
      "`include \"keys.svh\"\n"
      "module m;\n"
      "endmodule\n";

  KeywordProbe probe;
  probe.Read(src, tmp.TopPath());
  EXPECT_FALSE(probe.diag.HasErrors());
  EXPECT_NE(probe.text.find("module m;"), std::string::npos);
  EXPECT_TRUE(probe.ProbeOpens());
}

TEST(ProtectPragmaDirectives, AKeywordReachesIntoTheFileItIncludes) {
  IncludeTestDir tmp("keyword_into_include");
  tmp.WriteFile("keys.svh", "`pragma protect data_keyname=\"probe_name\"\n");
  std::string src =
      "`pragma protect data_keyowner=\"probe-owner\"\n"
      "`include \"keys.svh\"\n";

  KeywordProbe probe;
  probe.Read(src, tmp.TopPath());
  EXPECT_FALSE(probe.diag.HasErrors());
  EXPECT_TRUE(probe.ProbeOpens());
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
  tmp.WriteFile("leaf.svh", ProbeNames());
  tmp.WriteFile("mid.svh", "`include \"leaf.svh\"\n");
  std::string src =
      "`include \"mid.svh\"\n"
      "module m;\n"
      "endmodule\n";

  KeywordProbe probe;
  probe.Read(src, tmp.TopPath());
  EXPECT_FALSE(probe.diag.HasErrors());
  EXPECT_TRUE(probe.ProbeOpens());
}

}  // namespace
