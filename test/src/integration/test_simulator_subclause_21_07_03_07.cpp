#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "fixture_diagnosed.h"
#include "fixture_extended_vcd_from_source.h"
#include "fixture_simulator.h"
#include "helpers_reported_error.h"

namespace delta {
namespace {

const char kA5[] = "UDUDDUDU";

class ExtendedVcdGeneralRules : public ExtendedVcdFromSource {
 protected:
  static std::string Bus(const std::string& items, const std::string& calls) {
    return "module dut(input [7:0] n);\n"
           "endmodule\n"
           "module t;\n" +
           items +
           "  logic [7:0] d = 8'h00;\n"
           "  integer seen, rfd;\n"
           "  string line;\n"
           "  dut u(d);\n"
           "  initial begin\n" +
           calls +
           "  end\n"
           "endmodule\n";
  }

  std::string RunIn(SimFixture& f, const std::string& calls,
                    const std::string& file = "p.dump") {
    const std::string kSrc = Bus("", calls);
    auto* design = ElaborateSrc(kSrc, f);
    EXPECT_NE(design, nullptr) << NoDesignReport(f.diag, kSrc);
    if (design == nullptr) return "";
    LowerAndRun(design, f);
    f.ctx.CloseVcdDump();
    return DumpFile(file);
  }

  std::string RunBus(const std::string& items, const std::string& calls,
                     const std::string& file = "p.dump") {
    RunSource(Bus(items, calls));
    return DumpFile(file);
  }

  std::string RunBus(const std::string& calls) { return RunBus("", calls); }

  static std::string CountHighFirstRecords(const std::string& file) {
    return "    seen = 0;\n"
           "    rfd = $fopen(\"" +
           file +
           "\", \"r\");\n"
           "    while ($fgets(line, rfd))\n"
           "      if (line[0] == \"p\" && line[1] == \"U\") seen++;\n"
           "    $fclose(rfd);\n";
  }

  int64_t A5OnDiskAfter(const std::string& flush,
                        const std::string& file = "p.dump") {
    RunBus(
        "",
        "    $dumpports(u" +
            (file == "dumpports.vcd" ? std::string() : ", \"" + file + "\"") +
            ");\n"
            "    #10 d = 8'hA5;\n"
            "    #10 " +
            flush + ";\n" + CountHighFirstRecords(file) + "    #1;\n",
        file);
    return Seen();
  }

  static std::string N(const std::string& content) {
    return PortCode(content, "u", "n");
  }

  static std::string A5After(const std::string& content,
                             const std::string& time) {
    return StatesFor(After(content, time), N(content));
  }

  static bool HoldsA5(const std::string& content) {
    return StatesFor(content, N(content)).find(kA5) != std::string::npos;
  }
};

const char kCounting[] = "    repeat (40) #10 d = d + 1;\n";

TEST_F(ExtendedVcdGeneralRules, OffNamingUnspecifiedFileIsIgnored) {
  auto content = RunBus(
      "    $dumpports(u, \"p.dump\");\n"
      "    #10 $dumpportsoff(\"nomatch.dump\");\n"
      "    #10 d = 8'hA5;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 0u) << content;
  EXPECT_EQ(A5After(content, "#20"), kA5) << content;
}

TEST_F(ExtendedVcdGeneralRules, OffNamingSpecifiedFileIsApplied) {
  auto content = RunBus(
      "    $dumpports(u, \"p.dump\");\n"
      "    #10 $dumpportsoff(\"p.dump\");\n"
      "    #10 d = 8'hA5;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 1u) << content;
  EXPECT_FALSE(HoldsA5(content)) << content;
}

TEST_F(ExtendedVcdGeneralRules, OnNamingUnspecifiedFileIsIgnored) {
  auto content = RunBus(
      "    $dumpports(u, \"p.dump\");\n"
      "    #10 $dumpportsoff(\"p.dump\");\n"
      "    #10 $dumpportson(\"nomatch.dump\");\n"
      "    #10 d = 8'hA5;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 1u) << content;
  EXPECT_EQ(CountSections(content, "$dumpportson"), 0u) << content;
  EXPECT_FALSE(HoldsA5(content)) << content;
}

TEST_F(ExtendedVcdGeneralRules, OnNamingSpecifiedFileIsApplied) {
  auto content = RunBus(
      "    $dumpports(u, \"p.dump\");\n"
      "    #10 $dumpportsoff(\"p.dump\");\n"
      "    #10 $dumpportson(\"p.dump\");\n"
      "    #10 d = 8'hA5;\n");
  EXPECT_EQ(CountSections(content, "$dumpportson"), 1u) << content;
  EXPECT_EQ(A5After(content, "#30"), kA5) << content;
}

TEST_F(ExtendedVcdGeneralRules, AllNamingUnspecifiedFileIsIgnored) {
  auto content = RunBus(
      "    d = 8'hA5;\n"
      "    $dumpports(u, \"p.dump\");\n"
      "    #10 $dumpportsall(\"nomatch.dump\");\n");
  EXPECT_EQ(CountSections(content, "$dumpportsall"), 0u) << content;
}

TEST_F(ExtendedVcdGeneralRules, FlushNamingUnspecifiedFileIsIgnored) {
  EXPECT_EQ(A5OnDiskAfter("$dumpportsflush(\"nomatch.dump\")"), 0);
  auto content = DumpFile("p.dump");
  EXPECT_EQ(A5After(content, "#10"), kA5) << content;
}

TEST_F(ExtendedVcdGeneralRules, FlushNamingSpecifiedFileIsApplied) {
  EXPECT_EQ(A5OnDiskAfter("$dumpportsflush(\"p.dump\")"), 1);
}

TEST_F(ExtendedVcdGeneralRules, LimitNamingUnspecifiedFileIsIgnored) {
  auto content =
      RunBus(std::string("    $dumpports(u, \"p.dump\");\n"
                         "    $dumpportslimit(500, \"nomatch.dump\");\n") +
             kCounting);
  EXPECT_EQ(content.find("$comment"), std::string::npos) << content;
  EXPECT_NE(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(ExtendedVcdGeneralRules, LimitNamingSpecifiedFileIsApplied) {
  auto content = RunBus(std::string("    $dumpports(u, \"p.dump\");\n"
                                    "    $dumpportslimit(500, \"p.dump\");\n") +
                        kCounting);
  EXPECT_NE(content.find("$comment"), std::string::npos) << content;
  EXPECT_EQ(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(ExtendedVcdGeneralRules, UnmatchedFilenameIgnoredFromTaskBody) {
  auto content = RunBus(
      "  task try_off;\n"
      "    $dumpportsoff(\"nomatch.dump\");\n"
      "  endtask\n",
      "    $dumpports(u, \"p.dump\");\n"
      "    #10 try_off;\n"
      "    #10 d = 8'hA5;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 0u) << content;
  EXPECT_EQ(A5After(content, "#20"), kA5) << content;
}

TEST_F(ExtendedVcdGeneralRules, UnmatchedFilenameIgnoredFromAlwaysProcess) {
  auto content = RunBus(
      "  logic clk = 1'b0;\n"
      "  always @(posedge clk) $dumpportsall(\"nomatch.dump\");\n",
      "    d = 8'hA5;\n"
      "    $dumpports(u, \"p.dump\");\n"
      "    #10 clk = 1'b1;\n"
      "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsall"), 0u) << content;
}

TEST_F(ExtendedVcdGeneralRules, StringVariableDeclInitUnspecifiedIgnored) {
  auto content = RunBus("  string fn = \"nomatch.dump\";\n",
                        "    $dumpports(u, \"p.dump\");\n"
                        "    #10 $dumpportsoff(fn);\n"
                        "    #10 d = 8'hA5;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 0u) << content;
  EXPECT_EQ(A5After(content, "#20"), kA5) << content;
}

TEST_F(ExtendedVcdGeneralRules, StringVariableProceduralSpecifiedApplied) {
  auto content = RunBus("  string fn;\n",
                        "    fn = \"p.dump\";\n"
                        "    $dumpports(u, \"p.dump\");\n"
                        "    #10 $dumpportsoff(fn);\n"
                        "    #10 d = 8'hA5;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 1u) << content;
  EXPECT_FALSE(HoldsA5(content)) << content;
}

TEST_F(ExtendedVcdGeneralRules, IntegralVariableDeclInitUnspecifiedIgnored) {
  auto content = RunBus("  logic [95:0] fn = \"nomatch.dump\";\n",
                        "    $dumpports(u, \"p.dump\");\n"
                        "    #10 $dumpportsoff(fn);\n"
                        "    #10 d = 8'hA5;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 0u) << content;
  EXPECT_EQ(A5After(content, "#20"), kA5) << content;
}

TEST_F(ExtendedVcdGeneralRules, IntegralVariableProceduralSpecifiedApplied) {
  auto content = RunBus("  logic [47:0] fn;\n",
                        "    d = 8'hA5;\n"
                        "    fn = \"p.dump\";\n"
                        "    $dumpports(u, \"p.dump\");\n"
                        "    #10 $dumpportsall(fn);\n");
  EXPECT_EQ(CountSections(content, "$dumpportsall"), 1u) << content;
  EXPECT_EQ(StatesFor(Section(content, "$dumpportsall"), N(content)), kA5)
      << content;
}

TEST_F(ExtendedVcdGeneralRules, ParameterFilenameSpecifiedApplied) {
  auto content = RunBus("  parameter P = \"p.d\";\n",
                        "    $dumpports(u, \"p.d\");\n"
                        "    #10 $dumpportsoff(P);\n"
                        "    #10 d = 8'hA5;\n",
                        "p.d");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 1u) << content;
  EXPECT_FALSE(HoldsA5(content)) << content;
}

TEST_F(ExtendedVcdGeneralRules, LocalparamFilenameUnspecifiedIgnored) {
  auto content = RunBus("  localparam L = \"no.d\";\n",
                        "    $dumpports(u, \"p.d\");\n"
                        "    #10 $dumpportsoff(L);\n"
                        "    #10 d = 8'hA5;\n",
                        "p.d");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 0u) << content;
  EXPECT_EQ(A5After(content, "#20"), kA5) << content;
}

TEST_F(ExtendedVcdGeneralRules, LiteralMatchesVariableSpecifiedName) {
  auto content = RunBus("  string fn = \"p.dump\";\n",
                        "    $dumpports(u, fn);\n"
                        "    #10 $dumpportsoff(\"p.dump\");\n"
                        "    #10 d = 8'hA5;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 1u) << content;
  EXPECT_FALSE(HoldsA5(content)) << content;
}

TEST_F(ExtendedVcdGeneralRules,
       DISABLED_OffNamingAFileIsIgnoredWhenNoDumpportsCallNamedOne) {
  auto content = RunBus("",
                        "    $dumpports(u);\n"
                        "    #10 $dumpportsoff(\"any.dump\");\n"
                        "    #10 d = 8'hA5;\n",
                        "dumpports.vcd");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 0u) << content;
  EXPECT_EQ(A5After(content, "#20"), kA5) << content;
}

TEST_F(ExtendedVcdGeneralRules,
       DISABLED_OnNamingAFileIsIgnoredWhenNoDumpportsCallNamedOne) {
  auto content = RunBus("",
                        "    $dumpports(u);\n"
                        "    #10 $dumpportsoff;\n"
                        "    #10 $dumpportson(\"any.dump\");\n"
                        "    #10 d = 8'hA5;\n",
                        "dumpports.vcd");
  EXPECT_EQ(CountSections(content, "$dumpportson"), 0u) << content;
  EXPECT_FALSE(HoldsA5(content)) << content;
}

TEST_F(ExtendedVcdGeneralRules,
       DISABLED_AllNamingAFileIsIgnoredWhenNoDumpportsCallNamedOne) {
  auto content = RunBus("",
                        "    $dumpports(u);\n"
                        "    #10 $dumpportsall(\"any.dump\");\n",
                        "dumpports.vcd");
  EXPECT_EQ(CountSections(content, "$dumpportsall"), 0u) << content;
}

TEST_F(ExtendedVcdGeneralRules,
       DISABLED_FlushNamingAFileIsIgnoredWhenNoDumpportsCallNamedOne) {
  EXPECT_EQ(A5OnDiskAfter("$dumpportsflush(\"any.dump\")", "dumpports.vcd"), 0);
}

TEST_F(ExtendedVcdGeneralRules,
       DISABLED_LimitNamingAFileIsIgnoredWhenNoDumpportsCallNamedOne) {
  auto content =
      RunBus("",
             std::string("    $dumpports(u);\n"
                         "    $dumpportslimit(500, \"any.dump\");\n") +
                 kCounting,
             "dumpports.vcd");
  EXPECT_EQ(content.find("$comment"), std::string::npos) << content;
  EXPECT_NE(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(ExtendedVcdGeneralRules, EmptyParenSameDefaultActionAsBare) {
  auto tail = [](const std::string& s) {
    auto p = s.find("$enddefinitions");
    return p == std::string::npos ? s : s.substr(p);
  };
  const std::string kHead = "    $dumpports(u, \"p.dump\");\n";
  const std::string kTail = "    #10 d = 8'hA5;\n";
  SimFixture f_bare;
  auto bare = RunIn(f_bare, kHead + "    #10 $dumpportsoff;\n" + kTail);
  SimFixture f_paren;
  auto paren = RunIn(f_paren, kHead + "    #10 $dumpportsoff();\n" + kTail);
  EXPECT_FALSE(f_bare.diag.HasErrors());
  EXPECT_FALSE(f_paren.diag.HasErrors());
  EXPECT_EQ(CountSections(bare, "$dumpportsoff"), 1u) << bare;
  EXPECT_EQ(CountSections(paren, "$dumpportsoff"), 1u) << paren;
  EXPECT_EQ(tail(bare), tail(paren));
}

TEST_F(ExtendedVcdGeneralRules, BareOnRunsDefaultResume) {
  auto content = RunBus(
      "    $dumpports(u, \"p.dump\");\n"
      "    #10 $dumpportsoff(\"p.dump\");\n"
      "    #10 $dumpportson;\n"
      "    #10 d = 8'hA5;\n");
  EXPECT_EQ(CountSections(content, "$dumpportson"), 1u) << content;
  EXPECT_EQ(A5After(content, "#30"), kA5) << content;
}

TEST_F(ExtendedVcdGeneralRules, EmptyParenAllRunsDefaultCheckpoint) {
  auto content = RunBus(
      "    d = 8'hA5;\n"
      "    $dumpports(u, \"p.dump\");\n"
      "    #10 $dumpportsall();\n");
  EXPECT_EQ(StatesFor(Section(content, "$dumpportsall"), N(content)), kA5)
      << content;
}

TEST_F(ExtendedVcdGeneralRules, BareFlushRunsDefaultAction) {
  EXPECT_EQ(A5OnDiskAfter("$dumpportsflush"), 1);
}

TEST_F(ExtendedVcdGeneralRules, EmptyParenFlushRunsDefaultAction) {
  EXPECT_EQ(A5OnDiskAfter("$dumpportsflush()"), 1);
}

TEST_F(ExtendedVcdGeneralRules, BareDefaultActionFromTaskBody) {
  auto content = RunBus(
      "  task do_ckpt;\n"
      "    $dumpportsall;\n"
      "  endtask\n",
      "    d = 8'hA5;\n"
      "    $dumpports(u, \"p.dump\");\n"
      "    #10 do_ckpt;\n");
  EXPECT_EQ(StatesFor(Section(content, "$dumpportsall"), N(content)), kA5)
      << content;
}

TEST_F(ExtendedVcdGeneralRules, EmptyParenDefaultActionFromAlwaysProcess) {
  auto content = RunBus(
      "  logic clk = 1'b0;\n"
      "  always @(posedge clk) $dumpportson();\n",
      "    $dumpports(u, \"p.dump\");\n"
      "    #10 $dumpportsoff(\"p.dump\");\n"
      "    #10 clk = 1'b1;\n"
      "    #10 d = 8'hA5;\n");
  EXPECT_EQ(CountSections(content, "$dumpportson"), 1u) << content;
  EXPECT_EQ(A5After(content, "#30"), kA5) << content;
}

TEST_F(ExtendedVcdGeneralRules, BareLimitGetsNoDefaultAction) {
  auto content = RunIn(f_, std::string("    $dumpports(u, \"p.dump\");\n"
                                       "    $dumpportslimit;\n") +
                               kCounting);
  EXPECT_TRUE(ReportedError(f_.diag.Diagnostics(),
                            "$dumpportslimit requires a filesize argument", 10,
                            "21.7.3.4"));
  EXPECT_EQ(content.find("$comment"), std::string::npos) << content;
  EXPECT_NE(content.find("\n#400\n"), std::string::npos) << content;
}

TEST_F(ExtendedVcdGeneralRules, EmptyParenLimitGetsNoDefaultAction) {
  auto content = RunIn(f_, std::string("    $dumpports(u, \"p.dump\");\n"
                                       "    $dumpportslimit();\n") +
                               kCounting);
  EXPECT_TRUE(ReportedError(f_.diag.Diagnostics(),
                            "$dumpportslimit requires a filesize argument", 10,
                            "21.7.3.4"));
  EXPECT_EQ(content.find("$comment"), std::string::npos) << content;
  EXPECT_NE(content.find("\n#400\n"), std::string::npos) << content;
}

class ExtendedControlTaskDefaults : public ExtendedVcdFromSource {};

TEST_F(ExtendedControlTaskDefaults, ATaskNamingAnUnopenedFileIsIgnored) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 $dumpportsoff(\"nosuch.vcd\");\n"
          "    #1 a = 1'b1;\n"
          "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsoff"), 0u) << content;
  EXPECT_EQ(StatesFor(content, PortCode(content, "u", "a")), "DU") << content;
}

TEST_F(ExtendedControlTaskDefaults,
       TheBareAndEmptyParenthesisFormsRunTheDefault) {
  auto content =
      Run("    $dumpports(u, \"one.vcd\");\n"
          "    #1 a = 1'b1;\n"
          "    #1 $dumpportsall;\n"
          "    #1 $dumpportsall();\n"
          "    #1;\n");
  EXPECT_EQ(CountSections(content, "$dumpportsall"), 2u) << content;
  EXPECT_EQ(StatesFor(content, PortCode(content, "u", "a")), "DUUU") << content;
}

}  // namespace
}  // namespace delta
