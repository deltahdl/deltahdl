#include <gtest/gtest.h>

#include <cstdint>
#include <string>

#include "elaborator/rtlir.h"
#include "fixture_elaborator.h"
#include "helpers_param_value.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

TEST(ScopeRandomizeName, ABareRandomizeReadResolvesAsTheScopeCall) {
  ElabFixture f;
  ElaborateSrc(
      "module t;\n"
      "  int ok;\n"
      "  function int f; return randomize; endfunction\n"
      "  initial begin\n"
      "    ok = randomize;\n"
      "    ok = randomize + nosuch;\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "reference to unresolved identifier 'nosuch'", 6,
                            "23.9"));
  EXPECT_EQ(f.diag.ErrorCount(), 1u);
}

struct BlockForm {
  const char* open;
  const char* close;
};

constexpr BlockForm kBlockForms[] = {
    {"  if (1) begin : g\n", "  end\n"},
    {"  case (1) 1: begin : g\n", "  end endcase\n"},
    {"  for (genvar i = 0; i < 1; i++) begin : g\n", "  end\n"},
};

TEST(GenerateBlockConstant, ItSelectsTheNetBitADriverInTheBlockDrives) {
  struct Driver {
    const char* net;
    const char* item;
    const char* clause;
  };
  const std::string kUnit =
      "nettype logic nt;\n"
      "module sub(output nt o);\n"
      "  assign o = 1'b1;\n"
      "endmodule\n"
      "checker chk(output logic o);\n"
      "  assign o = 1'b1;\n"
      "endchecker\n"
      "module m;\n"
      "  localparam int S = 0;\n"
      "  wire a;\n";
  for (const auto& [kNet, kItem, kClause] :
       {Driver{"  uwire [1:0] n;\n", "assign n[S] = 1'b0;", "6.6.2"},
        {"  uwire [1:0] n;\n", "buf b (n[S], a);", "6.6.2"},
        {"  uwire [1:0] n;\n", "chk c (n[S]);", "6.6.2"},
        {"  nt n [2];\n", "sub s (n[S]);", "6.6.7"}}) {
    for (const auto& [kOpen, kClose] : kBlockForms) {
      for (const char* driven : {"0", "1"}) {
        const std::string kSrc = kUnit + kNet + "  assign n[" + driven +
                                 "] = 1'b1;\n" + kOpen +
                                 "    localparam int S = 1;\n    " + kItem +
                                 "\n" + kClose + "endmodule\n";
        SCOPED_TRACE(kSrc);
        ElabFixture f;
        ElaborateSrc(kSrc, f, "m");
        const bool kTwice = driven == std::string("1");
        const bool kReported = ReportedError(
            f.diag.Diagnostics(), "cannot have multiple drivers", 15, kClause);
        EXPECT_EQ(kReported, kTwice);
        EXPECT_EQ(f.diag.ErrorCount(), kTwice ? 1u : 0u);
      }
    }
  }
}

TEST(GenerateBlockConstant, ItSelectsTheBitAnAliasInTheBlockNames) {
  for (const auto& [kOpen, kClose] : kBlockForms) {
    for (const char* aliased : {"0", "1"}) {
      const std::string kSrc = std::string(
                                   "module m;\n"
                                   "  localparam int S = 0;\n"
                                   "  wire [1:0] a, b;\n"
                                   "  alias a[") +
                               aliased + "] = b[" + aliased + "];\n" + kOpen +
                               "    localparam int S = 1;\n"
                               "    alias a[S] = b[S];\n" +
                               kClose + "endmodule\n";
      SCOPED_TRACE(kSrc);
      ElabFixture f;
      ElaborateSrc(kSrc, f, "m");
      const bool kTwice = aliased == std::string("1");
      const bool kReported = ReportedError(
          f.diag.Diagnostics(),
          "alias bit correspondence specified more than once", 7, "10.11");
      EXPECT_EQ(kReported, kTwice);
      EXPECT_EQ(f.diag.ErrorCount(), kTwice ? 1u : 0u);
    }
  }
}

TEST(GenerateBlockConstant, AnElaborationTaskInTheBlockPrintsIt) {
  for (const auto& [kOpen, kClose] : kBlockForms) {
    SCOPED_TRACE(kOpen);
    ElabFixture f;
    ElaborateSrc(std::string("module m;\n"
                             "  localparam int S = 0;\n") +
                     kOpen +
                     "    localparam int S = 1;\n"
                     "    $error(\"S is %0d\", S);\n" +
                     kClose + "endmodule\n",
                 f, "m");
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), "': S is 1", 5, "20.10.1"));
    EXPECT_EQ(f.diag.ErrorCount(), 1u);
  }
}

TEST(GenerateBlockConstant, ATypeReferenceInTheBlockReadsIt) {
  for (const auto& [kOpen, kClose] : kBlockForms) {
    SCOPED_TRACE(kOpen);
    ElabFixture f;
    RtlirDesign* design = ElaborateSrc(
        std::string("module m;\n"
                    "  localparam int S = 0;\n"
                    "  localparam int W = 5;\n") +
            kOpen +
            "    localparam int S = 1;\n"
            "    localparam int W = 3;\n"
            "    if (type(logic [S:0]) == type(logic [1:0])) begin : h\n"
            "      localparam int R = 1;\n"
            "    end\n"
            "    var type({W{1'b1}}) x;\n"
            "    localparam int B = $bits(x);\n" +
            kClose + "endmodule\n",
        f, "m");
    ASSERT_NE(design, nullptr);
    EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
    EXPECT_EQ(ParamValue(design, "R"), 1);
    EXPECT_EQ(ParamValue(design, "B"), 3);
  }
}

TEST(NettypeOfAnotherModule, ItsNameIsNoValueHere) {
  ElabFixture f;
  ElaborateSrc(
      "module c;\n"
      "  nettype logic nt;\n"
      "  nt w;\n"
      "endmodule\n"
      "module d;\n"
      "  logic z;\n"
      "  assign z = nt;\n"
      "endmodule\n"
      "module t;\n"
      "  logic x, y;\n"
      "  c i ();\n"
      "  d j ();\n"
      "  assign x = nt;\n"
      "  initial y = nt;\n"
      "endmodule\n",
      f, "t");
  for (uint32_t line : {7U, 13U, 14U}) {
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "reference to unresolved identifier 'nt'", line,
                              "23.9"))
        << line;
  }
  EXPECT_EQ(f.diag.ErrorCount(), 3u);
}

TEST(NettypeOfAnotherModule, AVariableOfItsNameIsRead) {
  ElabFixture f;
  ElaborateSrc(
      "module c;\n"
      "  nettype logic nt;\n"
      "  nt w;\n"
      "endmodule\n"
      "module t;\n"
      "  logic nt, x, y;\n"
      "  c i ();\n"
      "  assign x = nt;\n"
      "  initial y = nt;\n"
      "endmodule\n",
      f, "t");
  EXPECT_FALSE(f.diag.HasErrors()) << ErrorsOf(f.diag.Diagnostics());
}

}  // namespace
