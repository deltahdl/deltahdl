#include <gtest/gtest.h>

#include <format>
#include <string>
#include <string_view>

#include "fixture_simulator.h"

using namespace delta;

namespace {

constexpr std::string_view kPackages =
    "package pk;\n"
    "  int x = 30;\n"
    "  int y = 40;\n"
    "  parameter int K = 5;\n"
    "  typedef enum { A, B, C } E;\n"
    "  typedef logic [2:0] T;\n"
    "endpackage\n"
    "package other;\n"
    "  int z = 50;\n"
    "endpackage\n";

constexpr std::string_view kNestedReader =
    "    if (1) begin : c\n"
    "      initial #1 $display(\"%0d\", v);\n"
    "      int v = 2;\n"
    "      initial #2 $display(\"%0d\", v);\n"
    "    end\n";

std::string RunClean(std::string_view items) {
  SimFixture f;
  const std::string kDesign =
      std::format("{}module top;\n{}endmodule\n", kPackages, items);
  std::string out = RunCapture(kDesign, f);
  EXPECT_FALSE(f.has_errors) << kDesign;
  return out;
}

TEST(NameAnEnclosingBlockDeclares, IsReadWhereThatBlockImports) {
  for (std::string_view imports :
       {"import pk::*;", "import pk::x;", "import pk::x, pk::y;",
        "import pk::x; import other::*;", "import other::*; import pk::x;"}) {
    EXPECT_EQ(RunClean(std::format("  if (1) begin : b\n    {}\n"
                                   "    int v = 1;\n{}  end\n",
                                   imports, kNestedReader)),
              "1\n2\n")
        << imports;
  }
}

TEST(NameAnEnclosingBlockDeclares, IsReadWhereTheReadingBlockImports) {
  for (std::string_view outer : {"", "import other::*;"}) {
    EXPECT_EQ(RunClean(std::format("  if (1) begin : b\n"
                                   "    {}\n"
                                   "    int v = 1;\n"
                                   "    if (1) begin : c\n"
                                   "      import pk::*;\n"
                                   "      initial #1 $display(\"%0d\", v);\n"
                                   "      int v = 2;\n"
                                   "      initial #2 $display(\"%0d\", v);\n"
                                   "    end\n"
                                   "  end\n",
                                   outer)),
              "1\n2\n")
        << outer;
  }
}

TEST(NameAnEnclosingBlockDeclares, IsReadAcrossAnImportingBlock) {
  EXPECT_EQ(RunClean(std::format("  if (1) begin : a\n"
                                 "    import pk::*;\n"
                                 "    int v = 7;\n"
                                 "    if (1) begin : b\n"
                                 "    int v = 1;\n{}    end\n"
                                 "  end\n",
                                 kNestedReader)),
            "1\n2\n");
  EXPECT_EQ(RunClean(std::format("  if (1) begin : a\n"
                                 "    int v = 1;\n"
                                 "    if (1) begin : b\n"
                                 "      import pk::*;\n{}    end\n"
                                 "  end\n",
                                 kNestedReader)),
            "1\n2\n");
}

TEST(NameAnEnclosingBlockDeclares, IsReadInEachIterationOfALoopThatImports) {
  EXPECT_EQ(
      RunClean("  for (genvar i = 0; i < 2; i++) begin : b\n"
               "    import pk::*;\n"
               "    int v = i + 10;\n"
               "    if (1) begin : c\n"
               "      int r;\n"
               "      initial #1 r = v;\n"
               "      int v = 2;\n"
               "    end\n"
               "  end\n"
               "  initial #2 $display(\"%0d %0d\", b[0].c.r, b[1].c.r);\n"),
      "10 11\n");
}

TEST(NameAnEnclosingBlockDeclares, IsWrittenOrDrivenWhereThatBlockImports) {
  constexpr std::string_view kShown =
      "    end\n"
      "  end\n"
      "  initial #1 $display(\"%0d %0d\", b.v, b.c.v);\n";
  EXPECT_EQ(RunClean(std::format("  if (1) begin : b\n"
                                 "    import pk::*;\n"
                                 "    int v = 1;\n"
                                 "    if (1) begin : c\n"
                                 "      initial v = 5;\n"
                                 "      int v = 2;\n{}",
                                 kShown)),
            "5 2\n");
  EXPECT_EQ(RunClean(std::format("  if (1) begin : b\n"
                                 "    import pk::*;\n"
                                 "    wire [7:0] v;\n"
                                 "    if (1) begin : c\n"
                                 "      assign v = 5;\n"
                                 "      wire [7:0] v = 6;\n{}",
                                 kShown)),
            "5 6\n");
}

TEST(NameAnEnclosingBlockDeclares, IsReadWhereItsConstructIsDirectlyNested) {
  const std::string kBlock =
      std::format("begin : b\n    int v = 1;\n{}  end\n", kNestedReader);
  for (std::string_view around :
       {"  if (1) if (1) {}", "  if (1) if (0) ; else {}",
        "  if (1) case (1)\n  1: {}  endcase\n",
        "  if (0) ; else case (1)\n  1: {}  endcase\n",
        "  case (1)\n  1: if (1) {}  endcase\n", "  if (1) if (1) if (1) {}",
        "  for (genvar i = 0; i < 1; i++) if (1) {}",
        "  if (1) begin if (1) {}  end\n"}) {
    EXPECT_EQ(RunClean(std::vformat(around, std::make_format_args(kBlock))),
              "1\n2\n")
        << around;
  }
}

TEST(NameAnEnclosingScopeImportsByName, IsReadAboveTheNestedBlocksOwn) {
  struct Read {
    std::string_view use;
    std::string_view own;
    std::string_view shown;
  };
  for (const Read& read :
       {Read{.use = "initial #1 $display(\"%0d %0d\", x, y);",
             .own = "int x = 2; int y = 3;",
             .shown = "30 40\n"},
        Read{.use = "initial y = 60; initial #1 $display(\"%0d\", pk::y);",
             .own = "int y = 3;",
             .shown = "60\n"},
        Read{.use = "localparam int q = K; initial $display(\"%0d\", q + K);",
             .own = "localparam int K = 8;",
             .shown = "10\n"},
        Read{.use = "initial #1 $display(\"%0d\", C);",
             .own = "int C = 8;",
             .shown = "2\n"},
        Read{.use = "initial #1 $display(\"%0d\", $bits(T));",
             .own = "typedef int T;",
             .shown = "3\n"}}) {
    const std::string kItems = std::format(
        "    import pk::x; import pk::y, pk::K; import pk::C; import pk::T;\n"
        "    if (1) begin : c\n      {}\n      {}\n    end\n",
        read.use, read.own);
    EXPECT_EQ(RunClean(kItems), read.shown) << read.use;
    EXPECT_EQ(RunClean(std::format("  if (1) begin : b\n{}  end\n", kItems)),
              read.shown)
        << read.use;
  }
}

}  // namespace
