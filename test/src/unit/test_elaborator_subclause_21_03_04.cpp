#include <gtest/gtest.h>

#include <string>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

using namespace delta;

namespace {

std::string CallIn(const std::string& call) {
  return "module t;\n"
         "  integer fd, c, code;\n"
         "  string s;\n"
         "  reg [31:0] v;\n"
         "  reg [7:0] mem [0:3];\n"
         "  initial code = " +
         call +
         ";\n"
         "endmodule\n";
}

void ExpectReported(const std::string& call, const std::string& message) {
  ElabFixture f;
  ElaborateSrcAllowingParseErrors(CallIn(call), f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), message, 6, "21.3.4"))
      << call;
}

constexpr const char* kFgetcShape = "$fgetc takes one file descriptor";
constexpr const char* kUngetcShape =
    "$ungetc takes a character and a file descriptor";
constexpr const char* kFgetsShape =
    "$fgets takes a variable and a file descriptor";
constexpr const char* kFscanfShape =
    "$fscanf takes a file descriptor, a format and the variables it fills";
constexpr const char* kSscanfShape =
    "$sscanf takes a string, a format and the variables it fills";
constexpr const char* kFreadShape =
    "$fread takes a variable or a memory, a file descriptor, and for a memory "
    "an optional start and count";

TEST(FileReadArgumentLists, FgetcWithNoArgumentIsReported) {
  ExpectReported("$fgetc()", kFgetcShape);
}

TEST(FileReadArgumentLists, FgetcWithTwoArgumentsIsReported) {
  ExpectReported("$fgetc(fd, c)", kFgetcShape);
}

TEST(FileReadArgumentLists, UngetcWithOneArgumentIsReported) {
  ExpectReported("$ungetc(c)", kUngetcShape);
}

TEST(FileReadArgumentLists, UngetcWithThreeArgumentsIsReported) {
  ExpectReported("$ungetc(c, fd, c)", kUngetcShape);
}

TEST(FileReadArgumentLists, FgetsWithOneArgumentIsReported) {
  ExpectReported("$fgets(s)", kFgetsShape);
}

TEST(FileReadArgumentLists, FgetsWithThreeArgumentsIsReported) {
  ExpectReported("$fgets(s, fd, c)", kFgetsShape);
}

TEST(FileReadArgumentLists, FscanfWithNoFormatIsReported) {
  ExpectReported("$fscanf(fd)", kFscanfShape);
}

TEST(FileReadArgumentLists, SscanfWithNoFormatIsReported) {
  ExpectReported("$sscanf(s)", kSscanfShape);
}

TEST(FileReadArgumentLists, FreadWithNoDescriptorIsReported) {
  ExpectReported("$fread(v)", kFreadShape);
}

TEST(FileReadArgumentLists, FreadWithFiveArgumentsIsReported) {
  ExpectReported("$fread(mem, fd, 0, 2, c)", kFreadShape);
}

TEST(FileReadArgumentLists, FgetsIntoAConstantIsReported) {
  ExpectReported("$fgets(5, fd)",
                 "the destination of $fgets must be a variable");
}

TEST(FileReadArgumentLists, FgetsIntoAnOperatorExpressionIsReported) {
  ExpectReported("$fgets(v + c, fd)",
                 "the destination of $fgets must be a variable");
}

TEST(FileReadArgumentLists, FreadIntoAConstantIsReported) {
  ExpectReported("$fread(5, fd)",
                 "the destination of $fread must be a variable or a memory");
}

TEST(FileReadArgumentLists, ACallWithNoParenthesesIsReported) {
  ExpectReported("$fgetc", kFgetcShape);
  ExpectReported("$fgets", kFgetsShape);
}

TEST(FileReadArgumentLists, AnEmptyArgumentIsReported) {
  ExpectReported("$fgets(, fd)", kFgetsShape);
  ExpectReported("$ungetc(c, )", kUngetcShape);
  ExpectReported("$fscanf(fd, , c)", kFscanfShape);
  ExpectReported("$fscanf(fd, \"%d\", )", kFscanfShape);
  ExpectReported("$sscanf(, \"%d\", c)", kSscanfShape);
  ExpectReported("$fread(, fd)", kFreadShape);
  ExpectReported("$fread(mem, , 1)", kFreadShape);
  ExpectReported("$fread(mem, fd, 1, )", kFreadShape);
}

TEST(FileReadArgumentLists, AMemberAndAnElementAreVariables) {
  ElabFixture f;
  Elaborate(
      "module t;\n"
      "  typedef struct { string s; reg [7:0] b; } pair_t;\n"
      "  class Holder; string line; endclass\n"
      "  pair_t p;\n"
      "  Holder h;\n"
      "  string lines [0:1];\n"
      "  integer fd, code;\n"
      "  initial begin\n"
      "    code = $fgets(p.s, fd);\n"
      "    code = $fgets(h.line, fd);\n"
      "    code = $fgets(lines[1], fd);\n"
      "    code = $fread(p.b, fd);\n"
      "  end\n"
      "endmodule\n",
      f);
  EXPECT_FALSE(f.has_errors);
}

TEST(FileReadArgumentLists, EveryFormOfSyntaxIsAccepted) {
  for (const char* call :
       {"$fgetc(fd)", "$ungetc(c, fd)", "$fgets(s, fd)", "$fgets(v, fd)",
        "$fscanf(fd, \"%d\", c)", "$fscanf(fd, \"%d %d\", c, v)",
        "$sscanf(s, \"%d\", c)", "$fread(v, fd)", "$fread(mem, fd)",
        "$fread(mem, fd, 1)", "$fread(mem, fd, 1, 2)", "$fread(mem, fd, , 2)",
        "$fread(mem, fd, )", "$fscanf(fd, \"%*d\")", "$sscanf(s, \"%*d\")",
        "$fread(mem[1], fd)"}) {
    ElabFixture f;
    Elaborate(CallIn(call), f);
    EXPECT_FALSE(f.has_errors) << call;
  }
}

}  // namespace
