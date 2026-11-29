#include <gtest/gtest.h>

#include <string>

#include "fixture_parser.h"
#include "helpers_reported_error.h"

using namespace delta;
namespace {

void ExpectRejectedAsLibraryText(const std::string& form) {
  auto r = ParseLibrary("library rtlLib *.v;\n" + form + "\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "expected library declaration, include statement, "
                            "config declaration, or ';'",
                            2, "33.3.1"))
      << form;
}

TEST(LibraryMapContents, PackageInAMapFileIsRejected) {
  ExpectRejectedAsLibraryText("package p; endpackage");
}

TEST(LibraryMapContents, InterfaceInAMapFileIsRejected) {
  ExpectRejectedAsLibraryText("interface i; endinterface");
}

TEST(LibraryMapContents, ProgramInAMapFileIsRejected) {
  ExpectRejectedAsLibraryText("program g; endprogram");
}

TEST(LibraryMapContents, PrimitiveInAMapFileIsRejected) {
  ExpectRejectedAsLibraryText(
      "primitive u(output y, input a); table 0 : 1 ; endtable endprimitive");
}

TEST(LibraryMapContents, CheckerInAMapFileIsRejected) {
  ExpectRejectedAsLibraryText("checker c; endchecker");
}

TEST(LibraryMapContents, DefineDirectiveInAMapFileIsRejected) {
  ExpectRejectedAsLibraryText("`define W 1");
}

TEST(LibraryMapContents, TimescaleDirectiveInAMapFileIsRejected) {
  ExpectRejectedAsLibraryText("`timescale 1ns/1ps");
}

TEST(LibraryMapContents, IfdefAroundALibraryDeclarationIsRejected) {
  ExpectRejectedAsLibraryText(
      "`ifdef GATES\n"
      "library gateLib *.vg;\n"
      "`endif");
}

}  // namespace
