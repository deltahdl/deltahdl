#include <gtest/gtest.h>

#include <string>
#include <string_view>
#include <vector>

#include "fixture_library_maps_in_memory.h"
#include "fixture_parser.h"
#include "helpers_reported_error.h"
#include "parser/library_map.h"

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

using Names = std::vector<std::string_view>;

TEST(IncludeOfALibraryMap, StandsInPlaceOfTheIncludeReadFromItsOwnDirectory) {
  LibraryMapsInMemory maps;
  maps.texts["/proj/lib.map"] =
      "library aLib *.va;\n"
      "include sub/lib.map;\n"
      "library cLib *.vc;\n";
  maps.texts["/proj/sub/lib.map"] = "library bLib *.vb;\n";
  LibraryMap m;
  ASSERT_TRUE(maps.Load(m, "/proj/lib.map"));
  EXPECT_EQ(m.LibraryDeclarationOrder(), (Names{"aLib", "bLib", "cLib"}));
  EXPECT_EQ(m.LibraryForFile("/proj/sub/x.vb"), "bLib");
  EXPECT_EQ(m.LibraryForFile("/proj/x.vb"), "work");
}

TEST(IncludeOfALibraryMap, MayNameAnAbsoluteOrAQuotedPath) {
  LibraryMapsInMemory maps;
  maps.texts["/proj/lib.map"] =
      "include /ip/lib.map;\n"
      "include \"sub/lib.map\";\n";
  maps.texts["/ip/lib.map"] = "library ipLib *.v;\n";
  maps.texts["/proj/sub/lib.map"] = "library subLib *.v;\n";
  LibraryMap m;
  ASSERT_TRUE(maps.Load(m, "/proj/lib.map"));
  EXPECT_EQ(m.LibraryForFile("/ip/x.v"), "ipLib");
  EXPECT_EQ(m.LibraryForFile("/proj/sub/x.v"), "subLib");
}

TEST(IncludeOfALibraryMap, MayBeRepeated) {
  LibraryMapsInMemory maps;
  maps.texts["/proj/lib.map"] = "include b.map;\ninclude b.map;\n";
  maps.texts["/proj/b.map"] = "library bLib *.v;\n";
  LibraryMap m;
  std::vector<std::string> errors;
  EXPECT_TRUE(maps.Load(m, "/proj/lib.map", &errors));
  EXPECT_TRUE(errors.empty());
  EXPECT_EQ(m.LibraryDeclarationOrder(), Names{"bLib"});
  EXPECT_EQ(m.LibraryForFile("/proj/x.v"), "bLib");
}

TEST(IncludeOfALibraryMap, OfAMapThatIncludesItselfIsReported) {
  LibraryMapsInMemory maps;
  maps.texts["/proj/a.map"] = "include b.map;\n";
  maps.texts["/proj/b.map"] = "include a.map;\n";
  LibraryMap m;
  std::vector<std::string> errors;
  EXPECT_FALSE(maps.Load(m, "/proj/a.map", &errors));
  EXPECT_EQ(errors, std::vector<std::string>{
                        "library map cycle including /proj/a.map"});
}

TEST(IncludeOfALibraryMap, OfAnAbsentMapIsReported) {
  LibraryMapsInMemory maps;
  maps.texts["/proj/lib.map"] = "include gone.map;\n";
  LibraryMap m;
  std::vector<std::string> errors;
  EXPECT_FALSE(maps.Load(m, "/proj/lib.map", &errors));
  EXPECT_EQ(errors, std::vector<std::string>{
                        "cannot open library map file /proj/gone.map: No such "
                        "file or directory"});
}

}  // namespace
