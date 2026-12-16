#include <gtest/gtest.h>

#include <array>
#include <cstring>
#include <string>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "helpers_dpi_scope_names.h"
#include "simulator/svdpi.h"

using namespace delta;

namespace {

int CheckOwnScope() {
  svScope scope = svGetScope();
  const char* name = svGetNameFromScope(scope);
  SeeInC({scope != nullptr && name != nullptr &&
          svGetScopeFromName(name) == scope});
  return SeeScopeName();
}

constexpr const char* kTwoInstancesSeeingTheirScope =
    "  import \"DPI-C\" context function int see_scope();\n"
    "  int r;\n"
    "  initial r = see_scope();\n"
    "endmodule\n";

TEST(ScopeInADesign, EachInstanceSeesItsOwnName) {
  std::string src = "module m;\n";
  src += kTwoInstancesSeeingTheirScope;
  src += "module own;\n  m i1();\n  m i2();\nendmodule\n";
  EXPECT_EQ(ScopeNamesOfRun(src, "annex_h_09_03_own_name"),
            (std::vector<std::string>{"own.i1", "own.i2"}));
}

std::vector<long long> NamesMapBack(const std::string& src) {
  SimFixture f;
  RunDesignWithC(src, f, {{"see_scope", CAddress(&CheckOwnScope)}},
                 "annex_h_09_03_map_back");
  return SeenInC();
}

TEST(ScopeInADesign, AModulesScopeMapsToItsNameAndBack) {
  std::string src = "module m;\n";
  src += kTwoInstancesSeeingTheirScope;
  src += "module mback;\n  m i1();\nendmodule\n";
  EXPECT_EQ(NamesMapBack(src), (std::vector<long long>{1}));
  EXPECT_EQ(ScopeNamesSeenInC(), (std::vector<std::string>{"mback.i1"}));
}

TEST(ScopeInADesign, AProgramsScopeMapsToItsNameAndBack) {
  EXPECT_EQ(NamesMapBack("program p;\n"
                         "  import \"DPI-C\" context function int "
                         "see_scope();\n"
                         "  int r;\n"
                         "  initial r = see_scope();\n"
                         "endprogram\n"
                         "module pback;\n"
                         "  p u();\n"
                         "endmodule\n"),
            (std::vector<long long>{1}));
  EXPECT_EQ(ScopeNamesSeenInC(), (std::vector<std::string>{"pback.u"}));
}

TEST(ScopeInADesign, AnInterfacesScopeMapsToItsNameAndBack) {
  EXPECT_EQ(NamesMapBack("interface i;\n"
                         "  import \"DPI-C\" context function int "
                         "see_scope();\n"
                         "  int r;\n"
                         "  initial r = see_scope();\n"
                         "endinterface\n"
                         "module iback;\n"
                         "  i u();\n"
                         "endmodule\n"),
            (std::vector<long long>{1}));
  EXPECT_EQ(ScopeNamesSeenInC(), (std::vector<std::string>{"iback.u"}));
}

TEST(ScopeInADesign, DISABLED_AGenerateBlocksScopeMapsToItsNameAndBack) {
  EXPECT_EQ(NamesMapBack("module gback;\n"
                         "  for (genvar i = 1; i < 2; i++) begin : g\n"
                         "    import \"DPI-C\" context function int "
                         "see_scope();\n"
                         "    int r;\n"
                         "    initial r = see_scope();\n"
                         "  end\n"
                         "endmodule\n"),
            (std::vector<long long>{1}));
  EXPECT_EQ(ScopeNamesSeenInC(), (std::vector<std::string>{"gback.g[1]"}));
}

int FindScopeByName(const char* path) {
  svScope scope = svGetScopeFromName(path);
  if (scope == nullptr) return 0;
  const char* name = svGetNameFromScope(scope);
  return name != nullptr && std::strcmp(name, path) == 0 ? 1 : -1;
}

int FoundInTheDesign(const std::string& before, const std::string& items,
                     const std::string& path) {
  SimFixture f;
  std::string src = before;
  src += "module t;\n";
  src += items;
  src += "  import \"DPI-C\" context function int find(input string path);\n";
  src += "  int r;\n  initial r = find(\"";
  src += path;
  src += "\");\nendmodule\n";
  RunDesignWithC(src, f, {{"find", CAddress(&FindScopeByName)}},
                 "annex_h_09_03_find");
  return static_cast<int>(DesignValue(f, "r"));
}

TEST(ScopeFromNameInADesign, AnExportingModuleInstanceIsFound) {
  EXPECT_EQ(FoundInTheDesign("module m;\n"
                             "  function int found_f(); return 1; endfunction\n"
                             "  export \"DPI-C\" function found_f;\n"
                             "endmodule\n",
                             "  m u_exp();\n", "t.u_exp"),
            1);
}

TEST(ScopeFromNameInADesign, DISABLED_AModuleInstanceWithoutAnExportIsFound) {
  EXPECT_EQ(FoundInTheDesign("module m;\n"
                             "  int v;\n"
                             "endmodule\n",
                             "  m u_plain();\n", "t.u_plain"),
            1);
}

TEST(ScopeFromNameInADesign, ATopModuleWithoutAnExportIsFound) {
  EXPECT_EQ(FoundInTheDesign("", "", "t"), 1);
}

TEST(ScopeFromNameInADesign, DISABLED_AProgramInstanceIsFound) {
  EXPECT_EQ(FoundInTheDesign("program p;\n"
                             "  int v;\n"
                             "endprogram\n",
                             "  p u_prog();\n", "t.u_prog"),
            1);
}

TEST(ScopeFromNameInADesign, DISABLED_AnInterfaceInstanceIsFound) {
  EXPECT_EQ(FoundInTheDesign("interface i;\n"
                             "  int v;\n"
                             "endinterface\n",
                             "  i u_if();\n", "t.u_if"),
            1);
}

TEST(ScopeFromNameInADesign, DISABLED_ALoopGenerateBlockIsFound) {
  EXPECT_EQ(FoundInTheDesign("",
                             "  for (genvar k = 0; k < 2; k++) begin : g\n"
                             "    int v;\n"
                             "  end\n",
                             "t.g[1]"),
            1);
}

TEST(ScopeFromNameInADesign, DISABLED_AConditionalGenerateBlockIsFound) {
  EXPECT_EQ(FoundInTheDesign("",
                             "  if (1) begin : g_if\n"
                             "    int v;\n"
                             "  end\n",
                             "t.g_if"),
            1);
}

TEST(ScopeFromNameInADesign, ANameOfNoScopeIsNotFound) {
  EXPECT_EQ(FoundInTheDesign("", "", "t.u_missing"), 0);
  EXPECT_EQ(FoundInTheDesign("",
                             "  if (0) begin : g_off\n"
                             "    int v;\n"
                             "  end\n",
                             "t.g_off"),
            0);
}

TEST(ScopeFromNameInADesign, APackageAndTheCompilationUnitAreNotFound) {
  const std::string kDeclared =
      "package pk_unfound;\n"
      "  function int f(); return 1; endfunction\n"
      "endpackage\n"
      "function int unit_f(); return 2; endfunction\n";
  EXPECT_EQ(FoundInTheDesign(kDeclared, "", "pk_unfound"), 0);
  EXPECT_EQ(FoundInTheDesign(kDeclared, "", "$unit"), 0);
}

int MoveToTheOtherInstance() {
  svScope own = svGetScope();
  svScope other = svGetScopeFromName("moved.u2");
  svScope previous = svSetScope(other);
  auto g = NamedExport<int (*)()>("moved_g");
  SeeInC({other != nullptr, previous == own, svGetScope() == other,
          g == nullptr ? -1 : g(), svSetScope(own) == other,
          g == nullptr ? -1 : g(), svSetScope(other) == own});
  return 0;
}

TEST(ScopeInADesign, SetScopeRedirectsTheExportUntilItIsMovedBack) {
  SimFixture f;
  RunDesignWithC(
      "module m #(int ID);\n"
      "  int v = ID;\n"
      "  function int moved_g(); return v; endfunction\n"
      "  export \"DPI-C\" function moved_g;\n"
      "  import \"DPI-C\" context function int move();\n"
      "  import \"DPI-C\" context function int see_scope();\n"
      "  int r;\n"
      "  initial if (ID == 40) begin\n"
      "    #1 r = move();\n"
      "    r = see_scope();\n"
      "  end\n"
      "endmodule\n"
      "module moved;\n"
      "  m #(40) u1();\n"
      "  m #(80) u2();\n"
      "endmodule\n",
      f,
      {{"move", CAddress(&MoveToTheOtherInstance)},
       {"see_scope", CAddress(&SeeScopeName)}},
      "annex_h_09_03_set_scope");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{1, 1, 1, 80, 1, 40, 1}));
  EXPECT_EQ(ScopeNamesSeenInC(), (std::vector<std::string>{"moved.u1"}));
}

std::array<int, 4>& UserKeysAndData() {
  static std::array<int, 4> storage;
  return storage;
}

int StoreUnderTheSharedKey() {
  return svPutUserData(svGetScope(), &UserKeysAndData()[0],
                       &UserKeysAndData()[1]);
}

int FetchUnderTheSharedKey() {
  void* found = svGetUserData(svGetScope(), &UserKeysAndData()[0]);
  return found == nullptr ? 0 : found == &UserKeysAndData()[1] ? 1 : -1;
}

int FetchUnderItsOwnKey() {
  void* found = svGetUserData(svGetScope(), &UserKeysAndData()[2]);
  return found == nullptr ? 0 : 1;
}

TEST(UserDataInADesign, ImportsOfOneScopeShareTheDataOfOneKey) {
  SimFixture f;
  RunDesignWithC(
      "module shared_key;\n"
      "  import \"DPI-C\" context function int store();\n"
      "  import \"DPI-C\" context function int fetch();\n"
      "  import \"DPI-C\" context function int fetch_own();\n"
      "  int before_put, put, got, own;\n"
      "  initial begin\n"
      "    before_put = fetch();\n"
      "    put = store();\n"
      "    got = fetch();\n"
      "    own = fetch_own();\n"
      "  end\n"
      "endmodule\n",
      f,
      {{"store", CAddress(&StoreUnderTheSharedKey)},
       {"fetch", CAddress(&FetchUnderTheSharedKey)},
       {"fetch_own", CAddress(&FetchUnderItsOwnKey)}},
      "annex_h_09_03_shared_key");
  EXPECT_EQ(DesignValue(f, "before_put"), 0u);
  EXPECT_EQ(DesignValue(f, "put"), 0u);
  EXPECT_EQ(DesignValue(f, "got"), 1u);
  EXPECT_EQ(DesignValue(f, "own"), 0u);
}

std::vector<svScope>& HandlesSeenInC() {
  static std::vector<svScope> handles;
  return handles;
}

int FetchThenStore() {
  svScope scope = svGetScope();
  HandlesSeenInC().push_back(scope);
  int found = FetchUnderTheSharedKey();
  if (svPutUserData(scope, &UserKeysAndData()[0], &UserKeysAndData()[1]) != 0) {
    return -2;
  }
  return found;
}

TEST(UserDataInADesign, InstancesShareNoDataAndHaveDistinctHandles) {
  SimFixture f;
  HandlesSeenInC().clear();
  RunDesignWithC(
      "module m;\n"
      "  import \"DPI-C\" context function int use_data();\n"
      "  int first, second;\n"
      "  initial begin\n"
      "    first = use_data();\n"
      "    #1 second = use_data();\n"
      "  end\n"
      "endmodule\n"
      "module apart;\n"
      "  m i1();\n"
      "  m i2();\n"
      "endmodule\n",
      f, {{"use_data", CAddress(&FetchThenStore)}}, "annex_h_09_03_apart");
  EXPECT_EQ(DesignValue(f, "i1.first"), 0u);
  EXPECT_EQ(DesignValue(f, "i2.first"), 0u);
  EXPECT_EQ(DesignValue(f, "i1.second"), 1u);
  EXPECT_EQ(DesignValue(f, "i2.second"), 1u);
  ASSERT_EQ(HandlesSeenInC().size(), 4u);
  EXPECT_NE(HandlesSeenInC()[0], HandlesSeenInC()[1]);
  EXPECT_EQ(HandlesSeenInC()[0], HandlesSeenInC()[2]);
}

int AskForTheCaller() {
  const char kUntouched = 0;
  const char* file = &kUntouched;
  int line = -7;
  const bool kAnswered = svGetCallerInfo(&file, &line) != 0;
  return kAnswered ? static_cast<int>(file != &kUntouched && line == 4)
                   : static_cast<int>(file == &kUntouched && line == -7);
}

TEST(CallerInfoInADesign, TheCallLineIsGivenOrTheOutputsAreLeftAlone) {
  SimFixture f;
  RunDesignWithC(
      "module t;\n"
      "  import \"DPI-C\" context function int ask();\n"
      "  int r;\n"
      "  initial r = ask();\n"
      "endmodule\n",
      f, {{"ask", CAddress(&AskForTheCaller)}}, "annex_h_09_03_caller");
  EXPECT_EQ(DesignValue(f, "r"), 1u);
}

}  // namespace
