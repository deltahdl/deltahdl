#include <dlfcn.h>
#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <string>
#include <string_view>
#include <vector>

#include "fixture_simulator.h"
#include "helpers_dpi_c_binding.h"
#include "parser/ast_type.h"
#include "simulator/dpi_arg_value.h"

using namespace delta;

namespace {

int LengthOfInput(const char* s) { return static_cast<int>(std::strlen(s)); }
void PointOutputAtText(const char** o) { *o = "from C"; }
char shouted[16] = {};
void ShoutInout(const char** s) {
  std::size_t i = 0;
  for (; (*s)[i] != '\0' && i + 1 < sizeof(shouted); ++i) {
    shouted[i] = static_cast<char>((*s)[i] - 'a' + 'A');
  }
  shouted[i] = '\0';
  *s = shouted;
}
const char* ReturnText() { return "returned"; }

TEST(DpiStringArguments, EachDirectionAndTheResultCrossAsCStrings) {
  DpiCBinding b;
  b.dpi.RegisterImport(
      CImport("length_of_input", DataTypeKind::kInt,
              {CFormal("s", DataTypeKind::kString, Direction::kInput)}));
  b.dpi.RegisterImport(
      CImport("point_output_at_text", DataTypeKind::kVoid,
              {CFormal("o", DataTypeKind::kString, Direction::kOutput)}));
  b.dpi.RegisterImport(
      CImport("shout_inout", DataTypeKind::kVoid,
              {CFormal("s", DataTypeKind::kString, Direction::kInout)}));
  b.dpi.RegisterImport(CImport("return_text", DataTypeKind::kString, {}));
  b.Bind({{"length_of_input", reinterpret_cast<void*>(&LengthOfInput)},
          {"point_output_at_text", reinterpret_cast<void*>(&PointOutputAtText)},
          {"shout_inout", reinterpret_cast<void*>(&ShoutInout)},
          {"return_text", reinterpret_cast<void*>(&ReturnText)}},
         "annex_h_08_10_strings");
  ASSERT_TRUE(b.diag.Diagnostics().empty());
  std::vector<DpiArgValue> input = {DpiArgValue::FromString("hello")};
  EXPECT_EQ(b.Call("length_of_input", input).AsInt(), 5);
  std::vector<DpiArgValue> output = {DpiArgValue::FromString("seed")};
  b.Call("point_output_at_text", output);
  EXPECT_EQ(output[0].AsString(), "from C");
  std::vector<DpiArgValue> inout = {DpiArgValue::FromString("hello")};
  b.Call("shout_inout", inout);
  EXPECT_EQ(inout[0].AsString(), "HELLO");
  std::vector<DpiArgValue> none;
  EXPECT_EQ(b.Call("return_text", none).AsString(), "returned");
}

template <typename Function>
Function ExportNamed(const char* name) {
  return reinterpret_cast<Function>(dlsym(RTLD_DEFAULT, name));
}

void Relay(const char** greeting, const char** named) {
  static std::string kept_greeting;
  static std::string kept_named;
  auto greet = ExportNamed<const char* (*)(const char*)>("greet");
  auto name_it = ExportNamed<void (*)(const char**)>("name_it");
  if (greet == nullptr || name_it == nullptr) {
    *greeting = "";
    *named = "";
    return;
  }
  const char* from_greet = greet("you");
  const char* from_name_it = nullptr;
  name_it(&from_name_it);
  const std::vector<std::string> kChurn(64, std::string(48, 'x'));
  kept_greeting = from_greet;
  kept_named = from_name_it == nullptr ? "" : from_name_it;
  *greeting = kept_greeting.c_str();
  *named = kept_named.c_str();
}

uint64_t VariableValue(SimFixture& f, std::string_view name) {
  auto* var = f.ctx.FindVariable(name);
  return var == nullptr ? ~uint64_t{0} : var->value.ToUint64();
}

TEST(DpiStringArguments, AnExportsStringResultAndOutputStayValidInC) {
  SimFixture f;
  RunWithImportsBound(
      "module top;\n"
      "  export \"DPI-C\" function greet;\n"
      "  export \"DPI-C\" function name_it;\n"
      "  import \"DPI-C\" context function void relay(output string g,\n"
      "      output string n);\n"
      "  function string greet(input string who);\n"
      "    return {\"hi \", who};\n"
      "  endfunction\n"
      "  function void name_it(output string s);\n"
      "    s = \"a string longer than any small-string buffer\";\n"
      "  endfunction\n"
      "  string g, n;\n"
      "  int ok_g, ok_n;\n"
      "  initial begin\n"
      "    relay(g, n);\n"
      "    ok_g = g == \"hi you\";\n"
      "    ok_n = n == \"a string longer than any small-string buffer\";\n"
      "  end\n"
      "endmodule\n",
      f, {{"relay", reinterpret_cast<void*>(&Relay)}},
      "annex_h_08_10_export_strings");
  EXPECT_TRUE(f.diag.Diagnostics().empty());
  EXPECT_EQ(VariableValue(f, "ok_g"), 1U);
  EXPECT_EQ(VariableValue(f, "ok_n"), 1U);
}

void SeeTerminator(const char* s) {
  SeeInC({s != nullptr && *s == '\0' ? 1 : 0});
}

TEST(DpiStringArguments, AnEmptyInputStringReachesCAsAPointerToItsTerminator) {
  SimFixture f;
  RunModuleWithC(
      "  import \"DPI-C\" function void see(input string s);\n"
      "  string empty;\n"
      "  initial begin see(\"\"); see(empty); see(\"a\"); end\n",
      f, {{"see", CAddress(&SeeTerminator)}}, "annex_h_08_10_empty");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{1, 1, 0}));
}

void LeaveInout(const char** s) {
  SeeInC({*s != nullptr && std::strcmp(*s, "kept as it was") == 0 ? 1 : 0});
}

TEST(DpiStringArguments, AnInoutCLeavesUnchangedKeepsItsValue) {
  DpiCBinding b;
  b.dpi.RegisterImport(
      CImport("leave_inout", DataTypeKind::kVoid,
              {CFormal("s", DataTypeKind::kString, Direction::kInout)}));
  b.Bind({{"leave_inout", CAddress(&LeaveInout)}}, "annex_h_08_10_left");
  ASSERT_TRUE(b.diag.Diagnostics().empty());
  SeenInC().clear();
  std::vector<DpiArgValue> inout = {DpiArgValue::FromString("kept as it was")};
  b.Call("leave_inout", inout);
  EXPECT_EQ(SeenInC(), (std::vector<long long>{1}));
  EXPECT_EQ(inout[0].AsString(), "kept as it was");
}

void PassAnInputToKeep() {
  auto rewrite = NamedExport<void (*)(const char*)>("rewrite_input");
  if (rewrite == nullptr) return;
  char text[] = "hello";
  rewrite(text);
  SeeInC({std::memcmp(text, "hello", sizeof(text)) == 0 ? 1 : 0});
}

TEST(DpiStringArguments, AnExportLeavesTheCharactersOfCsInputUnmodified) {
  SimFixture f;
  RunModuleWithC(
      "  export \"DPI-C\" function rewrite_input;\n"
      "  import \"DPI-C\" context function void pass_input();\n"
      "  string changed;\n"
      "  bit ok;\n"
      "  function void rewrite_input(input string s);\n"
      "    s.putc(0, \"J\"); s = {s, \"!\"}; changed = s;\n"
      "  endfunction\n"
      "  initial begin pass_input(); ok = changed == \"Jello!\"; end\n",
      f, {{"pass_input", CAddress(&PassAnInputToKeep)}},
      "annex_h_08_10_input_kept");
  EXPECT_EQ(SeenInC(), (std::vector<long long>{1}));
  EXPECT_EQ(DesignValue(f, "ok"), 1U);
}

void PassInouts() {
  auto change = NamedExport<void (*)(const char**)>("change_inout");
  auto keep = NamedExport<void (*)(const char**)>("keep_inout");
  if (change == nullptr || keep == nullptr) return;
  char text[] = "hello";
  const char* changed = text;
  const char* kept = text;
  change(&changed);
  SeeInC(
      {changed != text ? 1 : 0,
       changed != nullptr && std::strcmp(changed, "hello there") == 0 ? 1 : 0,
       std::memcmp(text, "hello", sizeof(text)) == 0 ? 1 : 0});
  keep(&kept);
  SeeInC({kept == text ? 1 : 0});
}

void RunInoutExports(SimFixture& f) {
  RunModuleWithC(
      "  export \"DPI-C\" function change_inout;\n"
      "  export \"DPI-C\" function keep_inout;\n"
      "  import \"DPI-C\" context function void pass_inouts();\n"
      "  function void change_inout(inout string s);\n"
      "    s = {s, \" there\"};\n"
      "  endfunction\n"
      "  function void keep_inout(inout string s); endfunction\n"
      "  initial pass_inouts();\n",
      f, {{"pass_inouts", CAddress(&PassInouts)}},
      "annex_h_08_10_export_inouts");
  ASSERT_EQ(SeenInC().size(), 4U);
}

TEST(DpiStringArguments, AnInoutAnExportChangesReachesCAsANewAddress) {
  SimFixture f;
  RunInoutExports(f);
  EXPECT_EQ(std::vector<long long>(SeenInC().begin(), SeenInC().begin() + 3),
            (std::vector<long long>{1, 1, 1}));
}

TEST(DpiStringArguments, DISABLED_AnInoutAnExportLeavesKeepsCsOwnPointer) {
  SimFixture f;
  RunInoutExports(f);
  EXPECT_EQ(SeenInC().back(), 1);
}

const char* NextLabel() {
  static char buffer[8];
  static char last = '0';
  ++last;
  buffer[0] = 'n';
  buffer[1] = last;
  buffer[2] = '\0';
  return buffer;
}

void GiveLabel(const char** s) { *s = NextLabel(); }

TEST(DpiStringArguments, SystemVerilogKeepsItsOwnCopyOfAStringCChangesLater) {
  SimFixture f;
  RunModuleWithC(
      "  import \"DPI-C\" function void give(output string s);\n"
      "  import \"DPI-C\" function string next();\n"
      "  string a, b, c;\n"
      "  bit ok;\n"
      "  initial begin\n"
      "    give(a); b = next(); c = next();\n"
      "    ok = a == \"n1\" && b == \"n2\" && c == \"n3\";\n"
      "  end\n",
      f, {{"give", CAddress(&GiveLabel)}, {"next", CAddress(&NextLabel)}},
      "annex_h_08_10_copies");
  EXPECT_EQ(DesignValue(f, "ok"), 1U);
}

}  // namespace
