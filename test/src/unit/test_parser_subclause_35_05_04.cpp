#include <gtest/gtest.h>

#include <string>

#include "common/source_mgr.h"
#include "elaborator/elaborator.h"
#include "fixture_diagnosed.h"
#include "fixture_parser.h"
#include "fixture_program.h"
#include "helpers_reported_error.h"
#include "lexer/lexer.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"
#include "parser/parser.h"

using namespace delta;

namespace {

TEST(FunctionDeclParsing, DpiSpecStringDpiC) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" function void foo();\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_EQ(r.cu->modules[0]->items[0]->kind, ModuleItemKind::kDpiImport);
}

TEST(FunctionDeclParsing, DpiSpecStringDpi) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI\" function void foo();\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  EXPECT_EQ(r.cu->modules[0]->items[0]->kind, ModuleItemKind::kDpiImport);
}

TEST(FunctionDeclParsing, DpiFunctionImportPure) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" pure function int pure_add(input int a, input int "
      "b);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  EXPECT_TRUE(item->dpi_is_pure);
  EXPECT_FALSE(item->dpi_is_context);
}

TEST(FunctionDeclParsing, DpiFunctionImportContext) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" context function void ctx_func();\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  EXPECT_TRUE(item->dpi_is_context);
  EXPECT_FALSE(item->dpi_is_pure);
}

TEST(FunctionDeclParsing, DpiTaskImportContext) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" context task ctx_task(input int x);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  EXPECT_TRUE(item->dpi_is_context);
  EXPECT_TRUE(item->dpi_is_task);
}

TEST(FunctionDeclParsing, DpiImportCIdentifierBesideTaskIdentifier) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" c_work = task do_work();\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  EXPECT_EQ(item->dpi_c_name, "c_work");
  EXPECT_EQ(item->name, "do_work");
  EXPECT_TRUE(item->dpi_is_task);
}

TEST(FunctionDeclParsing, DpiImportPureWithCIdentifier) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" pure c_fn = function int fn(input int a);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  EXPECT_TRUE(item->dpi_is_pure);
  EXPECT_EQ(item->dpi_c_name, "c_fn");
  EXPECT_EQ(item->name, "fn");
}

TEST(FunctionDeclParsing, DpiFuncProtoNoArgs) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" function int get_value();\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  EXPECT_TRUE(item->func_args.empty());
}

TEST(FunctionDeclParsing, DpiFuncProtoMultipleArgs) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" function int compute(\n"
      "    input int a, input int b, input int c);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 3u);
}

TEST(FunctionDeclParsing, DpiTaskProtoWithArgs) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" task run_sim(\n"
      "    input int cycles, output int result);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  EXPECT_TRUE(item->dpi_is_task);
  ASSERT_EQ(item->func_args.size(), 2u);
  EXPECT_EQ(item->func_args[0].direction, Direction::kInput);
  EXPECT_EQ(item->func_args[1].direction, Direction::kOutput);
}

TEST_F(DpiParseTest, DpiImportVoidFunctionWithCIdentifier) {
  auto* unit = Parse(
      "module m;\n"
      "  import \"DPI-C\" c_name = function void my_func();\n"
      "endmodule\n");
  ASSERT_EQ(unit->modules.size(), 1u);
  auto& items = unit->modules[0]->items;
  ASSERT_EQ(items.size(), 1u);
  EXPECT_EQ(items[0]->kind, ModuleItemKind::kDpiImport);
  EXPECT_EQ(items[0]->dpi_c_name, "c_name");
  EXPECT_EQ(items[0]->name, "my_func");
  EXPECT_FALSE(items[0]->dpi_is_task);
}

TEST_F(DpiParseTest, DpiImportCoexistsWithPackageImport) {
  auto* unit = Parse(R"(
    module m;
      import pkg::foo;
      import "DPI-C" function int c_func();
      export "DPI-C" function sv_func;
    endmodule
  )");
  ASSERT_EQ(unit->modules.size(), 1u);
  auto& items = unit->modules[0]->items;
  ASSERT_EQ(items.size(), 3u);
  EXPECT_EQ(items[0]->kind, ModuleItemKind::kImportDecl);
  EXPECT_EQ(items[1]->kind, ModuleItemKind::kDpiImport);
  EXPECT_EQ(items[2]->kind, ModuleItemKind::kDpiExport);
}

TEST_F(DpiParseTest, DpiImportTaskCapturesFormalArgName) {
  auto* unit = Parse(
      "module m;\n"
      "  import \"DPI-C\" task c_wait(int cycles);\n"
      "endmodule\n");
  ASSERT_EQ(unit->modules.size(), 1u);
  auto& items = unit->modules[0]->items;
  ASSERT_EQ(items.size(), 1u);
  EXPECT_EQ(items[0]->kind, ModuleItemKind::kDpiImport);
  EXPECT_EQ(items[0]->name, "c_wait");
  EXPECT_TRUE(items[0]->dpi_is_task);
  ASSERT_EQ(items[0]->func_args.size(), 1u);
  EXPECT_EQ(items[0]->func_args[0].name, "cycles");
}

TEST_F(DpiParseTest, DpiImportContextTaskWithCIdentifier) {
  auto* unit = Parse(
      "module m;\n"
      "  import \"DPI-C\" context c_poll = task poll_hardware(int timeout);\n"
      "endmodule\n");
  ASSERT_EQ(unit->modules.size(), 1u);
  auto& items = unit->modules[0]->items;
  ASSERT_EQ(items.size(), 1u);
  EXPECT_EQ(items[0]->kind, ModuleItemKind::kDpiImport);
  EXPECT_EQ(items[0]->dpi_c_name, "c_poll");
  EXPECT_EQ(items[0]->name, "poll_hardware");
  EXPECT_TRUE(items[0]->dpi_is_context);
  EXPECT_TRUE(items[0]->dpi_is_task);
}

TEST_F(DpiParseTest, DpiImportFunctionOmittedParameterList) {
  auto* unit = Parse(
      "module m;\n"
      "  import \"DPI-C\" function int get_seed;\n"
      "endmodule\n");
  ASSERT_EQ(unit->modules.size(), 1u);
  auto& items = unit->modules[0]->items;
  ASSERT_EQ(items.size(), 1u);
  EXPECT_EQ(items[0]->kind, ModuleItemKind::kDpiImport);
  EXPECT_EQ(items[0]->name, "get_seed");
  EXPECT_TRUE(items[0]->func_args.empty());
}

TEST_F(DpiParseTest, DpiImportCoexistsWithVarAndContAssign) {
  auto* unit = Parse(
      "module m;\n"
      "  import \"DPI-C\" function int c_func();\n"
      "  logic [7:0] data;\n"
      "  assign data = 8'hFF;\n"
      "endmodule\n");
  ASSERT_EQ(unit->modules.size(), 1u);
  auto& items = unit->modules[0]->items;
  ASSERT_EQ(items.size(), 3u);
  EXPECT_EQ(items[0]->kind, ModuleItemKind::kDpiImport);
  EXPECT_EQ(items[1]->kind, ModuleItemKind::kVarDecl);
  EXPECT_EQ(items[2]->kind, ModuleItemKind::kContAssign);
}

TEST(DpiParsing, DpiImportVoidCallbackFunction) {
  auto r = Parse(R"(
    module m;
      import "DPI-C" function void my_callback();
    endmodule
  )");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& items = r.cu->modules[0]->items;
  ASSERT_EQ(items.size(), 1u);
  EXPECT_EQ(items[0]->kind, ModuleItemKind::kDpiImport);
  EXPECT_EQ(items[0]->name, "my_callback");
  EXPECT_FALSE(items[0]->dpi_is_task);
}

TEST(DpiParsing, DpiImportWithCNameForCallback) {
  auto r = Parse(R"(
    module m;
      import "DPI-C" vpi_cb_rtn =
        function void cb_value_change(input int reason);
    endmodule
  )");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto& items = r.cu->modules[0]->items;
  ASSERT_EQ(items.size(), 1u);
  EXPECT_EQ(items[0]->dpi_c_name, "vpi_cb_rtn");
  EXPECT_EQ(items[0]->name, "cb_value_change");
}

TEST_F(DpiParseTest, ImportFunction) {
  auto* unit = Parse(R"(
    module m;
      import "DPI-C" function int add(input int a, input int b);
    endmodule
  )");
  ASSERT_EQ(unit->modules.size(), 1u);
  auto& items = unit->modules[0]->items;
  ASSERT_EQ(items.size(), 1u);
  EXPECT_EQ(items[0]->kind, ModuleItemKind::kDpiImport);
  EXPECT_EQ(items[0]->name, "add");
  EXPECT_FALSE(items[0]->dpi_is_task);
  EXPECT_FALSE(items[0]->dpi_is_pure);
  EXPECT_FALSE(items[0]->dpi_is_context);
}

TEST_F(DpiParseTest, ImportTask) {
  auto* unit = Parse(R"(
    module m;
      import "DPI-C" task do_something();
    endmodule
  )");
  ASSERT_EQ(unit->modules.size(), 1u);
  auto& items = unit->modules[0]->items;
  ASSERT_EQ(items.size(), 1u);
  EXPECT_EQ(items[0]->kind, ModuleItemKind::kDpiImport);
  EXPECT_EQ(items[0]->name, "do_something");
  EXPECT_TRUE(items[0]->dpi_is_task);
}

TEST_F(DpiParseTest, ImportWithCName) {
  auto* unit = Parse(R"(
    module m;
      import "DPI-C" c_add = function int add(input int a, input int b);
    endmodule
  )");
  ASSERT_EQ(unit->modules.size(), 1u);
  auto& items = unit->modules[0]->items;
  ASSERT_EQ(items.size(), 1u);
  EXPECT_EQ(items[0]->kind, ModuleItemKind::kDpiImport);
  EXPECT_EQ(items[0]->dpi_c_name, "c_add");
  EXPECT_EQ(items[0]->name, "add");
}

TEST(DpiParsing, MultipleDpiDeclarationsForVpiRegistration) {
  EXPECT_TRUE(ParseOk(R"(
    module m;
      import "DPI-C" context function int calltf(input string data);
      import "DPI-C" context function int compiletf(input string data);
      import "DPI-C" pure function int sizetf(input string data);
      export "DPI-C" function sv_calltf_impl;
      export "DPI-C" task sv_task_impl;
    endmodule
  )"));
}

TEST_F(DpiParseTest, DpiImportFunctionWithDefaultArgValues) {
  auto* unit = Parse(
      "module m;\n"
      "  import \"DPI-C\" function int compute(\n"
      "    int a,\n"
      "    int b = 0,\n"
      "    int c = 42\n"
      "  );\n"
      "endmodule\n");
  ASSERT_EQ(unit->modules.size(), 1u);
  auto& items = unit->modules[0]->items;
  ASSERT_EQ(items.size(), 1u);
  EXPECT_EQ(items[0]->kind, ModuleItemKind::kDpiImport);
  ASSERT_EQ(items[0]->func_args.size(), 3u);
  EXPECT_EQ(items[0]->func_args[0].default_value, nullptr);
  EXPECT_NE(items[0]->func_args[1].default_value, nullptr);
  EXPECT_NE(items[0]->func_args[2].default_value, nullptr);
}

TEST_F(DpiParseTest, MultipleDpiImportExportDeclsInOneModule) {
  auto* unit = Parse(
      "module m;\n"
      "  import \"DPI-C\" function int c_add(int a, int b);\n"
      "  import \"DPI-C\" pure function real c_sin(real x);\n"
      "  export \"DPI-C\" function sv_compute;\n"
      "  export \"DPI-C\" task sv_run;\n"
      "endmodule\n");
  ASSERT_EQ(unit->modules.size(), 1u);
  auto& items = unit->modules[0]->items;
  ASSERT_EQ(items.size(), 4u);
  EXPECT_EQ(items[0]->kind, ModuleItemKind::kDpiImport);
  EXPECT_EQ(items[0]->name, "c_add");
  EXPECT_EQ(items[1]->kind, ModuleItemKind::kDpiImport);
  EXPECT_EQ(items[1]->name, "c_sin");
  EXPECT_TRUE(items[1]->dpi_is_pure);
  EXPECT_EQ(items[2]->kind, ModuleItemKind::kDpiExport);
  EXPECT_EQ(items[2]->name, "sv_compute");
  EXPECT_FALSE(items[2]->dpi_is_task);
  EXPECT_EQ(items[3]->kind, ModuleItemKind::kDpiExport);
  EXPECT_EQ(items[3]->name, "sv_run");
  EXPECT_TRUE(items[3]->dpi_is_task);
}

TEST(FunctionDeclParsing, DpiSpecStringStoredOnImport) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" function void foo();\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_EQ(r.cu->modules[0]->items[0]->dpi_spec_string, "DPI-C");
}

TEST(FunctionDeclParsing, DpiSpecStringStoredOnExport) {
  auto r = Parse(
      "module m;\n"
      "  export \"DPI-C\" function sv_foo;\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_EQ(r.cu->modules[0]->items[0]->dpi_spec_string, "DPI-C");
}

TEST(FunctionDeclParsing, DpiSpecStringInvalidIsError) {
  SourceManager mgr;
  Arena arena;
  auto fid = mgr.AddFile("<test>",
                         "module m;\n"
                         "  import \"DPI-Q\" function void foo();\n"
                         "endmodule\n");
  GuardedDiagEngine diag(mgr);
  Lexer lexer(mgr.FileContent(fid), fid, diag);
  Parser parser(lexer, arena, diag);
  parser.Parse();
  EXPECT_TRUE(ReportedError(
      diag.Diagnostics(),
      "DPI specification string must be \"DPI-C\" or \"DPI\"", 2, "35.5.4"));
}

TEST(FunctionDeclParsing, DpiDeprecatedStringWarnsButParses) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI\" function void foo();\n"
      "endmodule\n");
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(ReportedWarning(
      r.diags,
      "\"DPI\" is deprecated and should be replaced with \"DPI-C\"; use of the "
      "\"DPI-C\" string may require changes in the DPI application's C code",
      2, "35.5.4"));
}

TEST(FunctionDeclParsing, DpiCanonicalStringEmitsNoWarning) {
  SourceManager mgr;
  Arena arena;
  auto fid = mgr.AddFile("<test>",
                         "module m;\n"
                         "  import \"DPI-C\" function void foo();\n"
                         "endmodule\n");
  GuardedDiagEngine diag(mgr);
  Lexer lexer(mgr.FileContent(fid), fid, diag);
  Parser parser(lexer, arena, diag);
  parser.Parse();
  EXPECT_FALSE(diag.HasErrors());
  EXPECT_EQ(WarningCount(diag), 0u);
}

TEST(FunctionDeclParsing, DpiImportRefArgumentIsError) {
  SourceManager mgr;
  Arena arena;
  auto fid = mgr.AddFile("<test>",
                         "module m;\n"
                         "  import \"DPI-C\" function void f(ref int x);\n"
                         "endmodule\n");
  GuardedDiagEngine diag(mgr);
  Lexer lexer(mgr.FileContent(fid), fid, diag);
  Parser parser(lexer, arena, diag);
  parser.Parse();
  EXPECT_TRUE(ReportedError(
      diag.Diagnostics(),
      "ref qualifier cannot be used in a DPI import declaration", 2, "35.5.4"));
}

TEST(FunctionDeclParsing, DpiCIdentifierWithDollarIsError) {
  SourceManager mgr;
  Arena arena;
  auto fid = mgr.AddFile("<test>",
                         "module m;\n"
                         "  import \"DPI-C\" foo$bar = function void f();\n"
                         "endmodule\n");
  GuardedDiagEngine diag(mgr);
  Lexer lexer(mgr.FileContent(fid), fid, diag);
  Parser parser(lexer, arena, diag);
  parser.Parse();
  EXPECT_TRUE(ReportedError(
      diag.Diagnostics(), "DPI c_identifier must match [a-zA-Z_][a-zA-Z0-9_]*",
      2, "35.5.4"));
}

TEST(FunctionDeclParsing, DpiExportCIdentifierWithDollarIsError) {
  SourceManager mgr;
  Arena arena;
  auto fid = mgr.AddFile("<test>",
                         "module m;\n"
                         "  export \"DPI-C\" foo$bar = function sv_f;\n"
                         "endmodule\n");
  GuardedDiagEngine diag(mgr);
  Lexer lexer(mgr.FileContent(fid), fid, diag);
  Parser parser(lexer, arena, diag);
  parser.Parse();
  EXPECT_TRUE(ReportedError(
      diag.Diagnostics(), "DPI c_identifier must match [a-zA-Z_][a-zA-Z0-9_]*",
      2, "35.5.4"));
}

TEST(FunctionDeclParsing, DpiImportMissingFunctionKeywordNames35_5_4) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" foo(input int x);\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags, "expected 'function'", 2, "35.5.4"));
}

TEST(FunctionDeclParsing, DpiExportDeprecatedStringWarns) {
  auto r = Parse(
      "module m;\n"
      "  export \"DPI\" function f;\n"
      "endmodule\n");
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(ReportedWarning(
      r.diags,
      "\"DPI\" is deprecated and should be replaced with \"DPI-C\"; use of the "
      "\"DPI-C\" string may require changes in the DPI application's C code",
      2, "35.5.4"));
}

TEST(FunctionDeclParsing, DpiImportDefaultedLinkageNameWithDollarIsError) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" function void foo$bar();\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "DPI linkage name 'foo$bar', defaulted from the "
                            "subroutine name, must match "
                            "[a-zA-Z_][a-zA-Z0-9_]*",
                            2, "35.5.4"));
}

TEST(FunctionDeclParsing, DpiExportDefaultedLinkageNameWithDollarIsError) {
  auto r = Parse(
      "module m;\n"
      "  export \"DPI-C\" function foo$bar;\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "DPI linkage name 'foo$bar', defaulted from the "
                            "subroutine name, must match "
                            "[a-zA-Z_][a-zA-Z0-9_]*",
                            2, "35.5.4"));
}

TEST(FunctionDeclParsing, DpiImportDefaultedLinkageNameFromEscapedNameIsError) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" function void \\my-task ();\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(r.diags,
                            "DPI linkage name 'my-task', defaulted from the "
                            "subroutine name, must match "
                            "[a-zA-Z_][a-zA-Z0-9_]*",
                            2, "35.5.4"));
}

TEST(FunctionDeclParsing, DpiImportExplicitCIdentifierLeavesSvNameFree) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" foo_c = function void foo$bar();\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  EXPECT_EQ(item->dpi_c_name, "foo_c");
  EXPECT_EQ(item->name, "foo$bar");
}

TEST(FunctionDeclParsing, DpiImportFunctionDynamicOverrideSpecifierIsError) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" function :initial void f();\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags,
      "a DPI import declaration cannot carry dynamic_override_specifiers; they "
      "belong on class method declarations outside interface classes",
      2, "35.5.4"));
}

TEST(FunctionDeclParsing, DpiImportTaskDynamicOverrideSpecifierIsError) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" task :final t();\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags,
      "a DPI import declaration cannot carry dynamic_override_specifiers; they "
      "belong on class method declarations outside interface classes",
      2, "35.5.4"));
}

TEST(FunctionDeclParsing, DpiImportUnnamedFormalsAccepted) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" function void f(input int, output bit [7:0]);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 2u);
  EXPECT_TRUE(item->func_args[0].name.empty());
  EXPECT_TRUE(item->func_args[1].name.empty());
}

TEST(FunctionDeclParsing, DpiImportNamedFormalSeparatesPackedFromUnpacked) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" function void f(input bit [7:0] a [0:3]);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 1u);
  const auto& arg = item->func_args[0];
  EXPECT_EQ(arg.name, "a");
  EXPECT_NE(arg.data_type.packed_dim_left, nullptr);
  EXPECT_TRUE(arg.data_type.extra_packed_dims.empty());
  ASSERT_EQ(arg.unpacked_dims.size(), 1u);
  EXPECT_NE(arg.unpacked_dims[0], nullptr);
}

TEST(FunctionDeclParsing, DpiImportUnnamedFormalKeepsBothGroupsPacked) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" function void f(input bit [7:0] [0:3]);\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  ASSERT_EQ(item->func_args.size(), 1u);
  const auto& arg = item->func_args[0];
  EXPECT_TRUE(arg.name.empty());
  EXPECT_NE(arg.data_type.packed_dim_left, nullptr);
  ASSERT_EQ(arg.data_type.extra_packed_dims.size(), 1u);
  EXPECT_TRUE(arg.unpacked_dims.empty());
}

void ExpectTwoDpiPropertiesReported(const std::string& properties) {
  SourceManager mgr;
  Arena arena;
  auto fid =
      mgr.AddFile("<test>", "module m;\n  import \"DPI-C\" " + properties +
                                " function int f();\n"
                                "endmodule\n");
  GuardedDiagEngine diag(mgr);
  Lexer lexer(mgr.FileContent(fid), fid, diag);
  Parser parser(lexer, arena, diag);
  parser.Parse();
  EXPECT_TRUE(ReportedError(
      diag.Diagnostics(),
      "an import declaration can specify one property, pure or context", 2,
      "35.5.4"));
}

TEST(FunctionDeclParsing, DpiImportWithTwoPropertiesRejected) {
  ExpectTwoDpiPropertiesReported("pure context");
}

TEST(FunctionDeclParsing, DpiImportWithTwoPropertiesReversedRejected) {
  ExpectTwoDpiPropertiesReported("context pure");
}

TEST(FunctionDeclParsing, DpiImportWithOnePropertyAccepted) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" context function int f();\n"
      "endmodule\n");
  ASSERT_NE(r.cu, nullptr);
  EXPECT_FALSE(r.has_errors);
  auto* item = r.cu->modules[0]->items[0];
  EXPECT_TRUE(item->dpi_is_context);
  EXPECT_FALSE(item->dpi_is_pure);
}

TEST(DpiParsing, DpiImportInsideClassBodyIsReportedAsADpiImport) {
  auto r = Parse(R"(
    module top;
      class C;
        import "DPI-C" function int f(input int a);
      endclass
    endmodule
  )");
  EXPECT_TRUE(ReportedError(r.diags,
                            "DPI import declaration is not allowed in class "
                            "scope",
                            4, "35.5.4"));
  EXPECT_FALSE(ReportedError(
      r.diags, "package import declaration is not allowed in class scope", 4,
      "26.3"));
}

TEST(DpiParsing, PackageImportInsideClassBodyKeepsThePackageReport) {
  auto r = Parse(R"(
    class C;
      import p::*;
    endclass
  )");
  EXPECT_TRUE(ReportedError(
      r.diags, "package import declaration is not allowed in class scope", 3,
      "26.3"));
}

void ExpectDeprecatedSpecWarning(const char* src) {
  auto r = Parse(src);
  EXPECT_FALSE(r.has_errors);
  EXPECT_TRUE(ReportedWarning(
      r.diags,
      "\"DPI\" is deprecated and should be replaced with \"DPI-C\"; use of the "
      "\"DPI-C\" string may require changes in the DPI application's C code",
      2, "35.5.4"));
}

TEST(FunctionDeclParsing, DpiDeprecatedStringOnAnImportedTaskWarns) {
  ExpectDeprecatedSpecWarning(
      "module m;\n"
      "  import \"DPI\" task t();\n"
      "endmodule\n");
}

TEST(FunctionDeclParsing, DpiDeprecatedStringOnAnExportedTaskWarns) {
  ExpectDeprecatedSpecWarning(
      "module m;\n"
      "  task t; endtask export \"DPI\" task t;\n"
      "endmodule\n");
}

TEST(DpiParsing, PackageImportInAClassTheTextEndsInIsReported) {
  auto r = Parse("class C;\n  import p::*");
  EXPECT_TRUE(ReportedError(
      r.diags, "package import declaration is not allowed in class scope", 2,
      "26.3"));
  EXPECT_TRUE(ReportedError(r.diags, "expected 'endclass'", 2, "8.3"));
}

TEST(FunctionDeclParsing, DpiImportFunctionExtendsSpecifierIsError) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" function :extends int f();\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags,
      "a DPI import declaration cannot carry dynamic_override_specifiers; they "
      "belong on class method declarations outside interface classes",
      2, "35.5.4"));
}

TEST(FunctionDeclParsing, DpiCIdentifierWithNoCharacterIsError) {
  auto r = Parse(
      "module m;\n"
      "  import \"DPI-C\" \\  = function int f();\n"
      "endmodule\n");
  EXPECT_TRUE(ReportedError(
      r.diags, "DPI c_identifier must match [a-zA-Z_][a-zA-Z0-9_]*", 2,
      "35.5.4"));
}

TEST(DpiParsing, ASpecStringWithoutItsClosingQuoteIsReported) {
  for (const char* import :
       {"import \"", "import \"DPI-C\n function int f();\nendmodule\n"}) {
    SCOPED_TRACE(import);
    auto r = Parse(std::string("module m;\n  ") + import);
    EXPECT_TRUE(
        ReportedError(r.diags, "unterminated string literal", 2, "5.9"));
    EXPECT_TRUE(ReportedError(
        r.diags, "DPI specification string must be \"DPI-C\" or \"DPI\"", 2,
        "35.5.4"));
  }
}

}  // namespace
