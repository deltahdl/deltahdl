#pragma once

#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

#include "fixture_elaborator.h"
#include "helpers_reported_error.h"

namespace delta {

struct ArrayMethodPlace {
  const char* where;
  std::string_view array;
  std::string_view source;
};

inline constexpr ArrayMethodPlace kArrayMethodPlaces[] = {
    {.where = "module procedure",
     .array = "a",
     .source = "module t;\n  {D}\n  initial begin\n    automatic int k;\n"
               "    {S}\n  end\nendmodule\n"},
    {.where = "module function",
     .array = "a",
     .source = "module t;\n  {D}\n  function automatic void f();\n    int k;\n"
               "    {S}\n  endfunction\nendmodule\n"},
    {.where = "module task",
     .array = "a",
     .source = "module t;\n  {D}\n  task automatic f();\n    int k;\n"
               "    {S}\n  endtask\nendmodule\n"},
    {.where = "generate block",
     .array = "a",
     .source =
         "module t;\n  if (1) begin : g\n    {D}\n    initial begin\n"
         "      automatic int k;\n      {S}\n    end\n  end\nendmodule\n"},
    {.where = "interface",
     .array = "a",
     .source = "interface i;\n  {D}\n  initial begin\n    automatic int k;\n"
               "    {S}\n  end\nendinterface\nmodule t;\n  i u();\n"
               "endmodule\n"},
    {.where = "program",
     .array = "a",
     .source = "program t;\n  {D}\n  initial begin\n    automatic int k;\n"
               "    {S}\n  end\nendprogram\n"},
    {.where = "checker",
     .array = "a",
     .source = "checker c;\n  {D}\n  final begin\n    automatic int k;\n"
               "    {S}\n  end\nendchecker\nmodule t;\n  c u();\nendmodule\n"},
    {.where = "package function",
     .array = "a",
     .source = "package p;\n  {D}\n  function automatic void f();\n    int k;\n"
               "    {S}\n  endfunction\nendpackage\nmodule t;\nendmodule\n"},
    {.where = "package variable, by its scoped name",
     .array = "p::a",
     .source = "package p;\n  {D}\nendpackage\nmodule t;\n  initial begin\n"
               "    automatic int k;\n    {S}\n  end\nendmodule\n"},
    {.where = "compilation-unit function",
     .array = "a",
     .source = "{D}\nfunction automatic void f();\n  int k;\n  {S}\n"
               "endfunction\nmodule t;\nendmodule\n"},
    {.where = "compilation-unit variable, through $unit",
     .array = "$unit::a",
     .source = "{D}\nmodule t;\n  initial begin\n    automatic int k;\n"
               "    {S}\n  end\nendmodule\n"},
    {.where = "class method",
     .array = "a",
     .source = "class C;\n  {D}\n  function void f();\n    int k;\n    {S}\n"
               "  endfunction\nendclass\nmodule t;\nendmodule\n"},
    {.where = "class property, through a handle",
     .array = "h.a",
     .source = "class C;\n  {D}\nendclass\nmodule t;\n  C h;\n"
               "  initial begin\n    automatic int k;\n    {S}\n  end\n"
               "endmodule\n"},
    {.where = "structure member",
     .array = "s.a",
     .source = "module t;\n  struct {\n    {D}\n  } s;\n  initial begin\n"
               "    automatic int k;\n    {S}\n  end\nendmodule\n"}};

inline std::string EveryMarkReplaced(std::string text, std::string_view mark,
                                     std::string_view by) {
  for (std::size_t at = text.find(mark); at != std::string::npos;
       at = text.find(mark, at + by.size())) {
    text.replace(at, mark.size(), by);
  }
  return text;
}

inline std::string ArrayMethodSource(const ArrayMethodPlace& place,
                                     std::string_view declared,
                                     std::string_view statement) {
  const std::string kStatement =
      EveryMarkReplaced(std::string(statement), "{A}", place.array);
  return EveryMarkReplaced(
      EveryMarkReplaced(std::string(place.source), "{D}", declared), "{S}",
      kStatement);
}

struct ArrayMethodCase {
  std::string_view declared;
  std::string_view statement;
  std::string_view message;
  std::string_view subclause;
};

inline void ExpectReportedInEveryPlace(const ArrayMethodCase& wrong) {
  for (const ArrayMethodPlace& place : kArrayMethodPlaces) {
    const std::string kSource =
        ArrayMethodSource(place, wrong.declared, wrong.statement);
    const std::string_view kBefore =
        place.source.substr(0, place.source.find("{S}"));
    const auto kLine = static_cast<std::uint32_t>(
        1 + std::count(kBefore.begin(), kBefore.end(), '\n'));
    ElabFixture f;
    ElaborateSrc(kSource, f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(), wrong.message, kLine,
                              wrong.subclause))
        << place.where << "\n"
        << kSource;
    EXPECT_EQ(f.diag.ErrorCount(), 1u) << place.where << "\n" << kSource;
  }
}

inline void ExpectAcceptedInEveryPlace(std::string_view declared,
                                       std::string_view statement) {
  for (const ArrayMethodPlace& place : kArrayMethodPlaces) {
    const std::string kSource = ArrayMethodSource(place, declared, statement);
    EXPECT_TRUE(ElabOk(kSource)) << place.where << "\n" << kSource;
  }
}

}  // namespace delta
