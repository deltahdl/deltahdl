#include <gtest/gtest.h>

#include <string>
#include <vector>

#include "fixture_memory_dump_run.h"
#include "fixture_memory_vcd.h"
#include "helpers_text_section.h"
#include "parser/ast_type.h"
#include "simulator/evaluation.h"
#include "simulator/variable.h"
#include "simulator/vcd_writer.h"

using namespace delta;

namespace {

std::string DeclaredType(VcdDataType type, Variable* var, MemoryVcd& dump) {
  VcdSignalSpec spec{"v", 5, var};
  spec.data_type = type;
  dump.vcd.RegisterSignal(spec);
  return TextBetween(dump.text.str(), "$var ", " ! v $end\n");
}

struct TypeMapping {
  const char* name;
  DataTypeKind kind;
  const char* declared;
};

TEST(VcdTypeMapping, ADeclaredTypeIsDumpedAsItsMappedTypeAndSize) {
  const std::vector<TypeMapping> kMappings = {
      {"bit", DataTypeKind::kBit, "reg 5"},
      {"logic", DataTypeKind::kLogic, "reg 5"},
      {"reg", DataTypeKind::kReg, "reg 5"},
      {"int", DataTypeKind::kInt, "integer 32"},
      {"integer", DataTypeKind::kInteger, "integer 32"},
      {"enum", DataTypeKind::kEnum, "integer 32"},
      {"shortint", DataTypeKind::kShortint, "reg 16"},
      {"longint", DataTypeKind::kLongint, "reg 64"},
      {"byte", DataTypeKind::kByte, "reg 8"},
      {"time", DataTypeKind::kTime, "time 64"},
      {"uwire", DataTypeKind::kUwire, "wire 5"},
  };
  for (const TypeMapping& mapping : kMappings) {
    MemoryVcd dump;
    EXPECT_EQ(DeclaredType(VcdDataTypeForDeclKind(mapping.kind),
                           dump.Holding("00000"), dump),
              mapping.declared)
        << mapping.name;
  }
}

TEST(VcdTypeMapping, ARealAnEventAndAParameterKeepTheirOwnKeywords) {
  const auto kKeyword = [](VcdDataType type, bool holds_real) {
    MemoryVcd dump;
    Variable* var = dump.Holding("00000");
    if (holds_real) var->value = MakeRealVec(dump.arena, 0.5, 64);
    const std::string kDeclared = DeclaredType(type, var, dump);
    return kDeclared.substr(0, kDeclared.find(' '));
  };
  EXPECT_EQ(kKeyword(VcdDataType::kReal, true), "real");
  EXPECT_EQ(kKeyword(VcdDataType::kNet, true), "real");
  EXPECT_EQ(kKeyword(VcdDataTypeForDeclKind(DataTypeKind::kEvent), false),
            "event");
  EXPECT_EQ(kKeyword(VcdDataType::kParameter, false), "parameter");
}

const char kEveryKindOfDeclaration[] =
    "module t;\n"
    "  typedef enum {RED, GREEN} colour_t;\n"
    "  typedef struct packed {logic [3:0] hi; logic [3:0] lo;} pair_t;\n"
    "  parameter int P = 5;\n"
    "  parameter string NAME = \"n\";\n"
    "  colour_t colour = GREEN;\n"
    "  logic [3:0] bits = 4'b1010;\n"
    "  logic one = 1'b1;\n"
    "  real ratio = 0.5;\n"
    "  pair_t pair = 8'h2c;\n"
    "  string text = \"s\";\n"
    "  wire [1:0] net = 2'b10;\n"
    "  struct {byte b; struct {int i;} inner;} rec;\n"
    "  int dyn [];\n"
    "  int assoc [int];\n"
    "  logic words [2];\n"
    "  initial begin\n"
    "    rec.b = 8'h03;\n"
    "    rec.inner.i = 9;\n"
    "    #1 $dumpvars;\n"
    "    #1;\n"
    "  end\n"
    "endmodule\n";

TEST(VcdTypeMapping, ADesignDeclaresEachVariableAsItsMappedType) {
  MemoryDumpRun run;
  run.Run(kEveryKindOfDeclaration);
  EXPECT_EQ(
      TextBetween(TextFrom(run.OnlyFile(), "$scope"), "", "$enddefinitions"),
      "$scope module t $end\n"
      "$var parameter 32 ! P $end\n"
      "$var reg 4 \" bits $end\n"
      "$var integer 32 # colour $end\n"
      "$var wire 2 $ net $end\n"
      "$var reg 1 % one $end\n"
      "$var reg 8 & pair $end\n"
      "$var real 64 ' ratio $end\n"
      "$scope fork rec $end\n"
      "$var reg 8 ( b $end\n"
      "$scope fork inner $end\n"
      "$var integer 32 ) i $end\n"
      "$upscope $end\n"
      "$upscope $end\n"
      "$upscope $end\n");
}

TEST(VcdTypeMapping, ADesignDumpsEachVariableInItsMappedForm) {
  MemoryDumpRun run;
  run.Run(kEveryKindOfDeclaration);
  EXPECT_EQ(DumpedValues(run.OnlyFile()),
            "#1\n$dumpvars\n"
            "b101 !\n"
            "b1010 \"\n"
            "b1 #\n"
            "b10 $\n"
            "1%\n"
            "b101100 &\n"
            "r0.5 '\n"
            "b11 (\n"
            "b1001 )\n"
            "$end\n"
            "#2\n");
}

}  // namespace
