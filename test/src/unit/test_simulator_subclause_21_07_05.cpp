#include <gtest/gtest.h>

#include <string>
#include <vector>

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

}  // namespace
