#pragma once

#include <cstddef>
#include <cstdint>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

#include "common/source_loc.h"
#include "common/type_name_marks.h"
#include "parser/ast_expr.h"

namespace delta {

enum class Direction : uint8_t {
  kNone,
  kInput,
  kOutput,
  kInout,
  kRef,
};

enum class TypeRefUse : uint8_t {
  kDeclared,
  kArgument,
};

enum class DataTypeKind : uint8_t {
  kImplicit,
  kLogic,
  kReg,
  kBit,
  kByte,
  kShortint,
  kInt,
  kLongint,
  kInteger,
  kReal,
  kShortreal,
  kTime,
  kRealtime,
  kString,
  kVoid,
  kNamed,
  kEnum,
  kStruct,
  kUnion,
  kEvent,
  kChandle,
  kWire,
  kTri,
  kWand,
  kWor,
  kTriand,
  kTrior,
  kTri0,
  kTri1,
  kTrireg,
  kSupply0,
  kSupply1,
  kUwire,
  kVirtualInterface,
};

struct EnumMember {
  std::string_view name;
  Expr* value = nullptr;
  Expr* range_start = nullptr;
  Expr* range_end = nullptr;
};

struct DataType;

struct StructMember {
  DataTypeKind type_kind = DataTypeKind::kImplicit;
  bool is_signed = false;
  bool is_rand = false;
  bool is_randc = false;
  Expr* packed_dim_left = nullptr;
  Expr* packed_dim_right = nullptr;
  std::vector<std::pair<Expr*, Expr*>> extra_packed_dims;
  std::string_view name;
  std::string_view type_name;
  std::string_view scope_name;
  Expr* init_expr = nullptr;
  std::vector<Expr*> unpacked_dims;
  size_t adopted_unpacked_dims = 0;
  std::vector<Attribute> attrs;
  const DataType* nested_type = nullptr;
  uint32_t resolved_width = 0;
  std::vector<DataType> type_params;
  std::vector<std::string_view> outer_scope_names;
  std::vector<DataType> specialized_scopes;
  bool scope_param_assignment_written = false;
  bool param_assignment_written = false;
  bool sized_as_handle = false;
  bool indexed_by_class = false;
  SourceLoc type_name_loc = {};
  std::string_view written_type_name;
  std::string_view written_scope_name;
  std::vector<std::string_view> written_outer_scope_names;
  uint32_t written_resolved_width = 0;
};

struct SpecializedScope;

struct TypeOrigin {
  std::string_view instance;
  std::string_view block;
  const SpecializedScope* specialization = nullptr;
};

struct DataType {
  DataTypeKind kind = DataTypeKind::kImplicit;
  bool is_signed = false;
  bool signing_written = false;
  bool is_packed = false;
  bool is_const = false;
  bool is_net = false;
  bool is_interconnect = false;
  bool is_tagged = false;
  bool is_soft = false;
  bool is_vectored = false;
  bool is_scalared = false;
  uint8_t charge_strength = 0;
  uint8_t drive_strength0 = 0;
  uint8_t drive_strength1 = 0;
  Expr* packed_dim_left = nullptr;
  Expr* packed_dim_right = nullptr;
  std::vector<std::pair<Expr*, Expr*>> extra_packed_dims;
  bool has_unsized_packed_dim = false;
  std::string_view type_name;
  std::string_view scope_name;
  std::vector<std::string_view> outer_scope_names;
  bool scope_param_assignment_written = false;
  std::string_view modport_name;
  std::string_view enum_base_name;

  DataTypeKind enum_base_kind = DataTypeKind::kImplicit;
  std::vector<std::pair<Expr*, Expr*>> enum_array_dims;

  Expr* type_ref_expr = nullptr;
  std::vector<EnumMember> enum_members;
  std::vector<StructMember> struct_members;
  std::vector<DataType> type_params;

  std::string_view param_arg_name;

  SourceLoc decl_loc;
  SourceLoc name_loc = {};
  TypeOrigin origin;

  DataTypeKind net_keyword = DataTypeKind::kImplicit;

  bool names_unpacked_array = false;

  bool param_assignment_written = false;
  std::vector<DataType> specialized_scopes;
  std::vector<Expr*> operand_unpacked_dims;
  const Expr* written_type_ref = nullptr;
  const DataType* specialized_from = nullptr;
  bool operand_dims_taken = false;
  bool taken_through_port = false;
  TypeRefUse type_ref_use = TypeRefUse::kDeclared;
  Expr* enum_base_name_dim_left = nullptr;
  Expr* enum_base_name_dim_right = nullptr;
  bool names_class = false;
};

struct ParameterValue {
  std::variant<std::int64_t, double> held;
  std::uint32_t width_taken = 0;
  std::vector<std::uint64_t> high_words = {};

  bool operator==(const ParameterValue&) const = default;
};

struct SpecializedScope {
  std::vector<ParameterValue> values;
  std::vector<DataType> types;
};

inline std::string_view FirstNameOf(std::string_view type_name) {
  return type_name.substr(0, type_name.find_first_of(kTypeNameMarks));
}

inline std::string_view DeclaredNameOf(std::string_view name) {
  return name.contains(kSecondNameMark)
             ? name
             : name.substr(0, name.find(kOwnNameMark));
}

struct FunctionArg {
  Direction direction = Direction::kNone;
  bool is_const = false;
  bool is_ref_static = false;
  bool is_default = false;
  DataType data_type;
  std::string_view name;
  Expr* default_value = nullptr;
  std::string_view default_text;
  std::vector<Expr*> unpacked_dims;
  bool is_untyped = false;
};

}  // namespace delta
