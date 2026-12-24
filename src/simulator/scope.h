#pragma once

#include <cstddef>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace delta {

struct ArrayInfo;
struct AssocArrayObject;
struct DataType;
struct ModuleItem;
struct QueueObject;
struct StructTypeInfo;
struct Variable;

struct Scope {
  std::unordered_map<std::string_view, Variable*> vars;
  std::unordered_map<std::string_view, ArrayInfo*> arrays;
  std::unordered_map<std::string_view, QueueObject*> queues;
  std::unordered_map<std::string_view, AssocArrayObject*> assoc_arrays;
  std::string_view package;
  std::unordered_map<std::string_view, const DataType*> type_actuals;
  bool is_subroutine = false;
  std::unordered_map<std::string_view, std::string_view> class_types;
  std::unordered_map<std::string_view, ModuleItem*> lets;
  size_t named_scope_base = 0;
  const ModuleItem* subroutine = nullptr;
  bool outside_generate_blocks = false;
  std::unordered_map<std::string_view, const StructTypeInfo*> layouts = {};
  std::unordered_map<std::string_view, const std::vector<DataType>*>
      class_actuals = {};
  std::unordered_map<std::string_view, const Variable*> given_events = {};
};

struct FrameOwnerEntry {
  std::string_view owner;
  size_t gen_depth = 0;
};

}  // namespace delta
