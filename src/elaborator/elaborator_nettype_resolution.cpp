#include <algorithm>
#include <format>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/const_eval.h"
#include "elaborator/elaborator.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/net_data_type.h"
#include "elaborator/nettype_resolution_lookup.h"
#include "elaborator/resolution_function_body.h"
#include "elaborator/subroutine_names.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_class.h"
#include "parser/ast_module.h"
#include "parser/ast_type.h"

namespace delta {

std::string_view Elaborator::HomePackageOf(const ModuleItem* item) const {
  for (const PackageDecl* pkg : unit_->packages) {
    if (std::ranges::find(pkg->items, item) != pkg->items.end())
      return pkg->name;
  }
  return {};
}

std::string_view Elaborator::UnresolvedNettypeOf(const DataType& type) const {
  if (type.kind != DataTypeKind::kNamed) return {};
  auto nettype = nettype_names_.find(NamedTypeKey(type));
  if (nettype == nettype_names_.end() ||
      nettype_resolve_funcs_.count(*nettype) != 0)
    return {};
  return *nettype;
}

DataType Elaborator::InHomePackage(const DataType& type,
                                   std::string_view home) const {
  DataType scoped = type;
  if (!home.empty() && type.scope_name.empty() &&
      typedefs_.count(std::string(home) + "::" + std::string(type.type_name)) !=
          0)
    scoped.scope_name = home;
  return scoped;
}

bool Elaborator::ResolutionTypesMatch(const UnpackedArrayType& nettype,
                                      const UnpackedArrayType& written,
                                      const ScopeMap& constants) const {
  return UnpackedArrayTypesMatch(nettype, written, ArrayTables(), constants,
                                 [&](const DataType& a, const DataType& b) {
                                   return DataTypesMatch(a, b, constants);
                                 })
      .value_or(true);
}

static const ModuleItem* ClassTypedefOf(const NettypeResolutionTarget& target,
                                        const DataType& type) {
  if (target.cls == nullptr || type.kind != DataTypeKind::kNamed ||
      !type.scope_name.empty())
    return nullptr;
  for (const ClassMember* member : target.cls->members) {
    if (member->kind == ClassMemberKind::kTypedef &&
        member->name == type.type_name)
      return member->typedef_item;
  }
  return nullptr;
}

UnpackedArrayType Elaborator::FunctionSideType(
    const DataType& written, std::vector<Expr*> dims,
    const NettypeResolutionTarget& target) const {
  const ModuleItem* typedef_item = ClassTypedefOf(target, written);
  if (typedef_item == nullptr) {
    return WithTypedefDims(InHomePackage(written, HomePackageOf(target.fn)),
                           std::move(dims), ArrayTables());
  }
  dims.insert(dims.end(), typedef_item->unpacked_dims.begin(),
              typedef_item->unpacked_dims.end());
  return WithTypedefDims(typedef_item->typedef_type, std::move(dims),
                         ArrayTables());
}

NettypeResolutionSig Elaborator::ResolutionSignature(
    const ModuleItem& item, const NettypeResolutionTarget& target,
    const ScopeMap& constants) const {
  const ModuleItem& fn = *target.fn;
  const UnpackedArrayType kNettype =
      WithTypedefDims(InHomePackage(item.typedef_type, HomePackageOf(&item)),
                      {}, ArrayTables());
  NettypeResolutionSig sig;
  sig.return_type_matches_nettype = ResolutionTypesMatch(
      kNettype, FunctionSideType(fn.return_type, {}, target), constants);
  sig.is_automatic = true;
  sig.single_input_argument = fn.func_args.size() == 1;
  sig.argument_is_input = true;
  sig.argument_is_dynamic_array = true;
  sig.argument_element_type_matches = true;
  if (!sig.single_input_argument) return sig;
  const FunctionArg& arg = fn.func_args[0];
  sig.argument_is_input = arg.direction == Direction::kInput;
  UnpackedArrayType written =
      FunctionSideType(arg.data_type, arg.unpacked_dims, target);
  sig.argument_is_dynamic_array =
      !written.dims.empty() &&
      UnpackedDimKind(written.dims.front(), ArrayTables()) ==
          UnpackedKind::kDynamic;
  if (!sig.argument_is_dynamic_array) return sig;
  written.dims.erase(written.dims.begin());
  sig.argument_element_type_matches =
      ResolutionTypesMatch(kNettype, written, constants);
  return sig;
}

static std::string NettypeTypeWording(std::string_view data_type_name,
                                      std::string_view before_name) {
  if (data_type_name.empty()) return "the nettype's data type";
  return std::format("{}'{}'", before_name, data_type_name);
}

static std::string NettypeResolutionRuleMessage(
    NettypeResolutionRule rule, std::string_view func_name,
    std::string_view nettype_name, std::string_view data_type_name) {
  std::string prefix =
      std::format("resolution function '{}' of user-defined nettype '{}' ",
                  func_name, nettype_name);
  switch (rule) {
    case NettypeResolutionRule::kReturnType:
      return prefix + "shall have a return type of " +
             NettypeTypeWording(data_type_name, "");
    case NettypeResolutionRule::kArgumentCount:
      return prefix + "shall take a single input argument";
    case NettypeResolutionRule::kArgumentDirection:
      return prefix +
             "shall take a single input argument, and this one is not "
             "declared input";
    case NettypeResolutionRule::kArgumentIsDynamicArray:
      return prefix +
             "shall take an argument whose type is a dynamic array, not a "
             "fixed-size array, a queue, an associative array or a single "
             "value";
    case NettypeResolutionRule::kArgumentElementType:
      return prefix + "needs a dynamic array argument whose elements are of " +
             NettypeTypeWording(data_type_name, "type ");
    case NettypeResolutionRule::kAutomaticLifetime:
      return prefix +
             "has to be automatic, or else keep no state from one call to the "
             "next";
    default:
      return prefix + "shall be a static class method";
  }
}

static std::string ResolutionFunctionText(const ModuleItem& item) {
  if (item.nettype_resolve_scope == nullptr)
    return std::string(item.nettype_resolve_func);
  return NettypeScopeText(*item.nettype_resolve_scope) +
         "::" + std::string(item.nettype_resolve_func);
}

static std::optional<std::string> UnusableResolutionTarget(
    const ModuleItem& item, const NettypeResolutionTarget& target) {
  if (target.scope_named_nothing) {
    return std::format(
        "resolution function of user-defined nettype '{}' names unknown "
        "package or class '{}'",
        item.name, NettypeScopeText(*item.nettype_resolve_scope));
  }
  const std::string kPrefix =
      std::format("resolution function '{}' of user-defined nettype '{}' ",
                  ResolutionFunctionText(item), item.name);
  if (target.fn == nullptr) return kPrefix + "does not exist";
  if (target.fn->kind == ModuleItemKind::kTaskDecl)
    return kPrefix + "names a task, not a function";
  if (target.fn->kind == ModuleItemKind::kDpiImport) {
    return kPrefix + (target.fn->dpi_is_task
                          ? "names a task, not a function"
                          : "names an imported DPI function, not a "
                            "SystemVerilog function declaration");
  }
  return std::nullopt;
}

void Elaborator::CheckNettypeResolutionFunction(
    const ModuleItem* item, const SubroutineNameScope& where,
    const ScopeMap& constants) {
  NettypeResolutionTarget target =
      FindNettypeResolutionFunction(item, where, typedefs_);
  if (std::optional<std::string> unusable =
          UnusableResolutionTarget(*item, target)) {
    diag_.Error(item->loc, *unusable, Subclause("6.6.7"));
    return;
  }
  CheckResolutionFunctionBody(target.fn, diag_);
  NettypeResolutionSig sig = ResolutionSignature(*item, target, constants);
  sig.is_class_method = target.is_class_method;
  sig.is_static_method = target.is_static_method;
  NettypeResolutionRule rule = ValidateNettypeResolutionFunction(sig);
  if (rule == NettypeResolutionRule::kConforming) return;
  diag_.Error(item->loc,
              NettypeResolutionRuleMessage(
                  rule, item->nettype_resolve_func, item->name,
                  item->typedef_type.kind == DataTypeKind::kNamed
                      ? std::string_view(item->typedef_type.type_name)
                      : std::string_view()),
              Subclause("6.6.7"));
}

void Elaborator::CheckUnitAndPackageNettypeResolutions() {
  auto check_among = [this](const std::vector<ModuleItem*>& items,
                            const SubroutineNameScope& where) {
    for (const ModuleItem* item : items) {
      if (item->kind == ModuleItemKind::kNettypeDecl &&
          !item->nettype_resolve_func.empty())
        CheckNettypeResolutionFunction(item, where, cu_param_scope_);
    }
  };
  for (const PackageDecl* pkg : unit_->packages) {
    check_among(pkg->items,
                {.unit = unit_, .items = {&pkg->items}, .sees_unit = false});
  }
  check_among(unit_->cu_items, {.unit = unit_, .items = {&unit_->cu_items}});
}

}  // namespace delta
