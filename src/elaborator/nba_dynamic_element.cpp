#include <algorithm>
#include <cstddef>
#include <format>
#include <optional>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

#include "common/diagnostic.h"
#include "elaborator/aggregate_shape.h"
#include "elaborator/design_name_lookup.h"
#include "elaborator/elaborator_helpers.h"
#include "elaborator/elaborator_validate_internal.h"
#include "elaborator/iterator_scope.h"
#include "elaborator/net_data_type.h"
#include "elaborator/unpacked_array_type.h"
#include "parser/ast_class.h"
#include "parser/ast_expr.h"
#include "parser/ast_module.h"
#include "parser/ast_stmt.h"
#include "parser/ast_type.h"

namespace delta {

namespace {

struct DeclaredShape {
  const DataType* type = nullptr;
  const std::vector<Expr*>* dims = nullptr;
};

struct PathShape {
  DataType type;
  std::vector<Expr*> dims;
  size_t next_dim = 0;
  bool dynamic_element = false;
  bool past_dynamic_element = false;
  bool class_member = false;
};

using ShapeMap = std::unordered_map<std::string_view, DeclaredShape>;

const ClassMember* FindClassProperty(const ClassDecl* cls,
                                     std::string_view name) {
  for (const ClassMember* m : cls->members)
    if (m->kind == ClassMemberKind::kProperty && m->name == name) return m;
  return nullptr;
}

const PortDecl* PortConnectedAt(const ModuleDecl& child, std::string_view name,
                                size_t position) {
  if (name.empty()) {
    return position < child.ports.size() ? &child.ports[position] : nullptr;
  }
  auto it = std::ranges::find(child.ports, name, &PortDecl::name);
  return it == child.ports.end() ? nullptr : &*it;
}

std::string_view WriteLimitedToStaticStorage(StmtKind kind) {
  if (kind == StmtKind::kNonblockingAssign) return "nonblocking assignment";
  if (kind == StmtKind::kForce || kind == StmtKind::kAssign)
    return "procedural continuous assignment";
  return {};
}

class DynamicElementWalk {
 public:
  DynamicElementWalk(const DynamicElementTables& tables,
                     const ShapeMap& module_vars, const ClassDecl* cls,
                     DiagEngine& diag)
      : tables_(tables), module_vars_(module_vars), cls_(cls), diag_(diag) {}

  void CheckItemOutsideProcedures(const ModuleItem* item) const {
    if (item->kind == ModuleItemKind::kContAssign) {
      ReportWrite(item->assign_lhs);
      ReportReads(item->assign_rhs);
      ReportReads(item->assign_delay);
    } else if (item->kind == ModuleItemKind::kNetDecl) {
      ReportReads(item->init_expr);
    } else if (item->kind == ModuleItemKind::kGateInst ||
               item->kind == ModuleItemKind::kUdpInst) {
      CheckTerminals(item);
    } else if (item->kind == ModuleItemKind::kModuleInst) {
      CheckPortConnections(*item);
    }
  }

  void CheckBody(const std::vector<FunctionArg>& formals,
                 const std::vector<Stmt*>& body) {
    BodyDeclScopes scopes(false);
    for (const auto& arg : formals) scopes.DeclareFormal(arg);
    for (const Stmt* s : body) {
      scopes.Walk(s,
                  [&](const Stmt* st) { ReportProceduralWrite(st, scopes); });
    }
  }

 private:
  void ReportProceduralWrite(const Stmt* st,
                             const BodyDeclScopes& scopes) const {
    const std::string_view kWrite = WriteLimitedToStaticStorage(st->kind);
    if (kWrite.empty() ||
        !WritesDynamicElement(st->lhs, scopes, &PathShape::dynamic_element))
      return;
    diag_.Error(st->range.start,
                std::format("{} to element of dynamically sized array", kWrite),
                Subclause("6.21"));
  }

  PathShape ShapeOf(const DataType& type, const std::vector<Expr*>& own) const {
    UnpackedArrayType whole = WithTypedefDims(type, own, tables_.shape);
    return PathShape{.type = std::move(whole.element),
                     .dims = std::move(whole.dims)};
  }

  std::optional<PathShape> ResolveName(std::string_view name,
                                       const BodyDeclScopes& scopes) const {
    if (const BodyDeclScopes::Decl* decl = scopes.Find(name))
      return ShapeOf(*decl->type, *decl->unpacked_dims);
    const ClassMember* prop =
        cls_ == nullptr ? nullptr : FindClassProperty(cls_, name);
    if (prop != nullptr) return ShapeOf(prop->data_type, prop->unpacked_dims);
    auto it = module_vars_.find(name);
    if (it == module_vars_.end()) return std::nullopt;
    return ShapeOf(*it->second.type, *it->second.dims);
  }

  std::optional<PathShape> ResolveMember(const PathShape& holder,
                                         std::string_view member) const {
    if (const ClassDecl* cls =
            FindClassDecl(holder.type.type_name, tables_.unit)) {
      const ClassMember* prop = FindClassProperty(cls, member);
      if (prop == nullptr) return std::nullopt;
      PathShape shape = ShapeOf(prop->data_type, prop->unpacked_dims);
      shape.class_member = !prop->is_static;
      shape.past_dynamic_element = holder.past_dynamic_element;
      return shape;
    }
    std::vector<std::string_view> names;
    const DataType* agg =
        FollowTypedefs(holder.type, tables_.shape.typedefs, names);
    if (agg == nullptr) return std::nullopt;
    for (const StructMember& m : agg->struct_members) {
      if (m.name != member) continue;
      PathShape shape = ShapeOf(MemberWrittenType(m), m.unpacked_dims);
      shape.dynamic_element = holder.dynamic_element;
      shape.past_dynamic_element = holder.past_dynamic_element;
      return shape;
    }
    return std::nullopt;
  }

  std::optional<PathShape> Resolve(const Expr* e,
                                   const BodyDeclScopes& scopes) const {
    if (e->kind == ExprKind::kIdentifier) return ResolveName(e->text, scopes);
    if (e->kind == ExprKind::kMemberAccess) {
      std::optional<PathShape> obj = Resolve(e->lhs, scopes);
      return obj ? ResolveMember(*obj, e->rhs->text) : std::nullopt;
    }
    if (e->kind != ExprKind::kSelect || e->base == nullptr) return std::nullopt;
    std::optional<PathShape> shape = Resolve(e->base, scopes);
    if (!shape) return std::nullopt;
    if (shape->next_dim < shape->dims.size() &&
        !IsFixedSizeUnpackedDim(shape->dims[shape->next_dim], tables_.shape)) {
      shape->dynamic_element = true;
      shape->past_dynamic_element = true;
    }
    ++shape->next_dim;
    return shape;
  }

  bool WritesDynamicElement(const Expr* e, const BodyDeclScopes& scopes,
                            bool PathShape::* judged) const {
    if (e->kind == ExprKind::kConcatenation ||
        e->kind == ExprKind::kAssignmentPattern) {
      for (const Expr* el : e->elements)
        if (WritesDynamicElement(el, scopes, judged)) return true;
      return false;
    }
    if (e->kind == ExprKind::kCast)
      return WritesDynamicElement(e->lhs, scopes, judged);
    std::optional<PathShape> shape = Resolve(e, scopes);
    return shape && (*shape).*judged;
  }

  void CheckTerminals(const ModuleItem* item) const {
    const std::vector<size_t> kDriven = PrimitiveDrivenTerminalIndices(item);
    for (size_t i = 0; i < item->gate_terminals.size(); ++i) {
      if (std::ranges::find(kDriven, i) != kDriven.end()) {
        ReportWrite(item->gate_terminals[i]);
      } else {
        ReportReads(item->gate_terminals[i]);
      }
    }
  }

  void CheckPortConnections(const ModuleItem& item) const {
    const ModuleDecl* child = FindDefinition(tables_.unit, item.inst_module);
    if (child == nullptr) return;
    for (size_t i = 0; i < item.inst_ports.size(); ++i) {
      const auto& [kName, kActual] = item.inst_ports[i];
      const PortDecl* port = PortConnectedAt(*child, kName, i);
      if (port == nullptr) continue;
      if (port->direction == Direction::kInput) {
        ReportReads(kActual);
      } else if (port->direction == Direction::kOutput ||
                 port->direction == Direction::kInout) {
        ReportWrite(kActual);
      }
    }
  }

  void ReportWrite(const Expr* target) const {
    if (target == nullptr ||
        !WritesDynamicElement(target, no_locals_,
                              &PathShape::past_dynamic_element))
      return;
    diag_.Error(target->range.start,
                "continuous assignment to element of dynamically sized array",
                Subclause("6.21"));
  }

  void ReportReads(const Expr* e) const {
    if (e == nullptr || e->kind == ExprKind::kTypeRef) return;
    if (e->kind == ExprKind::kSelect || e->kind == ExprKind::kMemberAccess) {
      std::optional<PathShape> shape = Resolve(e, no_locals_);
      if (shape && (shape->past_dynamic_element || shape->class_member)) {
        diag_.ErrorOnce(e->range.start,
                        shape->past_dynamic_element
                            ? "element of dynamically sized array referenced "
                              "outside a procedural block"
                            : "member of a class object referenced outside a "
                              "procedural block",
                        Subclause("6.21"));
        return;
      }
    }
    ForEachExprChild(e, [&](const Expr* child) {
      if (child != e->with_expr) ReportReads(child);
    });
    if (e->with_expr == nullptr) return;
    const ShapeMap kOutside = WithoutIterator(module_vars_, *e);
    DynamicElementWalk(tables_, kOutside, cls_, diag_)
        .ReportReads(e->with_expr);
  }

  const DynamicElementTables& tables_;
  const ShapeMap& module_vars_;
  const ClassDecl* cls_;
  DiagEngine& diag_;
  BodyDeclScopes no_locals_{false};
};

void CheckItemBodies(const ModuleItem* item, DynamicElementWalk& walk) {
  if (item->body != nullptr) walk.CheckBody({}, {item->body});
  walk.CheckBody(item->func_args, item->func_body_stmts);
}

ShapeMap ModuleVariableShapes(const ModuleDecl* decl) {
  ShapeMap module_vars;
  for (const ModuleItem* top : decl->items) {
    ForEachItemAndGenerateDescendant(top, [&](const ModuleItem* item) {
      if (item->kind != ModuleItemKind::kVarDecl) return;
      module_vars.emplace(item->name,
                          DeclaredShape{.type = &item->data_type,
                                        .dims = &item->unpacked_dims});
    });
  }
  for (const PortDecl& port : decl->ports) {
    module_vars.emplace(port.name, DeclaredShape{.type = &port.data_type,
                                                 .dims = &port.unpacked_dims});
  }
  return module_vars;
}

}  // namespace

void CheckDynamicElementsOutsideProcedures(const ModuleDecl* decl,
                                           const DynamicElementTables& tables,
                                           DiagEngine& diag) {
  const ShapeMap kModuleVars = ModuleVariableShapes(decl);
  const DynamicElementWalk kWalk(tables, kModuleVars, nullptr, diag);
  for (const ModuleItem* top : decl->items) {
    ForEachItemAndGenerateDescendant(top, [&](const ModuleItem* item) {
      kWalk.CheckItemOutsideProcedures(item);
    });
  }
}

void CheckDynamicElementsWrittenInBodies(const ModuleDecl* decl,
                                         const DynamicElementTables& tables,
                                         DiagEngine& diag) {
  const ShapeMap kModuleVars = ModuleVariableShapes(decl);
  DynamicElementWalk module_walk(tables, kModuleVars, nullptr, diag);
  for (const ModuleItem* top : decl->items) {
    ForEachItemAndGenerateDescendant(top, [&](const ModuleItem* item) {
      CheckItemBodies(item, module_walk);
      if (item->kind != ModuleItemKind::kClassDecl) return;
      DynamicElementWalk class_walk(tables, kModuleVars, item->class_decl,
                                    diag);
      for (const ClassMember* m : item->class_decl->members)
        if (m->method != nullptr) CheckItemBodies(m->method, class_walk);
    });
  }
}

}  // namespace delta
