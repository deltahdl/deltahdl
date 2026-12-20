#include "simulator/covergroup_item_class.h"

#include <algorithm>
#include <string_view>

#include "parser/ast_class.h"
#include "parser/ast_covergroup.h"
#include "simulator/class_object.h"
#include "simulator/covergroup_instance.h"
#include "simulator/sim_context.h"

namespace delta {

InItemClass::InItemClass(const ClassTypeInfo* cls, SimContext& ctx)
    : ctx_(ctx) {
  ctx.PushMethodClass(cls);
}

InItemClass::~InItemClass() { ctx_.PopMethodClass(); }

static const void* IdentityOf(const CoverageSpecOrOption& item) {
  if (item.cover_point != nullptr) return item.cover_point;
  if (item.cover_cross != nullptr) return item.cover_cross;
  return item.option.value;
}

static const CovergroupDecl* DeclaredIn(const ClassTypeInfo& cls,
                                        std::string_view name) {
  for (const ClassMember* member : cls.decl->members) {
    if (member->kind == ClassMemberKind::kCovergroup && member->name == name)
      return member->covergroup;
  }
  return nullptr;
}

static bool DeclaresItem(const ClassTypeInfo& cls, std::string_view name,
                         const CoverageSpecOrOption& item) {
  const CovergroupDecl* decl = DeclaredIn(cls, name);
  return decl != nullptr &&
         std::ranges::any_of(decl->items, [&](const CoverageSpecOrOption& own) {
           return IdentityOf(own) == IdentityOf(item);
         });
}

const ClassTypeInfo* ClassDeclaringItem(const CovergroupInstance& inst,
                                        const CoverageSpecOrOption& item) {
  const ClassTypeInfo* cls = inst.declaring_class;
  while (cls != nullptr && !DeclaresItem(*cls, inst.decl->name, item))
    cls = cls->parent;
  return cls;
}

const ClassTypeInfo* ClassDeclaringEvent(const CovergroupInstance& inst) {
  const ClassTypeInfo* cls = inst.declaring_class;
  const CovergroupDecl* decl = DeclaredIn(*cls, inst.decl->name);
  while (decl == nullptr || !decl->extends_base.empty()) {
    cls = cls->parent;
    decl = DeclaredIn(*cls, inst.decl->name);
  }
  return cls;
}

}  // namespace delta
