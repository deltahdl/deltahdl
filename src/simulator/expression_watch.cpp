#include "simulator/expression_watch.h"

#include <algorithm>
#include <cstddef>
#include <functional>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

#include "simulator/class_object.h"
#include "simulator/evaluation.h"
#include "simulator/lowerer_always_comb.h"
#include "simulator/sim_context.h"
#include "simulator/stmt_exec_internal.h"
#include "simulator/variable.h"

namespace delta {

namespace {

struct ReadStorage {
  std::vector<Variable*> variables;
  std::vector<const ClassTypeInfo*> classes;
  ClassObject* own_object = nullptr;
};

template <typename T>
void AddOnce(T* item, std::vector<T*>& items) {
  if (std::ranges::find(items, item) == items.end()) items.push_back(item);
}

void AddWatchedName(std::string_view name, SimContext& ctx,
                    ReadStorage& storage) {
  if (Variable* var = ctx.FindVariable(name)) {
    AddOnce(var, storage.variables);
    return;
  }
  const std::size_t kScope = name.rfind("::");
  AddOnce(ctx.FindClassType(name.substr(0, kScope))
              ->StaticPropertyDeclarer(name.substr(kScope + 2)),
          storage.classes);
}

void AddMemberOfMethodsClass(std::string_view name, SimContext& ctx,
                             ReadStorage& storage) {
  const ClassTypeInfo* owner =
      ctx.CurrentMethodClass()->StaticPropertyOwner(name);
  if (owner != nullptr) {
    AddOnce(owner, storage.classes);
  } else {
    storage.own_object = ctx.CurrentThis();
  }
}

ReadStorage StorageReadBy(const Expr* expr, SimContext& ctx) {
  std::unordered_set<std::string> reads;
  CollectExprAndStaticReads(expr, ctx, reads);
  ReadStorage storage;
  std::erase_if(reads, [&ctx, &storage](const std::string& name) {
    if (!ClassMemberHides(name, ctx)) return false;
    AddMemberOfMethodsClass(name, ctx, storage);
    return true;
  });
  for (std::string_view name : WatchedNames(reads, ctx)) {
    AddWatchedName(name, ctx, storage);
  }
  return storage;
}

}  // namespace

void WatchReadsOf(const Expr* expr, const Variable* besides, SimContext& ctx,
                  const std::function<bool()>& changed) {
  ReadStorage storage = StorageReadBy(expr, ctx);
  std::erase(storage.variables, besides);
  for (Variable* var : storage.variables) var->AddWatcher(changed);
  for (const ClassTypeInfo* cls : storage.classes) {
    cls->AddStaticWatcher(changed);
  }
  if (storage.own_object != nullptr) storage.own_object->AddWatcher(changed);
}

}  // namespace delta
