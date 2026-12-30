#pragma once

#include <functional>
#include <unordered_set>

namespace delta {

struct DataType;
struct Expr;

template <typename Node, typename Type>
struct TypeNameVisitor {
  std::function<void(Node& name, bool is_prefix)> name;
  std::function<void(Node*)> argument;
  std::function<void(Type&)> type;
};

DataType TypeNamedByExpr(const Expr& name);

void KeepPartsNamedIn(const Expr& e, std::unordered_set<const Expr*>& parts);

void VisitTypeNamesIn(const Expr* e,
                      const TypeNameVisitor<const Expr, const DataType>& visit);

void VisitTypeNamesIn(Expr* e, const TypeNameVisitor<Expr, DataType>& visit);

}  // namespace delta
