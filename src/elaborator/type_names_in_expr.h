#pragma once

#include <functional>

namespace delta {

struct DataType;
struct Expr;

template <typename Node, typename Type>
struct TypeNameVisitor {
  std::function<bool(Node&)> name;
  std::function<void(Type&)> type;
};

DataType TypeNamedByExpr(const Expr& name);

void VisitTypeNamesIn(const Expr* e,
                      const TypeNameVisitor<const Expr, const DataType>& visit);

void VisitTypeNamesIn(Expr* e, const TypeNameVisitor<Expr, DataType>& visit);

}  // namespace delta
