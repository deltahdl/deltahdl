#pragma once

#include <vector>

namespace delta {

struct CovergroupDecl;
struct DataType;
struct Expr;
struct FunctionArg;
struct ModuleItem;
struct Stmt;

using WrittenNames = std::vector<Expr*>;

void CollectWrittenNames(Expr* e, WrittenNames& names);

void CollectWrittenNames(const DataType& type, WrittenNames& names);

void CollectWrittenNames(const std::vector<FunctionArg>& formals,
                         WrittenNames& names);

void CollectWrittenNames(const Stmt& stmt, WrittenNames& names);

WrittenNames NamesWrittenInItem(const ModuleItem& item);

WrittenNames NamesWrittenAsNets(const ModuleItem& item);

WrittenNames NamesWrittenInAssertion(const ModuleItem& item);

WrittenNames NamesWrittenInCovergroup(const CovergroupDecl& group);

}  // namespace delta
