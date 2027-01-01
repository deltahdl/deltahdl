#pragma once

#include <functional>
#include <string>
#include <string_view>

namespace delta {

struct DataType;
struct Expr;

bool SameExpression(const Expr* a, const Expr* b);

bool SameWriting(const DataType& a, const DataType& b);

std::string_view FirstNameOnPath(const DataType& type);

bool AnyNameIn(const DataType& type,
               const std::function<bool(std::string_view)>& holds);

std::string Spelling(const Expr& name);

}  // namespace delta
