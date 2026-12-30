#pragma once

#include <functional>
#include <string_view>

namespace delta {

class DiagEngine;
struct ModuleDecl;
struct ModuleItem;

bool AssertionItemDeclares(const ModuleItem* item, std::string_view name);

void ReportAssertionUnresolved(
    const ModuleDecl* decl,
    const std::function<bool(std::string_view)>& declared, DiagEngine& diag);

}  // namespace delta
