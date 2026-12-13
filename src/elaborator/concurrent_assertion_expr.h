#pragma once

#include <cstdint>
#include <string>
#include <string_view>

namespace delta {

struct CompilationUnit;
struct Expr;
struct RtlirModule;

std::string ConcurrentAssertionExprReferencedNonStaticMember(
    const Expr* body, const RtlirModule* mod, const CompilationUnit* unit);

std::string_view ConcurrentAssertionExprReferencedChandle(
    const Expr* body, const RtlirModule* mod);

enum class FunctionArgKind : uint8_t {
  kInput,
  kOutput,
  kInout,
  kRef,
  kConstRef,
};
bool FunctionArgKindAllowedInAssertionExpr(FunctionArgKind kind);

bool FunctionEligibleInAssertionExpr(bool is_automatic, bool preserves_no_state,
                                     bool has_no_side_effects);

}  // namespace delta
