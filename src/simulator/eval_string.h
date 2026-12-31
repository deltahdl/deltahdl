#pragma once

#include <cstdint>

#include "common/types.h"

namespace delta {

struct Expr;
struct Variable;
class SimContext;
class Arena;

bool TryEvalStringMethodCall(const Expr* expr, SimContext& ctx, Arena& arena,
                             Logic4Vec& out);

Logic4Vec StripStringZeros(const Logic4Vec& packed, Arena& arena);

Logic4Vec StoredString(const Logic4Vec& value, Arena& arena);

void StringWriteByte(Variable* var, uint32_t idx, uint8_t byte_val,
                     Arena& arena);

bool NamesStringProperty(const Expr* e, SimContext& ctx);

bool NamesAString(const Expr* e, SimContext& ctx);

bool TryEvalStringMethodWithoutParens(const Expr* access, SimContext& ctx,
                                      Arena& arena, Logic4Vec& out);

bool TryWriteStringPropertyChar(const Expr* lhs, const Logic4Vec& rhs_val,
                                SimContext& ctx, Arena& arena);

}  // namespace delta
