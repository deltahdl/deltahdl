#pragma once

namespace delta {

struct AssocArrayObject;
struct Expr;
struct Logic4Vec;
class SimContext;
class Arena;

AssocArrayObject* ElementAssocAt(AssocArrayObject* outer, const Logic4Vec& idx,
                                 bool allocate, Arena& arena);

AssocArrayObject* ElementAssocOfSelect(const Expr* sel, SimContext& ctx,
                                       Arena& arena, bool allocate);

}  // namespace delta
