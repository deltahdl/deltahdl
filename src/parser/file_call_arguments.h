#pragma once

namespace delta {

class DiagEngine;
struct Expr;

void CheckFileCallArguments(const Expr& call, DiagEngine& diag);

}  // namespace delta
