#pragma once

namespace delta {

class DiagEngine;
struct Expr;

void CheckSystemCallArguments(const Expr& call, DiagEngine& diag);

}  // namespace delta
