#pragma once

namespace delta {

class DiagEngine;
struct CompilationUnit;
struct ModuleDecl;

// Reports each call of a function with an output, inout or non-const ref
// formal written where §13.4 forbids one: in an event expression, in a
// procedural continuous assignment, or in an expression outside every
// procedural statement, such as a continuous assignment, a declaration's
// initializer or a port connection. This walks one design element.
void ReportRestrictedCallsInElement(const ModuleDecl& decl,
                                    const CompilationUnit& unit,
                                    DiagEngine& diag);

// The same for each package and for the compilation unit, with their classes.
void ReportRestrictedCallsOutsideElements(const CompilationUnit& unit,
                                          DiagEngine& diag);

}  // namespace delta
