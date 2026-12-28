#pragma once

namespace delta {

class TypeDefinitions;
class ValueScopes;
struct CompilationUnit;
struct TypeNamingTools;

void NameGivenTypes(const CompilationUnit& unit, ValueScopes& scopes,
                    const TypeDefinitions& definitions,
                    const TypeNamingTools& tools);

}  // namespace delta
