#pragma once

namespace delta {

class TypeDefinitions;
struct TypeNamingTools;

void NameHiddenTypes(const TypeDefinitions& definitions,
                     const TypeNamingTools& tools);

}  // namespace delta
