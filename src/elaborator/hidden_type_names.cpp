#include "elaborator/hidden_type_names.h"

#include <string_view>
#include <vector>

#include "elaborator/type_name_walk.h"
#include "elaborator/type_naming.h"
#include "elaborator/value_scopes.h"

namespace delta {

namespace {

class HiddenTypeNames : public TypeNaming {
 public:
  using TypeNaming::TypeNaming;

  void Name(const TypeDefinitions& definitions) {
    for (const TypeDefinition& definition : definitions.All()) {
      reader_ = &definition;
      VisitAgain();
      Visit(&definition);
    }
  }

 private:
  bool IsMistaken(std::string_view name,
                  const NamedType& named) const override {
    const NameScope* declared = Walk().DeclaredFor(name, *reader_->scope);
    return declared != nullptr && declared != named.scope;
  }

  bool IsReachedBy(const std::vector<std::string_view>& path) const override {
    return !path.empty();
  }

  const TypeDefinition* reader_ = nullptr;
};

}  // namespace

void NameHiddenTypes(const TypeDefinitions& definitions,
                     const TypeNamingTools& tools) {
  HiddenTypeNames(tools).Name(definitions);
}

}  // namespace delta
