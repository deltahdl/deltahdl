#pragma once

#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "common/types.h"
#include "fixture_simulator.h"
#include "simulator/class_object.h"

using namespace delta;

inline ClassTypeInfo* MakeClassType(
    SimFixture& f, std::string_view name,
    const std::vector<std::string_view>& props) {
  auto* info = f.arena.Create<ClassTypeInfo>();
  info->name = name;
  for (auto p : props) {
    info->properties.push_back({p, 32, false});
  }
  f.ctx.RegisterClassType(name, info);
  return info;
}

inline std::pair<uint64_t, ClassObject*> MakeObj(SimFixture& f,
                                                 ClassTypeInfo* type) {
  ClassObject& obj = f.ctx.AdoptClassObject(std::make_unique<ClassObject>());
  obj.type = type;
  for (const auto& p : type->properties) {
    obj.properties[std::string(p.name)] = MakeLogic4VecVal(f.arena, p.width, 0);
  }
  return {obj.handle, &obj};
}
