#ifndef DELTA_SIMULATOR_COVERGROUP_ITEM_CLASS_H_
#define DELTA_SIMULATOR_COVERGROUP_ITEM_CLASS_H_

namespace delta {

class SimContext;
struct ClassTypeInfo;
struct CoverageSpecOrOption;
struct CovergroupInstance;

class InItemClass {
 public:
  InItemClass(const ClassTypeInfo* cls, SimContext& ctx);
  ~InItemClass();
  InItemClass(const InItemClass&) = delete;
  InItemClass& operator=(const InItemClass&) = delete;

 private:
  SimContext& ctx_;
};

const ClassTypeInfo* ClassDeclaringItem(const CovergroupInstance& inst,
                                        const CoverageSpecOrOption& item);

const ClassTypeInfo* ClassDeclaringEvent(const CovergroupInstance& inst);

}  // namespace delta

#endif
