#pragma once

#include "simulator/svdpi.h"

using namespace delta;

struct MyType {
  int i;
};

inline bool g_copied_by_pointer_arithmetic = false;

inline void F1(svOpenArrayHandle hin, svOpenArrayHandle hout) {
  int count = svSize(hin, 1);
  auto* s = static_cast<MyType*>(svGetArrayPtr(hin));
  auto* d = static_cast<MyType*>(svGetArrayPtr(hout));

  if (s != nullptr && d != nullptr) {
    g_copied_by_pointer_arithmetic = true;
    while (count-- != 0) *d++ = *s++;
  } else {
    g_copied_by_pointer_arithmetic = false;
    int i = svLow(hin, 1);
    int j = svLow(hout, 1);
    while (i <= svHigh(hin, 1)) {
      *static_cast<MyType*>(svGetArrElemPtr1(hout, j++)) =
          *static_cast<MyType*>(svGetArrElemPtr1(hin, i++));
    }
  }
}
