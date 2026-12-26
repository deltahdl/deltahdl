#pragma once

#include <cstddef>
#include <string>
#include <string_view>
#include <vector>

struct WeakReferencePlace {
  std::string before;
  std::string inside;
  std::string path;
};

inline std::vector<WeakReferencePlace> WeakReferencePlaces() {
  const std::string kW = "weak_reference #(C) w";
  const std::string kHolder = "class K; " + kW + "; endclass\n";
  const std::string kStruct = "typedef struct { " + kW + "; } s_t;\n";
  const std::string kLeaf = "module leaf; " + kW + "; endmodule\n";
  const std::string kIfc = "interface ifc; " + kW + "; endinterface\n";
  return {
      {"", kW + ";", "w"},
      {"", kW + " [2];", "w[1]"},
      {"", kW + " [2][3];", "w[1][2]"},
      {"", kW + " [] = new[2];", "w[1]"},
      {"", kW + " [$] = '{null, null};", "w[1]"},
      {"", kW + " [string];", "w[\"a\"]"},
      {"typedef weak_reference #(C) r_t;\n", "r_t w [2];", "w[1]"},
      {kHolder, "K k = new;", "k.w"},
      {kHolder + "class L; K k = new; endclass\n", "L l = new;", "l.k.w"},
      {kHolder, "K k [2];\n  initial k[1] = new;", "k[1].w"},
      {"class K; static " + kW + "; endclass\n", "", "K::w"},
      {"class K; static " + kW + "; endclass\n", "K k = new;", "k.w"},
      {"class K; " + kW + " [2]; endclass\n", "K k = new;", "k.w[1]"},
      {"class K; " + kW + " [$] = '{null, null}; endclass\n", "K k = new;",
       "k.w[1]"},
      {"typedef weak_reference #(C) r_t;\nclass K; r_t w; endclass\n",
       "K k = new;", "k.w"},
      {kStruct, "s_t s;", "s.w"},
      {kStruct, "s_t s [2];", "s[1].w"},
      {kStruct + "class K; s_t s; endclass\n", "K k = new;", "k.s.w"},
      {"package p; import cp::*; " + kW + "; endpackage\n", "", "p::w"},
      {"", "if (1) begin : g " + kW + "; end", "g.w"},
      {"", "if (1) begin : g " + kW + " [2]; end", "g.w[1]"},
      {"", "for (genvar i = 0; i < 2; i++) begin : g " + kW + "; end",
       "g[1].w"},
      {kLeaf, "leaf i ();", "i.w"},
      {kLeaf, "leaf i [2] ();", "i[1].w"},
      {"", "initial begin : b static " + kW + "; end", "b.w"},
      {"", "task tk; static " + kW + "; endtask\n  initial tk;", "tk.w"},
      {"", kW + ";", "top.w"},
      {"", kW + ";", "$root.top.w"},
      {kIfc, "ifc i ();", "i.w"},
      {kIfc, "ifc i ();\n  virtual ifc v = i;", "v.w"},
  };
}

inline std::vector<WeakReferencePlace> WeakReferenceTypes() {
  const std::string kType = "weak_reference #(C)";
  const std::string kTypedef = "typedef " + kType + " r_t;";
  const std::string kPackage = "package p; import cp::*; " + kTypedef +
                               " class K; r_t w; endclass endpackage\n";
  return {
      {"", "var type(t) w;", "w"},
      {"", kTypedef + " typedef r_t s_t; s_t w;", "w"},
      {kPackage, "p::r_t w [2];", "w[1]"},
      {kPackage, "p::K k = new;", "k.w"},
      {"class K; " + kTypedef + " typedef r_t s_t; s_t w; endclass\n",
       "K k = new;", "k.w"},
      {kTypedef + "\ntypedef struct { r_t w; } s_t;\n", "s_t s;", "s.w"},
      {"class K #(type P = int); P w; endclass\n",
       "K #(" + kType + ") k = new;", "k.w"},
      {"class K #(type P = " + kType + "); P w [2]; endclass\n", "K k = new;",
       "k.w[1]"},
      {"class K #(type P = " + kType + ", type Q = P); Q w; endclass\n",
       "K k = new;", "k.w"},
      {kTypedef + "\npackage q; typedef int r_t; class K #(type P = int); P w; "
                  "endclass endpackage\n",
       "q::K #(r_t) k = new;", "k.w"},
      {"class K #(type P = int); static P w; endclass\n", "",
       "K #(" + kType + ")::w"},
      {"class B #(type P = int); P w; endclass\n"
       "class K #(type Q = int) extends B #(Q); endclass\n",
       "K #(" + kType + ") k = new;", "k.w"},
      {"module leaf #(type P = int); P w; endmodule\n",
       "leaf #(" + kType + ") i ();", "i.w"},
  };
}

inline std::vector<WeakReferencePlace> WeakReferencePlacesAndTypes() {
  std::vector<WeakReferencePlace> all = WeakReferencePlaces();
  const std::vector<WeakReferencePlace> kTypes = WeakReferenceTypes();
  all.insert(all.end(), kTypes.begin(), kTypes.end());
  return all;
}

inline std::string WithPath(std::string text, const std::string& path) {
  constexpr std::string_view kMark = "{w}";
  for (std::size_t at = text.find(kMark); at != std::string::npos;
       at = text.find(kMark, at + path.size())) {
    text.replace(at, kMark.size(), path);
  }
  return text;
}

inline std::string AtPlace(const WeakReferencePlace& place,
                           const std::string& steps) {
  const bool kInPackage = place.before.starts_with("package p;");
  const std::string kClass = "class C; int x = 7; endclass";
  const std::string kDeclared =
      kInPackage ? "package cp; " + kClass + " endpackage\nimport cp::*;\n"
                 : kClass + "\n";
  return kDeclared + place.before +
         "module top;\n  C o, z;\n  weak_reference #(C) t;\n  " + place.inside +
         "\n  initial begin\n    #1 o = new;\n    t = new(o);\n" +
         WithPath(steps, place.path) + "  end\nendmodule\n";
}
