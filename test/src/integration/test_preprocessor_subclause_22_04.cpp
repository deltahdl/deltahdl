#include <gtest/gtest.h>
#include <unistd.h>

#include <filesystem>
#include <string>
#include <utility>

#include "common/types.h"
#include "fixture_preprocessor.h"
#include "helpers_next_module_directives.h"
#include "helpers_reported_error.h"
#include "helpers_temp_file.h"
#include "preprocessor/preprocessor.h"

using namespace delta;
namespace fs = std::filesystem;

struct IncludeTestDir {
  fs::path dir;

  IncludeTestDir() {
    dir =
        fs::temp_directory_path() / ("delta_test_" + std::to_string(getpid()));
    fs::create_directories(dir);
  }

  ~IncludeTestDir() { fs::remove_all(dir); }

  fs::path WriteFile(const std::string& rel_path, const std::string& content) {
    auto full = dir / rel_path;
    fs::create_directories(full.parent_path());
    SeedFile(full.string(), content);
    return full;
  }
};

TEST(Preprocessor, Include_DoubleQuote_ContentInsertion) {
  IncludeTestDir tmp;
  tmp.WriteFile("defs.svh", "wire w;\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile(tmp.dir / "top.sv",
                           "`include \"defs.svh\"\nmodule m; endmodule\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("wire w;"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
}

TEST(Preprocessor, Include_AngleBracket_SearchesIncludeDirs) {
  IncludeTestDir tmp;
  auto sub = tmp.dir / "lib";
  fs::create_directories(sub);
  tmp.WriteFile("lib/std_defs.svh", "parameter P = 1;\n");

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back(sub.string());
  auto fid =
      f.mgr.AddFile("<test>", "`include <std_defs.svh>\nmodule m; endmodule\n");
  Preprocessor pp(f.mgr, f.diag, std::move(cfg));
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("parameter P = 1;"), std::string::npos);
}

TEST(Preprocessor, Include_AngleBracket_SearchesPastAnIncludeDirWithoutIt) {
  IncludeTestDir tmp;
  auto first = tmp.dir / "first";
  auto second = tmp.dir / "second";
  fs::create_directories(first);
  fs::create_directories(second);
  tmp.WriteFile("second/std_defs.svh", "parameter Q = 2;\n");

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back(first.string());
  cfg.include_dirs.push_back(second.string());
  auto fid =
      f.mgr.AddFile("<test>", "`include <std_defs.svh>\nmodule m; endmodule\n");
  Preprocessor pp(f.mgr, f.diag, std::move(cfg));
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("parameter Q = 2;"), std::string::npos);
}

TEST(Preprocessor, Include_AngleBracket_DoesNotSearchSourceDir) {
  IncludeTestDir tmp;

  tmp.WriteFile("local.svh", "wire local_wire;\n");

  PreprocFixture f;
  auto fid =
      f.mgr.AddFile((tmp.dir / "top.sv").string(), "`include <local.svh>\n");
  Preprocessor pp(f.mgr, f.diag, {});
  pp.Preprocess(fid);

  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot find include file 'local.svh'", 1, ""));
}

TEST(Preprocessor, Include_AbsolutePath_DoubleQuote) {
  IncludeTestDir tmp;
  auto inc = tmp.WriteFile("abs.svh", "logic x;\n");

  PreprocFixture f;
  auto src = "`include \"" + inc.string() + "\"\n";
  auto result = Preprocess(src, f);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("logic x;"), std::string::npos);
}

TEST(Preprocessor, Include_AbsolutePath_AngleBracket_Error) {
  IncludeTestDir tmp;
  auto inc = tmp.WriteFile("abs.svh", "logic x;\n");

  PreprocFixture f;
  auto src = "`include <" + inc.string() + ">\n";
  Preprocess(src, f);

  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "absolute path not allowed with angle-bracket "
                            "`include",
                            1, "22.4"));
}

TEST(Preprocessor, Include_RelativeToSourceDir) {
  IncludeTestDir tmp;
  fs::create_directories(tmp.dir / "sub");
  tmp.WriteFile("sub/header.svh", "wire h;\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "sub" / "top.sv").string(),
                           "`include \"header.svh\"\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("wire h;"), std::string::npos);
}

struct WorkingDirectoryAt {
  fs::path previous;

  explicit WorkingDirectoryAt(const fs::path& dir)
      : previous(fs::current_path()) {
    fs::current_path(dir);
  }

  ~WorkingDirectoryAt() { fs::current_path(previous); }
};

TEST(Preprocessor, Include_DoubleQuote_SearchesWorkingDirectory) {
  IncludeTestDir tmp;
  tmp.WriteFile("46-inc.svh", "`define FROM_INC 10\n");
  WorkingDirectoryAt cwd(tmp.dir);

  PreprocFixture f;
  auto fid = f.mgr.AddFile("46.sv", "`include \"46-inc.svh\"\n`FROM_INC\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("10"), std::string::npos);
}

TEST(Preprocessor, Include_AngleBracket_DoesNotSearchWorkingDirectory) {
  IncludeTestDir tmp;
  tmp.WriteFile("local.svh", "wire local_wire;\n");
  WorkingDirectoryAt cwd(tmp.dir);

  PreprocFixture f;
  auto fid = f.mgr.AddFile("top.sv", "`include <local.svh>\n");
  Preprocessor pp(f.mgr, f.diag, {});
  pp.Preprocess(fid);

  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot find include file 'local.svh'", 1, ""));
}

TEST(Preprocessor, Include_IncludeDirs_SearchOrder) {
  IncludeTestDir tmp;
  fs::create_directories(tmp.dir / "dir_a");
  fs::create_directories(tmp.dir / "dir_b");
  tmp.WriteFile("dir_a/order.svh", "wire from_a;\n");
  tmp.WriteFile("dir_b/order.svh", "wire from_b;\n");

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back((tmp.dir / "dir_a").string());
  cfg.include_dirs.push_back((tmp.dir / "dir_b").string());
  auto fid = f.mgr.AddFile("<test>", "`include \"order.svh\"\n");
  Preprocessor pp(f.mgr, f.diag, std::move(cfg));
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());

  EXPECT_NE(result.find("wire from_a;"), std::string::npos);
  EXPECT_EQ(result.find("wire from_b;"), std::string::npos);
}

TEST(Preprocessor, Include_NestedIncludes) {
  IncludeTestDir tmp;
  tmp.WriteFile("inner.svh", "wire inner;\n");
  tmp.WriteFile("outer.svh", "`include \"inner.svh\"\nwire outer;\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`include \"outer.svh\"\nmodule m; endmodule\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("wire inner;"), std::string::npos);
  EXPECT_NE(result.find("wire outer;"), std::string::npos);
  EXPECT_NE(result.find("module m;"), std::string::npos);
}

TEST(Preprocessor, Include_MaxDepthExceeded) {
  IncludeTestDir tmp;

  tmp.WriteFile("self.svh", "`include \"self.svh\"\n");

  PreprocFixture f;
  auto fid =
      f.mgr.AddFile((tmp.dir / "top.sv").string(), "`include \"self.svh\"\n");
  Preprocessor pp(f.mgr, f.diag, {});
  pp.Preprocess(fid);

  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "include depth exceeds maximum of 15", 1, ""));
}

TEST(Preprocessor, Include_FileNotFound) {
  PreprocFixture f;
  Preprocess("`include \"no_such_file.svh\"\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot find include file 'no_such_file.svh'", 1,
                            ""));
}

TEST(Preprocessor, Include_CommentAfterFilename_OK) {
  PreprocFixture f;
  Preprocess("`include \"/dev/null\" // this is a comment\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Preprocessor, Include_WhitespaceAfterFilename_OK) {
  PreprocFixture f;
  Preprocess("`include \"/dev/null\"   \n", f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Preprocessor, Include_NonCommentTextAfterFilename_Error) {
  IncludeTestDir tmp;
  tmp.WriteFile("ok.svh", "wire w;\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`include \"ok.svh\" wire extra;\n");
  Preprocessor pp(f.mgr, f.diag, {});
  pp.Preprocess(fid);

  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "only whitespace or a comment may follow `include "
                            "filename",
                            1, "22.4"));
}

TEST(Preprocessor, Include_ShortOrSlashTextAfterFilename_Error) {
  for (const char* trailing : {";", "/x"}) {
    PreprocFixture f;
    Preprocess(std::string("`include \"/dev/null\" ") + trailing + "\n", f);
    EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                              "only whitespace or a comment may follow "
                              "`include filename",
                              1, "22.4"))
        << trailing;
  }
}

TEST(Preprocessor, Include_MacroExpansionInFilename) {
  PreprocFixture f;
  auto result = Preprocess(
      "`define NULL_FILE \"/dev/null\"\n"
      "`include `NULL_FILE\n"
      "module m; endmodule\n",
      f);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("module m;"), std::string::npos);
}

TEST(Preprocessor, Include_InsideIfdef_Active) {
  PreprocFixture f;
  auto result = Preprocess(
      "`define HAVE_INC\n"
      "`ifdef HAVE_INC\n"
      "`include \"/dev/null\"\n"
      "`endif\n"
      "module m; endmodule\n",
      f);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("module m;"), std::string::npos);
}

TEST(Preprocessor, Include_AnywhereInSource) {
  IncludeTestDir tmp;
  tmp.WriteFile("port_list.svh", "input a, output b\n");
  tmp.WriteFile("body.svh", "assign b = a;\n");

  PreprocFixture f;
  auto fid =
      f.mgr.AddFile((tmp.dir / "top.sv").string(),
                    "module m(\n`include \"port_list.svh\"\n);\n`include "
                    "\"body.svh\"\nendmodule\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("input a, output b"), std::string::npos);
  EXPECT_NE(result.find("assign b = a;"), std::string::npos);
}

TEST(Preprocessor, Include_BlockCommentAfterFilename_OK) {
  PreprocFixture f;
  Preprocess("`include \"/dev/null\" /* block comment */\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Preprocessor, Include_SourceDirBeforeIncludeDirs) {
  IncludeTestDir tmp;
  fs::create_directories(tmp.dir / "src_dir");
  fs::create_directories(tmp.dir / "inc_dir");
  tmp.WriteFile("src_dir/priority.svh", "wire from_src;\n");
  tmp.WriteFile("inc_dir/priority.svh", "wire from_inc;\n");

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back((tmp.dir / "inc_dir").string());
  auto fid = f.mgr.AddFile((tmp.dir / "src_dir" / "top.sv").string(),
                           "`include \"priority.svh\"\n");
  Preprocessor pp(f.mgr, f.diag, std::move(cfg));
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());

  EXPECT_NE(result.find("wire from_src;"), std::string::npos);
  EXPECT_EQ(result.find("wire from_inc;"), std::string::npos);
}

TEST(Preprocessor, Include_DefinedMacrosAvailableAfterInclude) {
  IncludeTestDir tmp;
  tmp.WriteFile("macros.svh", "`define WIDTH 8\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`include \"macros.svh\"\n"
                           "logic [`WIDTH-1:0] data;\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find('8'), std::string::npos);
}

TEST(Preprocessor, Include_FromMacroBodyExpansion) {
  IncludeTestDir tmp;
  tmp.WriteFile("via_macro.svh", "wire via_macro;\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`define DO_INCLUDE `include \"via_macro.svh\"\n"
                           "`DO_INCLUDE\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("wire via_macro;"), std::string::npos);
}

TEST(Preprocessor, Include_TwoMacroUsagesOnOneLineAreTwoIncludes) {
  IncludeTestDir tmp;
  tmp.WriteFile("first.svh", "wire first_included;\n");
  tmp.WriteFile("second.svh", "wire second_included;\n");

  PreprocFixture f;
  auto fid =
      f.mgr.AddFile((tmp.dir / "top.sv").string(),
                    "`define DO_INCLUDE(FN) `include FN\n"
                    "`DO_INCLUDE(\"first.svh\") `DO_INCLUDE(\"second.svh\")\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("wire first_included;"), std::string::npos);
  EXPECT_NE(result.find("wire second_included;"), std::string::npos);
}

TEST(Preprocessor, Include_DoubleQuote_FallsBackToIncludeDirs) {
  IncludeTestDir tmp;
  fs::create_directories(tmp.dir / "inc");
  tmp.WriteFile("inc/fallback.svh", "wire fallback;\n");

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back((tmp.dir / "inc").string());

  auto fid = f.mgr.AddFile("<test>", "`include \"fallback.svh\"\n");
  Preprocessor pp(f.mgr, f.diag, std::move(cfg));
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("wire fallback;"), std::string::npos);
}

TEST(Preprocessor, Include_DoubleQuote_SearchesPastASourceDirWithoutIt) {
  IncludeTestDir tmp;
  fs::create_directories(tmp.dir / "src");
  tmp.WriteFile("inc/common.svh", "wire from_inc;\n");

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back((tmp.dir / "inc").string());
  auto fid = f.mgr.AddFile((tmp.dir / "src" / "top.sv").string(),
                           "`include \"common.svh\"\n"
                           "`include \"nowhere.svh\"\n");
  Preprocessor pp(f.mgr, f.diag, std::move(cfg));
  auto result = pp.Preprocess(fid);

  EXPECT_NE(result.find("wire from_inc;"), std::string::npos);
  EXPECT_EQ(f.diag.Diagnostics().size(), 1U);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot find include file 'nowhere.svh'", 2, ""));
}

TEST(Preprocessor, Include_SubdirectoryRelativePath) {
  IncludeTestDir tmp;
  fs::create_directories(tmp.dir / "parts");
  tmp.WriteFile("parts/count.v", "wire count;\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`include \"parts/count.v\"\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("wire count;"), std::string::npos);
}

TEST(Preprocessor, Include_DepthBoundary_15LevelsSucceeds) {
  IncludeTestDir tmp;

  for (int i = 14; i >= 0; --i) {
    std::string name = "level_" + std::to_string(i) + ".svh";
    std::string content;
    if (i < 14) {
      content = "`include \"level_" + std::to_string(i + 1) + ".svh\"\n";
    }
    content += "wire w" + std::to_string(i) + ";\n";
    tmp.WriteFile(name, content);
  }

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`include \"level_0.svh\"\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());

  EXPECT_NE(result.find("wire w14;"), std::string::npos);
}

TEST(Preprocessor, Include_EmptyFile) {
  IncludeTestDir tmp;
  tmp.WriteFile("empty.svh", "");

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`include \"empty.svh\"\nmodule m; endmodule\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("module m;"), std::string::npos);
}

TEST(Preprocessor, Include_DirectiveStatePersistsAcrossIncludes) {
  IncludeTestDir tmp;
  tmp.WriteFile("set_timescale.svh", "`timescale 1ns / 1ps\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`include \"set_timescale.svh\"\n"
                           "module m; endmodule\n");
  Preprocessor pp(f.mgr, f.diag, {});
  pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_TRUE(NextModuleDirectives(pp, f.mgr).has_timescale);
}

TEST(Preprocessor, Include_ResetallInIncludedFile) {
  IncludeTestDir tmp;
  tmp.WriteFile("reset.svh", "`resetall\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`default_nettype none\n"
                           "`include \"reset.svh\"\n"
                           "module m; endmodule\n");
  Preprocessor pp(f.mgr, f.diag, {});
  pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());

  EXPECT_EQ(pp.DefaultNetType(), NetType::kWire);
}

TEST(Preprocessor, Include_GuardPreventsDoubleInclusion) {
  IncludeTestDir tmp;
  tmp.WriteFile("guarded.svh",
                "`ifndef GUARDED_SVH\n"
                "`define GUARDED_SVH\n"
                "wire guarded;\n"
                "`endif\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`include \"guarded.svh\"\n"
                           "`include \"guarded.svh\"\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  auto first = result.find("wire guarded;");
  EXPECT_NE(first, std::string::npos);
  EXPECT_EQ(result.find("wire guarded;", first + 1), std::string::npos);
}

TEST(Preprocessor, Include_MultipleSequentialIncludes) {
  IncludeTestDir tmp;
  tmp.WriteFile("a.svh", "wire a;\n");
  tmp.WriteFile("b.svh", "wire b;\n");
  tmp.WriteFile("c.svh", "wire c;\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`include \"a.svh\"\n"
                           "`include \"b.svh\"\n"
                           "`include \"c.svh\"\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("wire a;"), std::string::npos);
  EXPECT_NE(result.find("wire b;"), std::string::npos);
  EXPECT_NE(result.find("wire c;"), std::string::npos);
}

TEST(Preprocessor, Include_UnquotedFilename_Rejected) {
  IncludeTestDir tmp;
  tmp.WriteFile("bare.svh", "wire bare;\n");
  PreprocConfig cfg;
  cfg.include_dirs.push_back(tmp.dir.string());

  PreprocFixture f;
  Preprocess("`include bare.svh\n", f, std::move(cfg));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "`include filename must be enclosed in double "
                            "quotes or angle brackets",
                            1, "22.4"));
}

TEST(Preprocessor, Include_AbsolutePath_Missing_DoesNotFallBack) {
  IncludeTestDir tmp;
  tmp.WriteFile("decoy.svh", "wire decoy;\n");
  PreprocConfig cfg;
  cfg.include_dirs.push_back(tmp.dir.string());

  PreprocFixture f;
  Preprocess("`include \"/decoy.svh\"\n", f, std::move(cfg));
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot find include file '/decoy.svh'", 1, ""));
}

TEST(Preprocessor,
     Include_AngleBracket_RelativeSubdirResolvedUnderSearchLocation) {
  IncludeTestDir tmp;
  auto root = tmp.dir / "std_root";
  fs::create_directories(root / "parts");
  tmp.WriteFile("std_root/parts/count.v", "wire angle_count;\n");

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back(root.string());
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`include <parts/count.v>\n");
  Preprocessor pp(f.mgr, f.diag, std::move(cfg));
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("wire angle_count;"), std::string::npos);
}

TEST(Preprocessor,
     Include_MacroExpandsToAngleBracketForm_DoesNotSearchSourceDir) {
  IncludeTestDir tmp;
  tmp.WriteFile("sys.svh", "wire from_source_dir;\n");

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`define SYSHDR <sys.svh>\n"
                           "`include `SYSHDR\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto result = pp.Preprocess(fid);

  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot find include file 'sys.svh'", 2, ""));
  EXPECT_EQ(result.find("wire from_source_dir;"), std::string::npos);
}

TEST(Preprocessor, Include_FileThatCannotBeReadIsReported) {
  IncludeTestDir tmp;
  fs::create_directories(tmp.dir / "parts.svh");

  PreprocFixture f;
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "wire before;\n"
                           "`include \"parts.svh\"\n");
  Preprocessor pp(f.mgr, f.diag, {});
  pp.Preprocess(fid);

  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "cannot read include file '" +
                                (tmp.dir / "parts.svh").string() +
                                "': Is a directory",
                            2, ""));
}

TEST(Preprocessor, Include_BothFormsInSameFile) {
  IncludeTestDir tmp;
  auto lib = tmp.dir / "lib";
  fs::create_directories(lib);
  tmp.WriteFile("local.svh", "wire local_w;\n");
  tmp.WriteFile("lib/system.svh", "wire system_w;\n");

  PreprocFixture f;
  PreprocConfig cfg;
  cfg.include_dirs.push_back(lib.string());
  auto fid = f.mgr.AddFile((tmp.dir / "top.sv").string(),
                           "`include \"local.svh\"\n"
                           "`include <system.svh>\n");
  Preprocessor pp(f.mgr, f.diag, std::move(cfg));
  auto result = pp.Preprocess(fid);

  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(result.find("wire local_w;"), std::string::npos);
  EXPECT_NE(result.find("wire system_w;"), std::string::npos);
}

TEST(Preprocessor, Include_TextBeforeDirective_Error) {
  PreprocFixture f;
  Preprocess("wire a; `include \"/dev/null\"\n", f);
  EXPECT_TRUE(ReportedError(f.diag.Diagnostics(),
                            "may precede `include on its line", 1, "22.4"));
}

TEST(Preprocessor, Include_BlockCommentBeforeDirective_OK) {
  PreprocFixture f;
  Preprocess("/* lead */ `include \"/dev/null\"\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
}

namespace {

bool TrailingTextReported(const PreprocFixture& f, int line) {
  return ReportedError(f.diag.Diagnostics(),
                       "only whitespace or a comment may follow `include "
                       "filename",
                       line, "22.4");
}

std::string PreprocessAngle(const std::string& src, PreprocFixture& f) {
  IncludeTestDir tmp;
  auto sub = tmp.dir / "lib";
  fs::create_directories(sub);
  tmp.WriteFile("lib/h.svh", "parameter P = 1;\n");
  PreprocConfig cfg;
  cfg.include_dirs.push_back(sub.string());
  auto fid = f.mgr.AddFile("<test>", src);
  Preprocessor pp(f.mgr, f.diag, std::move(cfg));
  return pp.Preprocess(fid);
}

}  // namespace

TEST(Preprocessor, Include_SecondIncludeOnTheSameLine_Error) {
  PreprocFixture f;
  Preprocess("`include \"/dev/null\" `include \"/dev/null\"\n", f);
  EXPECT_TRUE(TrailingTextReported(f, 1));
}

TEST(Preprocessor, Include_OneIncludePerLine_OK) {
  PreprocFixture f;
  Preprocess("`include \"/dev/null\"\n`include \"/dev/null\"\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Preprocessor, Include_AngleBracket_TextAfterFilename_Error) {
  PreprocFixture f;
  PreprocessAngle("`include <h.svh> wire extra;\n", f);
  EXPECT_TRUE(TrailingTextReported(f, 1));
}

TEST(Preprocessor, Include_AngleBracket_CommentAfterFilename_OK) {
  PreprocFixture f;
  auto out = PreprocessAngle("`include <h.svh> // trailing\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("parameter P = 1;"), std::string::npos) << out;
}

TEST(Preprocessor, DISABLED_Include_BlockCommentThenTextAfterFilename_Error) {
  PreprocFixture f;
  Preprocess("`include \"/dev/null\" /* c */ wire extra;\n", f);
  EXPECT_TRUE(TrailingTextReported(f, 1));
}

TEST(Preprocessor, Include_TwoBlockCommentsAfterFilename_OK) {
  PreprocFixture f;
  Preprocess("`include \"/dev/null\" /* a */ /* b */\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Preprocessor, Include_BlockCommentClosingOnALaterLineThenText_OK) {
  PreprocFixture f;
  auto out = Preprocess(
      "`include \"/dev/null\" /* opens\n"
      " closes */ wire after;\n",
      f);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("wire after;"), std::string::npos) << out;
}

TEST(Preprocessor, Include_BlockCommentClosingOnTheDirectiveLine_OK) {
  PreprocFixture f;
  Preprocess("/* opens\n closes */ `include \"/dev/null\"\n", f);
  EXPECT_FALSE(f.diag.HasErrors());
}

TEST(Preprocessor, Include_DoubleQuote_WorkingDirectoryOutsideSourceDir) {
  IncludeTestDir tmp;
  fs::create_directories(tmp.dir / "cwd");
  tmp.WriteFile("cwd/only_in_cwd.svh", "`define FROM_CWD 21\n");
  tmp.WriteFile("src/a.sv",
                "`include \"only_in_cwd.svh\"\nint v = `FROM_CWD;\n");
  WorkingDirectoryAt cwd(tmp.dir / "cwd");

  PreprocFixture f;
  auto fid = f.mgr.AddFile(
      "../src/a.sv", "`include \"only_in_cwd.svh\"\nint v = `FROM_CWD;\n");
  Preprocessor pp(f.mgr, f.diag, {});
  auto out = pp.Preprocess(fid);
  EXPECT_FALSE(f.diag.HasErrors());
  EXPECT_NE(out.find("int v = 21;"), std::string::npos) << out;
}
