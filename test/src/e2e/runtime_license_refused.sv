`pragma protect begin_protected
`pragma protect runtime_license=(library="./runtime_license_refused.so", entry="check_license", feature="run", match=42)
module licensed;
  initial $display("ran");
endmodule
`pragma protect end_protected
