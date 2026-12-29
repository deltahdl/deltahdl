module a #(parameter int N = 1);
  if (N != 0) begin : g
    a #(N + 2) u();
  end
endmodule

module top;
  a u();
endmodule
