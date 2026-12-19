// As addr_ok, but the write goes to cell 5. Has a bug.
var M: [int]int;
procedure helper(x: int) returns (r: int) { r := x + 1; }
procedure {:entrypoint} main()
  modifies M;
{
  var p: int;
  M[5] := 3;
  call p := helper(4);
  M[p] := 7;
  assert M[5] == 3;
}
