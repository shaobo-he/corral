// The helper's result is a write address. Correct program: the write goes to cell 2, not 5.
var M: [int]int;
procedure helper(x: int) returns (r: int) { r := x + 1; }
procedure {:entrypoint} main()
  modifies M;
{
  var p: int;
  M[5] := 3;
  call p := helper(1);
  M[p] := 7;
  assert M[5] == 3;
}
