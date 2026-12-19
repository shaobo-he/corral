// The helper's result is stored and never read. Has a bug that does not depend on it.
var M: [int]int;
procedure helper(x: int) returns (r: int) { r := (x * 7) mod 13; }
procedure {:entrypoint} main()
  modifies M;
{
  var v: int; var c: int;
  call v := helper(4);
  M[10] := v;
  havoc c;
  if (c == 3) { assert M[11] == M[11] + 1; }
}
