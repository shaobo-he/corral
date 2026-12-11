// The helper's result is stored in cell 10 and then overwritten by the fill; the branch reads the filled value.
// Has a bug, and the helper's result does not matter for it.
var M: [int]int;
procedure helper(x: int) returns (r: int) { r := (x * 7) mod 13; }
procedure fill(M0: [int]int, dst: int, val: int, len: int) returns (M1: [int]int)
{
  assume (forall x: int :: dst <= x && x < dst + len ==> M1[x] == val);
  assume (forall x: int :: x < dst ==> M1[x] == M0[x]);
  assume (forall x: int :: dst + len <= x ==> M1[x] == M0[x]);
}
procedure {:entrypoint} main()
  modifies M;
{
  var v: int;
  call v := helper(4);
  M[10] := v;
  call M := fill(M, 8, 0, 8);
  if (M[10] == 0) { assert false; }
}
