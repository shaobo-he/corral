// As alias_ok, but the helper really returns the value the branch needs. Has a bug.
var M: [int]int;
procedure helper(x: int) returns (r: int) { r := x + 1; }
procedure {:entrypoint} main()
  modifies M;
{
  var a: int; var v: int;
  call v := helper(4);
  M[10] := v;
  havoc a; assume a == 10;
  if (M[a] == 5) { assert false; }
}
