// The helper's result reaches the branch only through memory. Correct program.
var M: [int]int;
procedure helper(x: int) returns (r: int) { r := x + 1; }
procedure {:entrypoint} main()
  modifies M;
{
  var a: int; var v: int;
  call v := helper(1);
  M[10] := v;
  havoc a; assume a == 10;
  if (M[a] == 5) { assert false; }
}
