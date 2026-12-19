// The quotient and the remainder are computed and never read. Has a bug that does not depend on them.
var M: [int]int;
procedure {:entrypoint} main()
  modifies M;
{
  var x: int; var q: int; var r: int; var c: int;
  havoc x;
  q := x div 3;
  r := (x * 7) mod 13;
  M[10] := q + r;
  havoc c;
  if (c == 3) { assert M[11] == M[11] + 1; }
}
