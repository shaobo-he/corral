// A loop that may stop at any time; nothing after it reads what it wrote. Has a bug.
var M: [int]int;
procedure {:entrypoint} main()
  modifies M;
{
  var i: int; var c: int;
  i := 0;
  while (*) { M[i] := 0; i := i + 1; }
  havoc c;
  if (c == 3) { assert false; }
}
