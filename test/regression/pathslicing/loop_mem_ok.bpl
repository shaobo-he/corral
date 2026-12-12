// A loop that may stop at any time writes cells other than the one the condition reads. Correct program.
var M: [int]int;
procedure {:entrypoint} main()
  modifies M;
{
  var i: int;
  M[2] := 1;
  i := 10;
  while (*) { M[i] := 0; i := i + 1; }
  if (M[2] == 0) { assert false; }
}
