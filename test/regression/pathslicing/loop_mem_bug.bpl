// A loop that may stop at any time writes the cell the condition reads. Has a bug after three iterations.
var M: [int]int;
procedure {:entrypoint} main()
  modifies M;
{
  var i: int;
  M[2] := 1;
  i := 0;
  while (*) { M[i] := 0; i := i + 1; }
  if (M[2] == 0) { assert false; }
}
