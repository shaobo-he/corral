// A helper's result is stored and read back through a second pointer that the path makes equal to the
// first. Correct program: the value read is 7, never 8.
var M: [int]int;
procedure seven() returns (r: int) { r := 7; }
procedure {:entrypoint} main()
  modifies M;
{
  var p: int; var q: int; var v: int;
  havoc p; havoc q;
  call v := seven();
  M[p] := v;
  assume q == p;
  if (M[q] == 8) { assert false; }
}
