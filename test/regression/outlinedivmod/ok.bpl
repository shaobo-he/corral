// The remainder decides the branch. Correct program: 30 mod 7 is 2, not 3.
procedure {:entrypoint} main()
{
  var x: int; var r: int;
  x := 30;
  r := x mod 7;
  if (r == 3) { assert false; }
}
