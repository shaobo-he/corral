// The remainder decides the branch. Has a bug: 31 mod 7 is 3.
procedure {:entrypoint} main()
{
  var x: int; var r: int;
  x := 31;
  r := x mod 7;
  if (r == 3) { assert false; }
}
