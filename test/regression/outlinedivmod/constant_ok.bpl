// A right-hand side without variables. Correct program: (300 mod 256) div 4 is 11.
procedure {:entrypoint} main()
{
  var x: int;
  x := (300 mod 256) div 4;
  if (x != 11) { assert false; }
}
