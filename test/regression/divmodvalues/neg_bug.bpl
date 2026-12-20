// (-7) div 2 is -4, and (-4) mod 3 is 2, (-4) div 3 is -2.
procedure {:entrypoint} main()
{
  var a: int; var b: int; var y: int;
  assume y == 0 - 7;
  a := (y div 2) mod 3;
  b := (y div 2) div 3;
  assert !(a == 2 && b == 0 - 2);
}
