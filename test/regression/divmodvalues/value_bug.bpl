// The result is 3 for y == 12.
procedure {:entrypoint} main()
{
  var x: int; var y: int;
  x := (y div 4) mod 4;
  assert x != 3;
}
