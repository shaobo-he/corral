// Needs the expression itself: a remainder by 4 is below 4.
procedure {:entrypoint} main()
{
  var x: int; var y: int;
  x := (y div 4) mod 4;
  assert x < 4;
}
