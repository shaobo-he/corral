procedure {:entrypoint} main()
{
  var e: bool; var f: bool; var y: int;
  e := (y div 2) mod 2 == 0;
  f := ((y + 4) div 2) mod 2 == 0;
  assert e == f;
}
