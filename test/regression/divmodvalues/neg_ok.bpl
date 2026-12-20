// The remainder is never negative, also for a negative divisor or dividend.
procedure {:entrypoint} main()
{
  var a: int; var b: int; var y: int;
  a := (y div 2) mod (0 - 3);
  b := ((0 - y) div 2) mod 5;
  assert 0 <= a && a < 3 && 0 <= b;
}
