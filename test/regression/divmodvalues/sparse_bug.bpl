// x & (x - 1) == 0 holds for few x: 12 < x < 20 leaves 16, whose low four bits are 0.
function {:inline} and4(a: int, b: int): int {
  (if a mod 2 >= 1 && b mod 2 >= 1 then 1 else 0) + (if a mod 4 >= 2 && b mod 4 >= 2 then 2 else 0) +
  (if a mod 8 >= 4 && b mod 8 >= 4 then 4 else 0) + (if a mod 16 >= 8 && b mod 16 >= 8 then 8 else 0)
}
procedure {:entrypoint} main()
{
  var r: int; var x: int;
  assume 12 < x && x < 20;
  r := and4(x, x - 1);
  assume r == 0;
  assert x != 16;
}
