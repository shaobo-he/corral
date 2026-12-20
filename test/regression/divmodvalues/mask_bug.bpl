// A mask computed in steps, as in a bounds check without a branch.
function {:inline} and4(a: int, b: int): int {
  (if a mod 2 >= 1 && b mod 2 >= 1 then 1 else 0) + (if a mod 4 >= 2 && b mod 4 >= 2 then 2 else 0) +
  (if a mod 8 >= 4 && b mod 8 >= 4 then 4 else 0) + (if a mod 16 >= 8 && b mod 16 >= 8 then 8 else 0)
}
procedure {:entrypoint} main()
{
  var m: int; var len: int; var n: int; var r: int;
  assume 0 <= len && len < 16 && 0 <= n && n < 16;
  m := (15 - (n mod 16)) div 8;
  m := m * 15;
  r := and4(len, m);
  assert r != 5;
}
