// A choice among divisions, as a shift by a variable amount is written: s == 1, y == 10 gives 5.
procedure {:entrypoint} main()
{
  var r: int; var s: int; var y: int;
  assume 1 <= s && s < 3;
  r := (if s == 0 then y mod 16 else (if s == 1 then (y mod 16) div 2 else (y mod 16) div 4));
  assert r != 5;
}
