function {:builtin "mod"} smod(a: int, b: int): int;
function {:inline} srem(a: int, b: int): int { if smod(a, b) != 0 && a < 0 then smod(a, b) - (if b < 0 then 0 - b else b) else smod(a, b) }
procedure {:entrypoint} main()
{
  var r: int; var y: int;
  r := srem(y, 4);
  assert 0 - 4 < r && r < 4;
}
