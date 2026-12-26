// An expression with a function the search cannot evaluate: handled as without the option.
function shift(a: int, b: int): int;
procedure {:entrypoint} main()
{
  var r: int; var y: int;
  r := (shift(y, 2) div 2) mod 4;
  assert r != 1;
}
