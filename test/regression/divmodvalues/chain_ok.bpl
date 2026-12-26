// ((y div 2) div 2) * 4 is y less its remainder by 4. (The remainder alone is one operation and is
// inlined as without the option.)
procedure {:entrypoint} main()
{
  var a: int; var b: int; var y: int;
  a := (y div 2) div 2;
  b := y mod 4;
  assert a * 4 + b == y;
}
