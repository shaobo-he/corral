// The same expression on the same argument twice: no value is needed.
procedure {:entrypoint} main()
{
  var a: int; var b: int; var y: int;
  a := (y div 4) mod 7;
  b := (y div 4) mod 7;
  assert a == b;
}
