// One result is the next one's argument: y == 16 gives a == 4, b == 2.
procedure {:entrypoint} main()
{
  var a: int; var b: int; var y: int;
  a := (y div 2) div 2;
  b := (a div 2) mod 3;
  assert b != 2;
}
