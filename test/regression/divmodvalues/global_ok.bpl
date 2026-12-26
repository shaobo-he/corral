var g: int;
var h: int;
procedure check() { if (g + 5 * h != 7) { assert false; } }
procedure {:entrypoint} main() modifies g, h;
{
  var y: int;
  assume y == 7;
  g := (y mod 100) mod 5;
  h := (y mod 100) div 5;
  call check();
}
