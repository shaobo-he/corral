// The result goes to a global that the search does not track at first; a callee uses it.
var g: int;
var h: int;
procedure check() { if (g == 2 && h == 1) { assert false; } }
procedure {:entrypoint} main() modifies g, h;
{
  var y: int;
  g := (y mod 100) mod 5;
  h := (y mod 100) div 5;
  call check();
}
