// Globals that have the names the outlined procedures use for their parameters and result. Correct
// program: 7 div 2 is 3 and 9 mod 4 is 1.
var r: int;
var a0: int;
procedure {:entrypoint} main()
  modifies r, a0;
{
  var x: int; var y: int; var z: int;
  r := 7;
  a0 := 9;
  havoc z;
  x := (r + z - z) div 2;
  y := (a0 + z - z) mod 4;
  if (x != 3) { assert false; }
  if (y != 1) { assert false; }
}
