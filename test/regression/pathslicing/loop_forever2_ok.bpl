// The loop that never exits is inside a helper whose result is never read. Correct program.
procedure spin(x: int) returns (r: int) { r := x; while (true) { r := r + 1; } }
procedure {:entrypoint} main()
{
  var v: int;
  call v := spin(1);
  assert false;
}
