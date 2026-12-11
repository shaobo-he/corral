// A helper whose loop never exits for the argument it gets; its result is never read. Correct program.
procedure wait(n: int) returns (r: int) { r := 0; while (r != n) { r := r + 2; } }
procedure {:entrypoint} main()
{
  var v: int;
  call v := wait(3);
  assert false;
}
