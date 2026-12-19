// The callee never returns on this input, so the assertion is unreachable. Correct program.
procedure blocker(x: int) returns (r: int) { assume x > 0; r := x; }
procedure {:entrypoint} main()
{
  var r: int;
  call r := blocker(0 - 1);
  assert false;
}
