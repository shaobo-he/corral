// A loop that never exits, then an assertion that would fail. Correct program: the assertion is never reached.
procedure {:entrypoint} main()
{
  var i: int;
  i := 0;
  while (true) { i := i + 1; }
  assert false;
}
