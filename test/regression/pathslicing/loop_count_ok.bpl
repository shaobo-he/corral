// A counting loop; the assertion holds because of what the loop computed. Correct program.
procedure {:entrypoint} main()
{
  var i: int;
  i := 0;
  while (i < 3) { i := i + 1; }
  assert i == 3;
}
