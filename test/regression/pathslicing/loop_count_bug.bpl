// A counting loop; the assertion fails because of what the loop computed. Has a bug.
procedure {:entrypoint} main()
{
  var i: int;
  i := 0;
  while (i < 3) { i := i + 1; }
  assert i != 3;
}
