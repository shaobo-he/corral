// An expression with one operation is inlined as without the option: the remainder is 3 for y == 3.
procedure {:entrypoint} main()
{
  var x: int; var y: int;
  x := y mod 4;
  assert x != 3;
}
