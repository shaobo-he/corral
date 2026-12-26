// An expression with one operation is inlined as without the option.
procedure {:entrypoint} main()
{
  var x: int; var y: int;
  x := y mod 4;
  assert x < 4;
}
