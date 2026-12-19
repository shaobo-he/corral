// As requires_ok, but the argument comes from another helper, which returns -1. Correct program.
procedure neg() returns (r: int) { r := 0 - 1; }
procedure pos(x: int) returns (r: int);
  free requires x > 0;
implementation pos(x: int) returns (r: int) { r := x; }
procedure {:entrypoint} main()
{
  var a: int; var r: int;
  call a := neg();
  call r := pos(a);
  assert false;
}
