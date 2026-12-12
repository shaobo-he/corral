// As argfix_ok, with a helper that can return its argument. Has a bug.
procedure same(x: int) returns (r: int) { r := x; }
procedure {:entrypoint} main()
{
  var v: int; var r: int;
  havoc v;
  call r := same(v);
  assume v == r;
  assert false;
}
