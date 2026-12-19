// The path needs the helper's result to equal the helper's own argument, which never holds. Correct program.
// The argument is read only by the call, and the equation is written with it on the left.
procedure inc(x: int) returns (r: int) { r := x + 1; }
procedure {:entrypoint} main()
{
  var v: int; var r: int;
  havoc v;
  call r := inc(v);
  assume v == r;
  assert false;
}
