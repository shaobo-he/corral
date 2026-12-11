// The helper may only be entered with a positive argument and the path gives it a non-positive one.
// Correct program: the assertion after the call is never reached.
procedure pos(x: int) returns (r: int);
  free requires x > 0;
implementation pos(x: int) returns (r: int) { r := x; }
procedure {:entrypoint} main()
{
  var v: int; var r: int;
  havoc v;
  assume v <= 0;
  call r := pos(v);
  assert false;
}
