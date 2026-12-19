// The helper is entered with a positive argument. Has a bug after the call.
procedure pos(x: int) returns (r: int);
  free requires x > 0;
implementation pos(x: int) returns (r: int) { r := x; }
procedure {:entrypoint} main()
{
  var v: int; var r: int;
  havoc v;
  assume v > 3;
  call r := pos(v);
  assert false;
}
