// The same with a precondition that does not hold at the call.
var G: int;
procedure boogie_si_record_int(x: int);
  free requires G == 1;
procedure helper()
{
  call boogie_si_record_int(1);
}
procedure {:entrypoint} main()
  modifies G;
{
  G := 0;
  call helper();
  assert false;
}
