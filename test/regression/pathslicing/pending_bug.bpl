// As pending_ok, with a helper that returns 0. Has a bug.
procedure zero() returns (r: int) { r := 0; }
procedure {:entrypoint} main()
{
  var v: int; var r: int; var N: [int]int;
  havoc v; havoc N;
  call r := zero();
  assume (forall x: int :: x == 0 ==> N[x] == v + r);
  assume v == N[0];
  assert false;
}
