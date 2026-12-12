// A map is defined cell by cell from a value that is fixed only afterwards, by reading the map. The path
// needs the helper to return 0, and it returns 1. Correct program.
procedure one() returns (r: int) { r := 1; }
procedure {:entrypoint} main()
{
  var v: int; var r: int; var N: [int]int;
  havoc v; havoc N;
  call r := one();
  assume (forall x: int :: x == 0 ==> N[x] == v + r);
  assume v == N[0];
  assert false;
}
