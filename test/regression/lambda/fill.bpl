// Mirror of fill_ok.bpl with an assertion that does not hold: the lambda
// leaves the map as it was outside the filled range.
var M: [int]int;

procedure {:entrypoint} main()
  modifies M;
{
  M[3] := 7;
  M := (lambda x: int :: if 10 <= x && x < 20 then 0 else M[x]);
  assert M[3] == 0;
}
