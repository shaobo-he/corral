// Mirror of callee_ok.bpl with an assertion that does not hold: neither call
// fills address 22.
var M: [int]int;

procedure fill(lo: int, hi: int)
  modifies M;
{
  M := (lambda x: int :: if lo <= x && x < hi then 0 else M[x]);
}

procedure {:entrypoint} main()
  modifies M;
{
  M[22] := 5;
  call fill(10, 20);
  call fill(25, 35);
  assert M[22] == 0;
}
