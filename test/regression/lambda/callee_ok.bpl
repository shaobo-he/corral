// A lambda in a called procedure. It refers to the procedure's parameters
// and to a global map, and the procedure is called twice.
var M: [int]int;

procedure fill(lo: int, hi: int)
  modifies M;
{
  M := (lambda x: int :: if lo <= x && x < hi then 0 else M[x]);
}

procedure {:entrypoint} main()
  modifies M;
{
  var i: int;
  M[3] := 7;
  M[22] := 5;
  M[30] := 9;
  call fill(10, 20);
  call fill(25, 35);
  assume 10 <= i && i < 20;
  assert M[i] == 0;
  assert M[30] == 0;
  assert M[3] == 7 && M[22] == 5;
}
