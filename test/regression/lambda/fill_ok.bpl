// A lambda expression assigned to a map. Corral expands it before it
// generates verification conditions, as Boogie does.
var M: [int]int;

procedure {:entrypoint} main()
  modifies M;
{
  var i: int;
  M[3] := 7;
  M := (lambda x: int :: if 10 <= x && x < 20 then 0 else M[x]);
  assume 10 <= i && i < 20;
  assert M[i] == 0;
  assert M[3] == 7;
}
