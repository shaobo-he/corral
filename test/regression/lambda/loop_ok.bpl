// A lambda in a loop body that refers to the loop counter.
var M: [int]int;

procedure {:entrypoint} main()
  modifies M;
{
  var i: int;
  i := 0;
  while (i < 2)
  {
    M := (lambda x: int :: if x == i then i + 10 else M[x]);
    i := i + 1;
  }
  assert M[0] == 10 && M[1] == 11;
}
