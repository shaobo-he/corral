// Mirror of loop_ok.bpl with an assertion that does not hold: the second
// iteration writes 11 at address 1.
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
  assert M[1] == 10;
}
