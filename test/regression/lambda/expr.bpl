// Mirror of expr_ok.bpl with an assertion that does not hold: a + 4 is
// outside the range the Boolean lambda describes.
procedure {:entrypoint} main()
{
  var a: int;
  var P: [int]bool;
  P := (lambda x: int :: a <= x && x < a + 4);
  assert P[a + 4];
}
