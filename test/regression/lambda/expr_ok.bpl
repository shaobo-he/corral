// Lambdas with two bound variables and with a Boolean result, and a lambda
// that is read where it is written instead of being assigned to a variable.
procedure {:entrypoint} main()
{
  var a, b: int;
  var S: [int, int]int;
  var P: [int]bool;
  S := (lambda x: int, y: int :: x + 2 * y);
  P := (lambda x: int :: a <= x && x < a + 4);
  assert S[a, b] == a + 2 * b;
  assert P[a + 3] && !P[a + 4];
  assert (lambda x: int :: x + a)[b] == S[b + a, 0];
}
