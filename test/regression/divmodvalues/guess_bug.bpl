// t is 1 only if i < n < 4. The solver does not know this about the two ORs: a guess for i and n that does not
// fit leaves no counterexample, and others have to be tried.
function {:inline} and3(a: int, b: int): int { (if a mod 2 >= 1 && b mod 2 >= 1 then 1 else 0) + (if a mod 4 >= 2 && b mod 4 >= 2 then 2 else 0) + (if a mod 8 >= 4 && b mod 8 >= 4 then 4 else 0) }
function {:inline} or3(a: int, b: int): int { ((a mod 8) + (b mod 8)) - and3(a, b) }
procedure {:entrypoint} main()
{
  var i, n, m, c, t: int;
  assume 0 <= i && i < 8 && 0 <= n && n < 8;
  m := or3(i, n);
  c := or3(m, (n - i) - 1);
  t := (7 - c) div 4;
  if (t != 0) { assert t != 1; }
}
