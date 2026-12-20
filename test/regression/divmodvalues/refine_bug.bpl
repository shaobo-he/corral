// The globals start untracked, so the first counterexample reads arbitrary values for them. Refinement then
// asks which of g, k must be tracked: with only one of them the other argument of the AND is free (a value
// corrected once is wrong again, and that set counts as not enough); with both, one corrected value settles it.
var g: int;
var k: int;
function {:inline} and8(a: int, b: int): int { (if a mod 2 >= 1 && b mod 2 >= 1 then 1 else 0) + (if a mod 4 >= 2 && b mod 4 >= 2 then 2 else 0) + (if a mod 8 >= 4 && b mod 8 >= 4 then 4 else 0) + (if a mod 16 >= 8 && b mod 16 >= 8 then 8 else 0) + (if a mod 32 >= 16 && b mod 32 >= 16 then 16 else 0) + (if a mod 64 >= 32 && b mod 64 >= 32 then 32 else 0) + (if a mod 128 >= 64 && b mod 128 >= 64 then 64 else 0) + (if a mod 256 >= 128 && b mod 256 >= 128 then 128 else 0) }
procedure check() { var r, a, b: int; a := g; b := k; r := and8(a, b); if (r == 2) { assert false; } }
procedure {:entrypoint} main() modifies g, k;
{
  g := 6;
  k := 3;
  call check();
}
