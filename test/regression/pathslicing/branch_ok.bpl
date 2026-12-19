// A helper with a branch; its result decides the caller's branch. Correct program.
procedure sel(c: bool) returns (r: int) { if (c) { r := 1; } else { r := 2; } }
procedure {:entrypoint} main()
{
  var r: int;
  call r := sel(true);
  if (r == 2) { assert false; }
}
