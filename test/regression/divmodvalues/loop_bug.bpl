// Remainders in a loop: 1 + 2 + 0 + 1 for i = 1..4.
procedure {:entrypoint} main()
{
  var i: int; var s: int; var r: int;
  i := 1; s := 0;
  while (i <= 4) { r := (i mod 6) mod 3; s := s + r; i := i + 1; }
  assert s != 4;
}
