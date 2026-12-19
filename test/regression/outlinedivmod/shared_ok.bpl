// Two assignments with the same expression over different variables. Correct program: 30 mod 7 is 2 and
// 40 mod 7 is 5.
procedure {:entrypoint} main()
{
  var x: int; var y: int; var p: int; var q: int;
  x := 30;
  y := 40;
  p := x mod 7;
  q := y mod 7;
  if (p != 2) { assert false; }
  if (q != 5) { assert false; }
}
