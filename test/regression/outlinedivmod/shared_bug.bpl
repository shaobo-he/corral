// Two assignments with the same expression over different variables. Has a bug: 40 mod 7 is 5.
procedure {:entrypoint} main()
{
  var x: int; var y: int; var p: int; var q: int;
  x := 30;
  y := 40;
  p := x mod 7;
  q := y mod 7;
  if (p == 2) { assert q != 5; }
}
