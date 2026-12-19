// Two helpers in a row; the second one's result decides the branch and depends on the first one's.
// Correct program: twice(one()) is 2, never 3.
procedure one() returns (r: int) { r := 1; }
procedure twice(x: int) returns (r: int) { r := x + x; }
procedure {:entrypoint} main()
{
  var a: int; var b: int;
  call a := one();
  call b := twice(a);
  if (b == 3) { assert false; }
}
