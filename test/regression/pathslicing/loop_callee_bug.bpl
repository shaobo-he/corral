// A helper with a counting loop; its result is never read. Has a bug after the call.
procedure count(n: int) returns (r: int) { r := 0; while (r < n) { r := r + 1; } }
procedure {:entrypoint} main()
{
  var v: int; var c: int;
  call v := count(3);
  havoc c;
  if (c == 3) { assert false; }
}
