// A Boolean result.
procedure {:entrypoint} main()
{
  var e: bool; var y: int;
  e := (y div 2) mod 2 == 0;
  assume y > 10;
  assert !e;
}
