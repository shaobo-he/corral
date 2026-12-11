// The assertion holds because of the value set() writes to g, so g has to be
// tracked to prove it. The config names g with /track:, which tracks it from the
// start, and a variable that does not exist, which is ignored.
var g: int;
var h: int;

procedure set()
  modifies g;
{
  g := 1;
}

procedure main()
  modifies g, h;
{
  h := 0;
  call set();
  assert g == 1;
}
