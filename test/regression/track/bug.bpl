// Same as ok.bpl, but set() writes a value that breaks the assertion. Tracking g
// from the start must not hide the bug.
var g: int;
var h: int;

procedure set()
  modifies g;
{
  g := 2;
}

procedure main()
  modifies g, h;
{
  h := 0;
  call set();
  assert g == 1;
}
