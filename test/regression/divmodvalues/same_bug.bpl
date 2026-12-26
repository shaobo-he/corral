// Two arguments that can differ.
procedure {:entrypoint} main()
{
  var a: int; var b: int; var y: int; var z: int;
  a := (y div 4) mod 7;
  b := (z div 4) mod 7;
  assert a == b;
}
