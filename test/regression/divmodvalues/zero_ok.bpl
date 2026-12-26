// Division by a divisor that can be zero: still the same value for the same arguments.
procedure {:entrypoint} main()
{
  var a: int; var b: int; var y: int; var z: int;
  a := (y div z) mod 5;
  b := (y div z) mod 5;
  assert a == b;
}
