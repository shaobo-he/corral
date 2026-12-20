// y == 10, z == 2 gives 5 mod 7.
procedure {:entrypoint} main()
{
  var a: int; var y: int; var z: int;
  a := (y div z) mod 7;
  assert a != 5;
}
