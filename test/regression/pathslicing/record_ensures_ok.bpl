// helper never returns: the procedure it calls has the name of a record call, but its postcondition
// blocks. The call to helper is not left open.
procedure boogie_si_record_int(x: int);
  free ensures x != 1;
procedure helper()
{
  call boogie_si_record_int(1);
}
procedure {:entrypoint} main()
{
  call helper();
  assert false;
}
