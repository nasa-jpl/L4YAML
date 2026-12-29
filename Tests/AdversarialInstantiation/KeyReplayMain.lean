import Tests.AdversarialInstantiation.KeyLine
open Tests.AdversarialInstantiation
/-- `lake -d suite exe keyreplaysweep POP K`: the reached states against the fold of item 1026;
`keyreplaysweep line POP K`: the steps against the saved key at the cursor's line -/
def main (args : List String) : IO Unit :=
  if args.head? == some "line" then P1026L.main args.tail else P1026R.main args
