import Tests.AdversarialInstantiation.PlainSideRows
open Tests.AdversarialInstantiation
/-- `lake -d suite exe plainsidesweep (blank|sides) POP K`: part (b)'s rows, part (c)'s -/
def main (args : List String) : IO Unit :=
  if args.head? == some "blank" then P1009B.main args.tail else P1009C.main args.tail
