import Tests.AdversarialInstantiation.PlainCorrectedRows
open Tests.AdversarialInstantiation
/-- `lake -d suite exe plaincorrectedsweep (steps|prefix) POP K`: the step rows, the states against `stepN` -/
def main (args : List String) : IO Unit := P1019R.main args
