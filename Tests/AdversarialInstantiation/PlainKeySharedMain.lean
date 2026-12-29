import Tests.AdversarialInstantiation.PlainKeySharedRows
open Tests.AdversarialInstantiation
/-- `lake -d suite exe plainkeysweep (steps|val) POP K`: the step rows, `ValStart`'s rows -/
def main (args : List String) : IO Unit := P1015R.main args
