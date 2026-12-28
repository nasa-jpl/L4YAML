import Tests.AdversarialInstantiation.PlainCorrectedRows
import Tests.AdversarialInstantiation.PlainCorrectedAudit
open Tests.AdversarialInstantiation
/-- `lake -d suite exe plaincorrectedsweep (steps|prefix) POP K`: the step rows, the states against `stepN` -/
def main (args : List String) : IO Unit := P1019R.main args
