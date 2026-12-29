import Tests.AdversarialInstantiation.OwedSideRows
open Tests.AdversarialInstantiation
/-- `lake -d suite exe owedsidesweep POP K`: the state-only sides of the open `Owed` cases at the steps of `P930.steps` -/
def main (args : List String) : IO Unit := P1021R.main args
