import Tests.AdversarialInstantiation.MirrorTieRows
open Tests.AdversarialInstantiation
/-- `lake -d suite exe mirrortiesweep POP K`: what the mirror lists where `KeySavedE` and `KeyStop` ask for an implicit key -/
def main (args : List String) : IO Unit := P1025R.main args
