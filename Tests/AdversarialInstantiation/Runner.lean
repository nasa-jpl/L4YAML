module

public import Tests.AdversarialInstantiation
public import Tests.AdversarialInstantiation.ContentRest
public import Tests.AdversarialInstantiation.PropAcrossLine
public import Tests.AdversarialInstantiation.ContentDedent
public import Tests.AdversarialInstantiation.ContentRestPrice
public import Tests.AdversarialInstantiation.ContentStayProp
public import Tests.AdversarialInstantiation.ContentRestSkeleton
public import Tests.AdversarialInstantiation.ContentLeftBuild
public import Tests.AdversarialInstantiation.ContentPropExcess
public import Tests.AdversarialInstantiation.ContentAliasPrice
public import Tests.AdversarialInstantiation.FlowWalkPrice
public import Tests.AdversarialInstantiation.FlowWalkProof
public import Tests.AdversarialInstantiation.OwedSeedProof
public import Tests.AdversarialInstantiation.OwedLeafCensus
public import Tests.AdversarialInstantiation.ContentTransportsPrice
public import Tests.AdversarialInstantiation.ContentTransportsRows
public import Tests.AdversarialInstantiation.ContentRestClassesPrice
public import Tests.VerifiedResult

@[expose] public section Blanket

open Tests

def main : IO Unit := Tests.AdversarialInstantiation.P941.collect >>= reportSuite

end Blanket
