module

public import Tests.ProductionCoverage
public import Tests.VerifiedResult

@[expose] public section Blanket

open Tests

def main (args : List String) : IO Unit := do
  let result ← Tests.ProdCoverage.collectTests
  printSuiteResult result
  let outDir := args.head? |>.getD "docs/reports"
  Tests.ProdCoverage.writeProductionCoverageHtml outDir
  if !result.allPass then IO.Process.exit 1

end Blanket
