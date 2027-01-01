module
public import L4YAML.Scanner.Scanner

/-!
# Functional induction principles the §7.7 proofs share

`fun_induction` derives a function's induction principle in the module that
first asks for it; two modules that each derive it cannot be imported
together.  They are derived once here.
-/

open L4YAML.Scanner

@[expose] public def skipToContentLoop_induct := @skipToContentLoop.induct_unfolding
@[expose] public def collectSingleQuotedLoop_induct := @collectSingleQuotedLoop.induct_unfolding
@[expose] public def collectPlainScalarLoop_induct := @collectPlainScalarLoop.induct_unfolding
