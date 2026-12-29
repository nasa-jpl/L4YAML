module

public import Tests.AdversarialInstantiation.ScalarSkeletonRows
public meta import Tests.AdversarialInstantiation.ScalarSkeletonRows

/-!
# Item 1013 — the rows of `PropBar`, `PropCut` and `IndentBar false` behind a property, on item 977's text

A sample of item 1006's directed property inputs, read by item 1006's table: behind a property, the states at `|` or `>`
outside flow and those on the cursor twin, non-members and members apart, and the states where a statement is false.
A measurement, not a proof: `propBar` and `propCut` are proved in `Tests.Guards.Proofs.ScalarReadProp`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1013
open Tests.AdversarialInstantiation.P1006

def sample : List String := (directedProp.zipIdx.filter fun (_, k) => k % 100 == 0).map (·.1)

/-- Behind a property: states and twin states (non-members, members), then the false rows of `IndentBar`, `PropCut`
and `PropBar` as item 1006 wrote them and of `PropCut` and `PropBar` on item 977's text. -/
def reading (rows : List String) : List Nat :=
  let t := table rows
  let pick := fun (m j : Nat) => ((t.zipIdx.filter fun (_, k) => k % 4 == m).map fun (r, _) => r.getD j 0).sum
  [pick 2 0, pick 3 0, pick 2 1, pick 3 1] ++ [26, 28, 29, 31, 32].map fun j => pick 2 j + pick 3 j

end Tests.AdversarialInstantiation.P1013
