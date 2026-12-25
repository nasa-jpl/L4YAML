module

public import Tests.AdversarialInstantiation.ContentTransportsPrice
public import L4YAML.Proofs.Serialization.TraceOf.ContentTransports
public meta import Tests.AdversarialInstantiation.ContentTransportsPrice

@[expose] public section

/-!
# Item 937 — the two transports, by their final text

`propExcess_of_propFull` and `aliasOnProp_of_propLast` read a state of the scan (`ScanPrefix`), its
preprocess, the right-of-level premise and the character: no step of the side, no depth.  The rows read
that text at every state of every scan, the refusing state and the flow collections included.
-/

namespace Tests.AdversarialInstantiation.P937
open L4YAML L4YAML.Scanner

/-- Reach then counterexamples, right of the level: `PropFull`, `PropLast`; the same inside a flow
collection. -/
def preds : List (P935.Row → Bool) :=
  let e := fun (x : P935.Row) => x.ex.getD 0 false
  let a := fun (x : P935.Row) => x.al.getD 0 false
  [fun x => x.right && x.full, fun x => x.right && x.full && !e x,
   fun x => x.right && x.last, fun x => x.right && x.last && !a x,
   fun x => x.flow && x.right && x.full, fun x => x.flow && x.right && x.full && !e x,
   fun x => x.flow && x.right && x.last, fun x => x.flow && x.right && x.last && !a x]

/-- (accepted, refused) rows per reading. -/
def tally (rs : List String) : List (Nat × Nat) :=
  rs.foldl (fun acc r =>
    let xs := P935.rows r
    let ok := P869.cls r == 0
    (acc.zip preds).map fun (a, f) => let n := (xs.filter f).length
      if ok then (a.1 + n, a.2) else (a.1, a.2 + n)) (preds.map fun _ => (0, 0))

-- No counterexample at any state of any scan, on either side.  Inside a flow collection the text is
-- reached at refused inputs only; `P929.dedent` reaches the alias text nowhere (vacuous there).
#guard tally P918.pop2 ==
  [(88, 2931), (0, 0), (99, 209), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
#guard tally P926.pop ==
  [(3090, 11965), (0, 0), (720, 1520), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
#guard tally (P918.pop 3) ==
  [(22, 3446), (0, 0), (0, 2425), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
#guard tally P931.extra ==
  [(9, 2), (0, 0), (20, 25), (0, 0), (0, 2), (0, 0), (0, 6), (0, 0)]
#guard tally P929.dedent ==
  [(4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
#guard tally P928.flowPop ==
  [(0, 6980), (0, 0), (0, 1440), (0, 0), (0, 6980), (0, 0), (0, 1440), (0, 0)]

/-! ## The lemmas at item 935's skeleton: its two transport hypotheses hold, the eight classes stay owed -/

open L4YAML.Proofs.Serialization.TraceOf.ContentTransports L4YAML.Proofs.Serialization.TraceOf.StreamBridge

lemma tFull (input : String) : P935.TFull input := fun _ _ _ _ hat hr hc hf =>
  propExcess_of_propFull hat.1.2.2.1 hat.2.2.1 hr hc hf

lemma tAlias (input : String) : P935.TAlias input := fun _ _ _ hat hr hl =>
  aliasOnProp_of_propLast hat.1.2.2.1 hat.2.2.1 hr hl

/-- The side is the eight classes of `P935.Rest`, each still a hypothesis: nothing is paid. -/
lemma sides_of_rest {input : String} (K : P935.Rest input) : SideContentRest input :=
  P935.sides_of_transports (tFull input) (tAlias input) K

end Tests.AdversarialInstantiation.P937
