module

public import Tests.AdversarialInstantiation.FlowWalkPrice
public meta import Tests.AdversarialInstantiation.FlowWalkPrice

/-!
# Item 936 — the helpers behind `WholeOpens`, `PartOpens` and `CloseClash`, each by its text

Rows only.  The six helper statements of `Tests/Guards/Proofs/FlowWalkProof.lean` at every state of a scan, member or not,
at the cursor `a` and where its separations end, `q`.  The readings are the grammar mirror's searches (`Tests.TraceEnum`,
`P868B`) and `Opens` is `P932.opens`: NONE IS PROVED EQUAL TO ITS `Prop`.  The universals over `n`, `c`, `top` are taken at
0, `floor s` and `floor s + 2`, the six contexts and both kinds; `P` in the two `:` statements is taken as `Here`, which
reads wherever any `P` does.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P936
open L4YAML L4YAML.Scanner L4YAML.Surface Tests.TraceEnum
open L4YAML.Tests.Guards.OwedStatement (surf)
open L4YAML.Proofs.Serialization.TraceOf (skipSep)
open P934 (Cell)

structure Tally where
  /-- `jsonNode_opens` and `sepNode_opens` at a quote, `sepNode_opens` where no quote stands: hypotheses hold, refuters -/
  json : Cell := (0, 0)
  sepNode : Cell := (0, 0)
  sepNodeOff : Cell := (0, 0)
  /-- `tail_clash`, `sepColon_clash`, `inlineColon_clash`: the reading where no quote stands, and at a quote (refuters) -/
  tail : Cell := (0, 0)
  sepColon : Cell := (0, 0)
  inlineColon : Cell := (0, 0)
  /-- `lit_clash` at `q` for `:` `,` `]` `}` `?`: the character where no quote stands, and at a quote (refuters); off its
  premises, the literal a quote: readings at a quote -/
  lit : Cell := (0, 0)
  litOff : Nat := 0
deriving Repr, BEq
def step (t : Tally) (i : String) : Tally := Id.run do
  let mut t := t
  for s in P868.states i do
    let a := surf i s; let q := skipSep a
    let quote := q.chars.head? == some '"' || q.chars.head? == some '\''
    let fl := P925.floor s
    let hit (c : Cell) (reads : Bool) : Cell := if reads then (c.1 + (!quote).toNat, c.2 + quote.toNat) else c
    for n in [0, fl, fl + 2].eraseDups do
      for cx in P916.ctxs do
        let op := P932.opens n q
        if quote && !(tJsonNode n cx q).isEmpty then t := { t with json := t.json.add op }
        if (gopt (sSeparate n cx) a).any fun x => !(tFlowNode n cx x).isEmpty then
          t := if quote then { t with sepNode := t.sepNode.add op } else { t with sepNodeOff := t.sepNodeOff.add op }
        for top in [true, false] do t := { t with tail := hit t.tail !(P868B.flowTail n cx top a).isEmpty }
        t := { t with sepColon := hit t.sepColon !(tseq (P868B.oSep n cx) (lift (glit ':')) a).isEmpty }
    t := { t with inlineColon := hit t.inlineColon !(gseq (gopt sSepInLine) (glit ':') a).isEmpty }
    for ch in [':', ',', ']', '}', '?'] do t := { t with lit := hit t.lit !(glit ch q).isEmpty }
    for ch in ['"', '\''] do if quote && !(glit ch q).isEmpty then t := { t with litOff := t.litOff + 1 }
  return t
def tally (l : List String) : Tally := l.foldl step {}

/-- item 934's rows and the big file's, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P934.collect
  let state ← IO.mkRef ({ category := "P936" } : Tests.TestCollector)
  check state "P936 G the six helper statements behind `FlowWalk`, each by its text, item 934's 816 inputs: `jsonNode_opens` 5392 readings at a quote, `sepNode_opens` 5210 at a quote and 15460 where none stands: no refuter; `FlowTail` reads at 8914 instances, a `:` behind a separation at 5756, behind blanks of its line at 451, one of `:` `,` `]` `}` `?` at 1451: none at a quote" (tally P934.flow == { json := (5392, 0), sepNode := (5210, 0), sepNodeOff := (15460, 0), tail := (8914, 0), sepColon := (5756, 0), inlineColon := (451, 0), lit := (1451, 0), litOff := 784 })
  check state "P936 F item 913's fuel rows: no refuter; `FlowTail` 48, none at a quote" (tally P913.fuel == { json := (262, 0), sepNode := (248, 0), sepNodeOff := (48, 0), tail := (48, 0), sepColon := (102, 0), inlineColon := (8, 0), lit := (12, 0), litOff := 32 })
  check state "P936 A item 925's 16 quoted texts in 78 frames: no refuter; `FlowTail` 5268, a `:` 7590 and 553, none at a quote" (tally P925.named == { json := (8448, 0), sepNode := (7766, 0), sepNodeOff := (18696, 0), tail := (5268, 0), sepColon := (7590, 0), inlineColon := (553, 0), lit := (1088, 0), litOff := 1216 })
  check state "P936 S item 923's sweep: no refuter; `FlowTail` reads nowhere" (tally (P913.sweep P923.starts P923.words 3) == { json := (1884, 0), sepNode := (1586, 0), sepNodeOff := (85158, 0), sepColon := (26664, 0), inlineColon := (2222, 0), lit := (2222, 0), litOff := 949 })
  check state "P936 T item 925's sweep: no refuter; `FlowTail` 19186, a `:` 36902 and 2743, none at a quote" (tally P934.sweepT == { json := (4348, 0), sepNode := (4124, 0), sepNodeOff := (71488, 0), tail := (19186, 0), sepColon := (36902, 0), inlineColon := (2743, 0), lit := (5725, 0), litOff := 2650 })
  return { r with tests := r.tests ++ (← Tests.finish state) }
end Tests.AdversarialInstantiation.P936
