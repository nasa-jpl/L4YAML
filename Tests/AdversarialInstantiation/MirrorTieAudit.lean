import Tests.AdversarialInstantiation.OwedSideAudit
import Tests.AdversarialInstantiation.MirrorTieCollect
import Tests.Guards.Proofs.PlainSidesCorrected
import Tests.Guards.Proofs.QuoteReadingAt
import Tests.Guards.Proofs.PropWalkPrice
import Tests.Guards.Proofs.StartRestSplit
/-! Item 1025, pricing, off the compiled environment: how the mirror's functions are held (a `partial` one is an
`opaque` constant), which grammar relations each side item 1021 does not read names, and how many relations and
constructors a completeness proof for each would case on.  Nothing here ties the mirror to the grammar. -/
open Lean
namespace Tests.AdversarialInstantiation.P1025A
open Tests.AdversarialInstantiation.P1020A (modOf)

def inMod (env : Environment) (ps : List String) (n : Name) : Bool := ps.any ((modOf env n).toString.startsWith ·)
/-- a grammar relation: an inductive family of propositions of `L4YAML/Surface` or `TraceOf` -/
def isRel (env : Environment) (n : Name) : Bool := n != ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.ScanPrefix && inMod env ["L4YAML.Surface", "L4YAML.Proofs.Serialization.TraceOf"] n &&
  match env.find? n with | some (.inductInfo v) => v.type.getForallBody.isProp | _ => false

/-- what a constant's text names: a definition's type and body, an inductive's constructors, a `partial`
function's compiled body -/
def next (env : Environment) (n : Name) : List Name :=
  match env.find? n with
  | some (.inductInfo v) => v.type.getUsedConstants.toList ++ v.ctors.flatMap fun c =>
      ((env.find? c).map (·.type.getUsedConstants.toList)).getD []
  | some (.defnInfo v) => v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList
  | some (.opaqueInfo _) => (((env.find? (n ++ `_unsafe_rec)).bind (·.value?)).map (·.getUsedConstants.toList) |>.getD []).map
      fun m => if m.getString! == "_unsafe_rec" then m.getPrefix else m
  | some (.ctorInfo v) => [v.induct]
  | _ => []

/-- everything reached from `roots` through `next`, inside the grammar, the guards and the mirror, not passing `stop` -/
def reach (env : Environment) (roots : List Name) (stop : Name → Bool) : List Name := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let mut todo := roots
  for _ in [0:4000000] do
    match todo with
    | [] => break
    | n :: r =>
      todo := r
      if !seen.contains n then
        seen := seen.insert n
        out := out.push n
        if roots.contains n || !stop n then
          todo := (next env n).filter (fun m => !seen.contains m &&
            inMod env ["L4YAML.Surface", "L4YAML.Proofs.Serialization", "Tests.Guards", "L4YAML.Proofs.GrammarEquivalence", "Tests.TraceEnum"] m) ++ todo
  return out.toList

def ctorsOf (env : Environment) (n : Name) : Nat :=
  match env.find? n with | some (.inductInfo v) => v.ctors.length | _ => 0
/-- the relations a completeness proof for `roots` cases on, and their constructors -/
def cases (env : Environment) (roots : List Name) : List Name := (reach env roots fun _ => false).filter (isRel env)
def size (env : Environment) (rs : List Name) : Nat × Nat := (rs.length, (rs.map (ctorsOf env)).sum)

def G : Name := `L4YAML.Tests.Guards
/-- constants a side is stated under that are not unfolded: the cursor, membership, the debt, the scan -/
def stops : List Name := [G ++ `OwedStatement.Cursor, ``L4YAML.Proofs.Serialization.TraceOf.TraceOf,
  G ++ `OwedStatement.Owed, ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.ScanPrefix]
/-- the sides item 1021 lists as not read, by open case -/
def sides : List (String × List Name) :=
  [("here × plain", [G ++ `PlainSides.Pick, G ++ `PlainSides.RouteA, G ++ `PlainSides.BlankDone,
     G ++ `PlainSidesCorrected.ValStartR, G ++ `PlainSides.KeyStop, G ++ `PlainSidesCorrected.KeySavedE]),
   ("here × blockScalar", [`SepsBar, `FinishedBar, `BareCut, `PropBar, `PropCut].map (G ++ `ScalarReadSkeleton ++ ·)),
   ("here × doubleQuoted, singleQuoted", [G ++ `NodeWalkPrice.BareRead, G ++ `QuotedPropPrice.PropRead,
     G ++ `QuoteReadingAt.BlockBare, G ++ `QuoteReadingAt.BlockProp, G ++ `QuoteReadingAt.FlowWalk, G ++ `NodeWalkPrice.BareFacts]),
   ("here × anchor, tag", [`PropExtent, `HeadPeel, `TailPeel, `FlowPeel, `PropBehind].map (G ++ `PropWalkPrice ++ ·)),
   ("here × alias", [`AliasPropRead, `AliasFlowRead, `AliasFlowExplicit, `FlowFacts].map (G ++ `OwedAliasRest ++ ·)),
   ("here × the 7 structural arms", [G ++ `OwedStatement.Cursor]),
   ("start × 9 arms", [G ++ `StartRestSplit.StartBehindNode])]

def T : Name := `L4YAML.Proofs.Serialization.TraceOf
/-- the leaf slices, inside the implicit key's -/
def leaves : List (String × List Name) :=
  [("comments", [``L4YAML.Surface.SSLComments, ``L4YAML.Surface.SSeparateInLine, ``L4YAML.Surface.GOpt]),
   ("property and alias", [``L4YAML.Surface.SCNsAnchorProperty, ``L4YAML.Surface.SCNsTagProperty, ``L4YAML.Surface.SCNsAliasNode]),
   ("quoted scalar", [``L4YAML.Surface.SCDoubleQuoted, ``L4YAML.Surface.SCSingleQuoted])]
/-- the slices, each the constructor closure of its roots -/
def slices : List (String × List Name) :=
  [("plain key", [``L4YAML.Surface.SNsPlainOneLine, ``L4YAML.Surface.SSeparateInLine, ``L4YAML.Surface.GOpt]),
   ("implicit key", [T ++ `TImplicitKey]),
   ("block node", [T ++ `TBlockNode]),
   ("stream", [T ++ `TLYamlStream])]

def M : Name := `Tests.TraceEnum
/-- the mirror's functions reached from `roots`: `(declared partial, the others)` -/
def mirror (env : Environment) (roots : List Name) : List Name × List Name :=
  let r := (reach env roots fun _ => false).filter fun n => (modOf env n).toString.startsWith "Tests.TraceEnum" && !n.isInternalDetail &&
    !(n.toString.endsWith "_unsafe_rec")
  r.partition fun n => env.find? n matches some (.opaqueInfo _)

def sub (a b : List Name) : Bool := a.all b.contains
def sh (n : Name) : String := n.components.getLast?.map toString |>.getD ""

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for (_, ns) in sides ++ slices ++ leaves do
    for n in ns do unless env.contains n do throwError "item 1025: {n} is not a constant"
  -- the mirror
  let key := M ++ `tImplicitKey
  let (po, pd) := mirror env [key]
  let allPartial := env.constants.toList.filter fun (n, ci) => modOf env n == M && ci matches .opaqueInfo _
  let logical := ((env.find? key).bind (·.value? (allowOpaque := true))).map (·.getUsedConstants.toList) |>.getD []
  let bounds := [`sBlockScalar, `tBlockNode, `tBlockIndented].map (M ++ ·)
  let twins := [("plain key", [`sPlainOneLine, `sSepInLine, `gopt]), ("implicit key", [`tImplicitKey]), ("block node", [`tBlockNode]), ("stream", [`tStream]), ("cursor", [`cursorB])].map
    fun (n, rs) => let (a, b) := mirror env (rs.map fun r => if r == `cursorB then `P868B.cursorB else M ++ r); (n, a.length, b.length, (bounds.filter (a ++ b).contains).length, a.map sh)
  logInfo m!"TWINS (partial, others, bound sites, the partial ones) {twins}"
  logInfo m!"MIRROR partial in the module {allPartial.length}; from tImplicitKey: partial {po.length} {po.map sh}, others {pd.length} {pd.map sh}; its kernel value names {logical.filter (modOf env · == M)}; bound sites reached {bounds.filter (po ++ pd).contains}"
  -- the slices
  let sl := slices.map fun (n, rs) => (n, cases env rs)
  let lv := leaves.map fun (n, rs) => (n, cases env rs)
  let own := (reach env [stops[0]!] fun m => isRel env m).filter fun m => inMod env ["Tests.Guards", "L4YAML.Proofs.GrammarEquivalence"] m
  let ownInd := own.filter fun m => env.find? m matches some (.inductInfo _)
  logInfo m!"LEAVES {lv.map fun (n, c) => (n, size env c, sub c (sl.getD 1 default).2)}; CURSOR reaches {own.length} constants of the guards, {ownInd.length} inductive with {(ownInd.map (ctorsOf env)).sum} constructors"
  logInfo m!"SLICES {sl.map fun (n, c) => (n, size env c)}\n{sl.map fun (n, c) => (n, c.map fun r => (sh r, ctorsOf env r))}"
  logInfo m!"NESTED {(sl.zip (sl.drop 1)).map fun ((_, a), (_, b)) => sub a b}; added by each {(sl.zip (([] : List Name) :: sl.map (·.2))).map fun ((n, c), prev) => (n, size env (c.filter fun r => !prev.contains r))}"
  -- the sides
  let mut distinct : List Name := []
  let mut tab : List (String × String × Nat × List String × String × Nat × Nat) := []
  for (case, ns) in sides do
    for n in ns do
      let r := reach env [n] fun m => isRel env m || stops.contains m
      let rels := r.filter (isRel env)
      let st := (r.filter fun m => m != n && stops.contains m).map sh
      let cl := cases env (if n == stops[0]! then [n] else rels)
      let fit := if rels.isEmpty then "none named" else (((lv ++ sl).filter fun (_, c) => sub cl c).head?.map (·.1)).getD "none"
      distinct := (distinct ++ rels).eraseDups
      tab := tab ++ [(case, sh n, rels.length, st, fit, (size env cl).1, (size env cl).2)]
  logInfo m!"SIDES {tab.length}; relations named {distinct.length} {distinct.map sh}; closure of all {size env (cases env distinct)}"
  for x in tab do logInfo m!"SIDE {x}"
  let fits := tab.map fun (_, _, _, _, f, _, _) => f
  let count (f : String) := (fits.filter (· == f)).length
  unless (allPartial.length, po.length, pd.length, twins.map fun (_, a, b, c, _) => (a, b, c)) ==
      (25, 14, 66, [(1, 18, 0), (14, 66, 0), (24, 78, 3), (25, 100, 3), (25, 124, 3)]) do
    throwError "item 1025: the mirror's functions moved"
  unless (sl.map fun (_, c) => size env c, lv.map fun (_, c) => size env c, own.length, ownInd.length) ==
      ([(10, 19), (45, 117), (65, 158), (71, 168)], [(12, 21), (7, 12), (18, 35)], 92, 1) do
    throwError "item 1025: the grammar's slices moved"
  unless (tab.length, distinct.length, size env (cases env distinct), ["comments", "property and alias", "quoted scalar",
      "implicit key", "block node", "stream", "none named"].map count) == (28, 33, (71, 168), [1, 4, 3, 6, 1, 11, 2]) do
    throwError "item 1025: the sides' relations moved"
  -- the compiled lemmas
  let ns := ["safe_a", "safe_colon", "key_a", "key_a_blank", "key_a_a", "key_colon"].map
    fun x => `Tests.AdversarialInstantiation.P1025R ++ Name.mkSimple x
  let l ← ns.mapM fun n => do return (n, (← collectAxioms n).toList)
  logInfo m!"ITEM-AXIOMS {l}"
  unless l.all (fun (n, ax) => env.find? n matches some (.thmInfo _) &&
      ax.all [``propext, ``Classical.choice, ``Quot.sound].contains) do
    throwError "item 1025: a lemma is not a lemma or depends on an axiom outside the standard three"
  let here := env.constants.toList.filter fun (n, ci) => ci matches .thmInfo _ && !n.isInternalDetail &&
    (`Tests.AdversarialInstantiation.P1025R).isPrefixOf n
  unless here.length == ns.length do throwError "item 1025: the rows module holds {here.map (·.1)}, {ns.length} are checked"
  let cand (n : Name) := ((reach env [`Tests.AdversarialInstantiation.P1025R ++ n] fun _ => false).filter fun m =>
    env.find? m matches some (.opaqueInfo _)).length
  logInfo m!"CANDIDATES reach opaque constants: Candidate {cand `Candidate}, CandidatePlain {cand `CandidatePlain}"
  unless (cand `Candidate, cand `CandidatePlain) == (14, 1) do throwError "item 1025: the candidates' opaque constants moved"
