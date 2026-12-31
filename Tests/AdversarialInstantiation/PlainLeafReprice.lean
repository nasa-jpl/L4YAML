import Tests.AdversarialInstantiation.PlainLandingRows
import Tests.AdversarialInstantiation.PlainHeadAtCollect
import Tests.Guards.Proofs.OwedLeafPaid
import Tests.Guards.Proofs.IffGapCensus
/-! Item 1035: readings for the re-pricing of the leaf `here × plain`.  Nothing of the leaf is proved here: each
declaration is a short reading (a supplier exhibited, a statement compiled at `PlainP`, a row on tied twins). -/
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.NodeWalkPrice (Front)
open L4YAML.Tests.Guards.PlainSidesCorrected (ValStartR)
open Tests.AdversarialInstantiation.P1023H (PlainP)
open Tests.AdversarialInstantiation.P1030 (plainP_ind)
open Tests.AdversarialInstantiation.P1033 (entry_keyP node_landP indented_landP)
namespace Tests.AdversarialInstantiation.P1035

/-! ## (a) What supplies `¬ SCForbidden` at the sites that read it off `Hd CP` -/

/-- a head that is neither `-` nor `.` is no document marker -/
lemma head_markerFree {q : SurfPos} {c : Char} (hq : q.chars.head? = some c) (h1 : c ≠ '-') (h2 : c ≠ '.') :
    ¬ SCForbidden q := fun hm => by
  cases hm
  · exact h1 (by simpa using hq.symm)
  · exact h2 (by simpa using hq.symm)

/-- `cp_markerFree` read at `PlainP` is FALSE: `...` at the margin is a `PlainP` head and a document marker -/
example : ¬ ∀ q : SurfPos, Hd PlainP q → ¬ SCForbidden q := fun h =>
  h ⟨['.', '.', '.'], 0⟩ ⟨_, _, _, rfl, by simp [PlainP, FlowP, PropP]; decide⟩ (.documentEnd [] trivial)

/-- the quote sites (`park_opens`, `blockBare`, `tail_opens`): `Hd Q` supplies it -/
example {q : SurfPos} (h : Hd L4YAML.Tests.Guards.QuoteReadingAt.Q q) : ¬ SCForbidden q := by
  obtain ⟨ch, r, col, rfl, hc⟩ := h
  exact head_markerFree rfl (by rcases hc with rfl | rfl <;> decide) (by rcases hc with rfl | rfl <;> decide)

/-- the alias sites (`cursor_alias`): the head `*` supplies it -/
example {q : SurfPos} (h : q.chars.head? = some '*') : ¬ SCForbidden q :=
  head_markerFree h (by decide) (by decide)

/-! ## (b) The supplier of "no property" at the bare walk -/

/-- **the supplier**: `Front.bare.At`, the hypothesis `BareSides` and `WalkM .bare` take of the state in front of
the step, is "outside flow, no property in front"; its two conjuncts are `content_allowed_ns`'s `hf` and `hp`, and
the `PlainP` head supplies the ns character.  The head `:` (`:a`) is not covered: `content_allowed_ns` asks `c ≠ ':'` -/
example {i : String} {s p : ScannerState} {c : Char} {r : List Char} (path : ScanPrefix i s) (hF : Front.bare.At s)
    (hC : Cursor i s) (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hdp : p.directivesPresent = false)
    (hland : surf i p = skipSep (surf i s)) (hch : PlainP c r) (hcol : c ≠ ':') : p.simpleKeyAllowed = true :=
  L4YAML.Tests.Guards.OwedStepFacts.content_allowed_ns path hF.1 hF.2 hC hpre hdp hland ⟨hch.1.1, hch.1.2.1⟩ hcol

/-! ## (f) The three grammar-side statements item 1033 did not compile, at `PlainP` -/

/-- `node_col` at `PlainP` -/
lemma node_colP {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hn : n ≤ a.col)
    (h : TBlockNode n c a b e) (hq : Hd PlainP (skipSep a)) : (SSLComments a b ∧ e = []) ∨ n ≤ (skipSep a).col := by
  rcases node_shape hn h with hc | ⟨hge, -⟩ | hb | ⟨hge, -⟩
  · exact .inl hc
  · exact .inr hge
  · rcases hb with ⟨-, hs, -⟩ | ⟨k, s₂, c₂, -, hi, he⟩ | ⟨k, s₂, c₂, -, hi, he⟩
    · exact (hq.clash (scl_head hs) fun _ _ p q => by rcases q with rfl | rfl <;> simp [PlainP, FlowP] at p).elim
    · exact (hq.clash (seq_head_at hi he) fun _ _ p q => plainP_ind (.inl rfl) p q).elim
    · exact .inr (by rw [sindent_col hi, c₂]; omega)
  · exact .inr hge

/-- `indented_col` at `PlainP` -/
lemma indented_colP {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hcol : a.col = n + 1)
    (h : TBlockIndented n c a b e) (hq : Hd PlainP (skipSep a)) : (SSLComments a b ∧ e = []) ∨ n ≤ (skipSep a).col := by
  cases h with
  | compactSeq _ _ m _ s₁ _ _ hi hs =>
    cases hs with
    | mk _ _ _ _ _ _ _ hl hn hb =>
      have hd := dash_dashAt hl hn hb
      rw [sindent_skip hi, skipSep_stop (nsP_sepStop (hd.mono fun _ _ => indP_ns (by decide)))] at hq
      exact (hq.clash hd fun _ _ p q => plainP_ind (.inl rfl) p q).elim
  | compactMap _ _ m _ s₁ _ _ hi hs =>
    cases hs; rename_i x e₁ e₂ he ht
    have hs₁ : skipSep a = s₁ := by
      rw [sindent_skip hi, skipSep_stop (nsP_sepStop ((mapEntry_head he).mono fun _ _ => mapP_ns))]
    exact .inr (by rw [hs₁, sindent_col hi, hcol]; omega)
  | node _ _ _ _ _ hn => exact (node_colP (by omega) hn hq).imp id fun h => by omega
  | empty _ _ _ _ hc => exact .inl ⟨hc, rfl⟩

/-- `colonVal_clash` at `PlainP`, UNDER `ValStartR` (the leaf's open statement): a `:` that heads a plain scalar has
no blank behind it, a `:` in front of a value has -/
lemma colonVal_clashP (hV : ValStartR) {k : Nat} {a b : SurfPos} {e : List Event} (h : ColonVal k a b e)
    (hq : Hd PlainP (skipSep a)) : False := by
  cases h; rename_i hl hv
  obtain ⟨⟨m, ho, hc⟩, -⟩ := hl
  cases hc; rename_i r col
  have : skipSep a = ⟨':' :: r, col⟩ := by
    cases ho with
    | none => exact skipSep_stop (s := ⟨':' :: r, col⟩) (by simp [SepStop])
    | some _ hs => rw [sepInLine_skip hs]; exact skipSep_stop (s := ⟨':' :: r, col⟩) (by simp [SepStop])
  rw [this] at hq
  obtain ⟨_, _, _, heq, hcp⟩ := hq
  cases heq
  cases hv; rename_i hval _
  have hb := hcp.1.2.2.2.2 (.inr (.inl rfl))
  have hce := hV _ _ _ _ _ hval
  cases r with
  | nil => simp [blankHead] at hb
  | cons x _ =>
    simp only [blankHead, L4YAML.Tests.Guards.PlainSides.colonEnd, List.head?_cons, Option.all_some] at hb hce
    simp only [Bool.or_eq_true, Bool.or_eq_false_iff] at hb hce
    rcases hce with ((h | h) | h) | h <;> simp_all

/-! ## (e) `MarkerSide`: the statement that discharges it, and its rows -/

/-- the closed-path statement: `MarkerSide` with no hypothesis left, i.e. `P1029P.markerFreeAt` at every input -/
def MarkerSideClosed : Prop := ∀ i, P1023H.MarkerFreeAt i
/-- it is `MarkerSide`, both ways (the two differ in the order of their binders) -/
example : MarkerSideClosed ↔ L4YAML.Tests.Guards.PlainKeyPieces.MarkerSide :=
  ⟨fun h i s s' p c path hpre ha => h i s p c s' path hpre ha, fun h i s p c s' path hpre ha => h i s s' p c path hpre ha⟩
/-- and it compiles on this head, off item 1029's lemma (in a tests library, not on the leaf's path) -/
example : MarkerSideClosed := P1029P.markerFreeAt

/-- per list: `[inputs, inputs with a state of the plain arm, states, PlainHead false, a marker, last states]`, on
the twins `armB`, `hdB`, `markB` (tied both ways by `P1023T.arm_iff`, `hd_iff`, `mark_iff`) -/
def rows : List (List Nat) := [P1029.bare, P1029.prop, P1029.cols, P1029.flows, P1021.pairs].map P1029.tot
-- margin, behind a property, non-zero column, in flow, the four pairs: no marker at any state asked
#guard rows == [[8, 6, 6, 0, 0, 0], [8, 8, 8, 0, 0, 0], [8, 8, 10, 0, 0, 0], [8, 6, 7, 0, 0, 0], [8, 7, 7, 0, 0, 0]]
-- where nothing is asked: `...` and `---` at the margin, `:` alone, a marker at the margin inside flow
#guard (P1029.rd ["...", "---", ":", "[\n...\n]", "[\n--- a]"]).all (·.isEmpty)

/-! ## Who depends on the three lemmas the flip restates -/

open Lean in
/-- the project's declarations that use `t` directly, and whether each of `roots` reaches it -/
def usersOf (env : Environment) (t : Name) (roots : List Name) : List Name × List Name := Id.run do
  let mine (n : Name) : Bool := (`L4YAML).isPrefixOf n || (`Tests).isPrefixOf n
  let mut direct : List Name := []
  for (n, ci) in env.constants.toList do
    if mine n && n != t && ci.getUsedConstantsAsSet.contains t && !n.isInternalDetail then direct := n :: direct
  let mut hit : List Name := []
  for r in roots do
    let mut seen : NameSet := {}
    let mut todo := [r]
    let mut found := false
    while !todo.isEmpty && !found do
      match todo with
      | [] => pure ()
      | n :: rest =>
        todo := rest
        if n == t then found := true
        else if !seen.contains n && mine n then
          seen := seen.insert n
          if let some ci := env.find? n then todo := ci.getUsedConstantsAsSet.toList ++ todo
    if found then hit := r :: hit
  return (direct.mergeSort (·.toString < ·.toString), hit.reverse)

open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let paid := [``L4YAML.Tests.Guards.OwedStepSplit.leaf_of_paid]
  let payers := L4YAML.Tests.Guards.IffGapCensus.leafPayers.map (·.2)
  let ts := [``L4YAML.Tests.Guards.NodeWalkPrice.cursor_node_stop, ``L4YAML.Tests.Guards.OwedLeafOrder.cursor_node,
    ``L4YAML.Tests.Guards.OwedHere.colonVal_clash]
  let r := ts.map fun t => (t, usersOf env t (paid ++ payers))
  let wb := ``L4YAML.Tests.Guards.NodeWalkPrice.walk_bare_of
  let control := usersOf env ts[0]! [wb]
  let wbUsers := (usersOf env wb []).1
  logInfo m!"ITEM-USERS paid roots {paid.length}, payers {payers.length}: {r}; walk_bare_of used by {wbUsers}"
  -- the control: the walk does reach `cursor_node_stop`, so an empty list is a reading
  unless control.2 == [wb] do throwError "item 1035: the control no longer reaches cursor_node_stop"
  unless r.all (·.2.2.isEmpty) do throwError "item 1035: a paid declaration depends on a lemma the flip restates"
  -- `colonVal_clash` had 8 direct users until item 1049 deleted `PlainSides.cursor_plain_sides` (it took the refuted `ValStart`): 7;
  -- item 1050's `OwedStepFacts.content_allowed_of` cites it at the `:` head: 8
  unless r.map (·.2.1.length) == [1, 0, 8] do throwError "item 1035: the direct users moved"

-- in flow, the directed inputs `P1029.flows` does not hold: one state each, no marker
#guard P1029.tot ["[---]", "[ ...]", "[--- a]", "[\n ...\n]"] == [4, 4, 4, 0, 0, 0]

run_cmd Lean.Elab.Command.liftCoreM do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let l ← [``head_markerFree, ``node_colP, ``indented_colP, ``colonVal_clashP].mapM fun n => do
    return (n, (← Lean.collectAxioms n).toList)
  Lean.logInfo m!"ITEM-AXIOMS {l.map fun (n, ax) => (n, ax.length, ax.filter (!std.contains ·))}"
  unless l.all (fun (_, ax) => ax.all std.contains) do
    throwError "item 1035: a declaration depends on an axiom outside the standard three"
end Tests.AdversarialInstantiation.P1035
