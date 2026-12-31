import Tests.Guards.Proofs.PlainTailSkeleton
import Tests.AdversarialInstantiation.IndClashRows
import Tests.AdversarialInstantiation.ValStartRows
import Tests.AdversarialInstantiation.PlainPieceTie
import Tests.AdversarialInstantiation.PlainLeafReprice
/-! Item 1048: every statement the flip `CP` → `PlainP` restates, read before the flip.  Each is compiled at
`PlainP` for every input: by an earlier item's reading, or by the kernel on the landed proof term with `CP`
replaced (`replay`).  The directed rows say at which positions a restated statement asks more than the landed one. -/
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.NodeWalkPrice L4YAML.Tests.Guards.PlainSides L4YAML.Tests.Guards.PlainSidesCorrected
open Tests.AdversarialInstantiation.P1023H (PlainP hdB markB)
namespace Tests.AdversarialInstantiation.P1048

/-! ## Read by hand: no landed proof term to replay -/

lemma ind_clashP {n : Nat} {d : Char} {a s₁ : SurfPos} (hi : SIndent n a s₁) (hl : Hd (IndP d) s₁)
    (hd : d = '-' ∨ d = ':') (hq : Hd PlainP (skipSep a)) : False :=
  ind_flow_clash hi hl (hd.imp_right .inl) (hq.mono fun _ _ h => h.1)

/-- `:` is out by its follower: `∀ r, PlainP ':' r` fails at the end -/
lemma content_allowedP {c : Char} {i : String} {s p : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hp : (propsOf s).isEmpty = true) (hC : Cursor i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hdp : p.directivesPresent = false)
    (hland : surf i p = skipSep (surf i s)) (hch : ∀ r, PlainP c r) : p.simpleKeyAllowed = true :=
  L4YAML.Tests.Guards.OwedStepFacts.content_allowed_ns path hf hp hC hpre hdp hland ⟨(hch []).1.1, (hch []).1.2.1⟩
    fun h => by simpa [blankHead] using (hch []).1.2.2.2.2 (.inr (.inl h))

/-- `suffixes_land` with no head asked -/
lemma suffixes_landM {a b : SurfPos} {e : List Event} (h : TStar TLDocumentSuffix a b e)
    (hm : ¬ SCForbidden (skipSep a)) : b = a ∧ e = [] := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ hs => exact (hm (follow_marker (suffix_hd hs).1 (suffix_hd hs).2)).elim

/-- `rest_land` with no head asked -/
lemma rest_landM {a b : SurfPos} {e : List Event} (h : Rest a b e) (hm : ¬ SCForbidden (skipSep a)) :
    skipSep b = skipSep a := by
  cases h; rename_i a₁ e₁ e₂ hs ht
  obtain ⟨rfl, -⟩ := suffixes_landM hs hm
  clear hs
  induction ht with
  | nil => rfl
  | cons s₁ s₂ s₃ _ _ hstep _ ih =>
    have h12 : skipSep s₂ = skipSep s₁ := by
      cases hstep with
      | left _ _ _ h =>
        cases h; rename_i hp _
        cases hp; rename_i hs _
        exact (hm (follow_marker (suffix_hd hs).1 (suffix_hd hs).2)).elim
      | right _ _ _ h =>
        cases h; rename_i x _ _ hc h
        cases h; rename_i y _ _ ho hs
        have hx : skipSep x = skipSep s₁ := (gstar_slComment_skip hc.1).symm
        have hy : y = x := by
          cases ho with
          | none => rfl
          | some _ _ _ he => exact (hm (hx ▸ follow_marker (explicit_hd he).1 (explicit_hd he).2)).elim
        subst hy
        rw [(suffixes_landM hs (hx ▸ hm)).1, hx]
    rw [ih (h12 ▸ hm), h12]

/-- the two dropped heads, in the shape the landed terms call -/
lemma suffixes_landP {a b : SurfPos} {e : List Event} (h : TStar TLDocumentSuffix a b e) (_ : Hd PlainP (skipSep a))
    (hm : ¬ SCForbidden (skipSep a)) : b = a ∧ e = [] := suffixes_landM h hm
lemma rest_landP {a b : SurfPos} {e : List Event} (h : Rest a b e) (_ : Hd PlainP (skipSep a))
    (hm : ¬ SCForbidden (skipSep a)) : skipSep b = skipSep a := rest_landM h hm
lemma colonVal_clashV {k : Nat} {a b : SurfPos} {e : List Event} (h : ColonVal k a b e)
    (hq : Hd PlainP (skipSep a)) : False :=
  P1035.colonVal_clashP L4YAML.Tests.Guards.ValStartRight.valStartR h hq

/-- `BareSides` restated -/
def BareSidesP : Prop := ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s → Front.bare.At s → Cursor i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → Arm.plain.At p c s' →
  Hd PlainP (skipSep (surf i s)) ∧ Pick i s ∧ RouteA i s s' ∧ BlankDone i s' ∧ KeyStop i s s' ∧ KeySavedE i s s'
/-- it asks less than the landed one -/
example (h : L4YAML.Tests.Guards.PlainKeyPieces.BareSides) : BareSidesP := fun i s s' p c m path hk hC hs hpre ha =>
  have ⟨hq, h⟩ := h i s s' p c m path hk hC hs hpre ha
  ⟨hq.mono fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩, h⟩

/-! ## Read by the kernel: the landed terms with `CP` replaced -/
open Lean Meta

/-- the landed constant and what stands for it at `PlainP` -/
def table : List (Name × Name) := [(``CP, ``PlainP), (``entry_key, ``P1033.entry_keyP), (``entries_key, ``P1033.entries_keyP),
  (``node_land, ``P1033.node_landP), (``indented_land, ``P1033.indented_landP), (``val_land, ``P1033.val_landP),
  (``bare_land, ``P1033.bare_landP), (``optAny_land, ``P1033.optAnyLandM), (``park_land, ``P1033.parkLandM),
  (``ind_clash, ``ind_clashP), (``suffixes_land, ``suffixes_landP), (``rest_land, ``rest_landP),
  (``colonVal_clash, ``colonVal_clashV), (``node_col, ``P1035.node_colP), (``indented_col, ``P1035.indented_colP),
  (``L4YAML.Tests.Guards.PlainKeyPieces.BareSides, ``BareSidesP)]

def copy (n : Name) : Name := `Tests.AdversarialInstantiation.P1048.Copy ++ privateToUserName n

/-- `n`'s term with the table applied, handed to the kernel as `copy n`; the project constants it reaches that
mention `CP` go first.  Stops at a constant whose value is not a table entry's and that the kernel refuses. -/
partial def replay (n : Name) : CoreM Name := do
  if let some m := table.lookup n then return m
  if (← getEnv).contains (copy n) then return copy n
  let ci ← getConstInfo n
  let some v := ci.value? (allowOpaque := true) | return n
  let mut sub : NameMap Name := {}
  for d in ci.getUsedConstantsAsSet.toList do
    if d != n && (`L4YAML.Tests.Guards).isPrefixOf (privateToUserName d) then
      let d' ← replay d
      if d' != d then sub := sub.insert d d'
  if sub.isEmpty then return n
  let f (e : Expr) := e.replace fun | .const c us => (sub.find? c).map (.const · us) | _ => none
  addDecl <| if ci matches .thmInfo _ then
      .thmDecl { name := copy n, levelParams := ci.levelParams, type := f ci.type, value := f v }
    else .defnDecl { name := copy n, levelParams := ci.levelParams, type := f ci.type, value := f v, hints := ci.hints, safety := .safe }
  return copy n

/-- `cursor_node_stop`'s term: `cp_markerFree` is false at `PlainP`, so the marker premise is taken behind `hcp` and
carried to where the landed term reads it off the head -/
def replayStop : MetaM Name := do
  let n := ``cursor_node_stop
  let ci ← getConstInfo n
  let mut sub : NameMap Name := {}
  for d in ci.getUsedConstantsAsSet.toList do
    if (`L4YAML.Tests.Guards).isPrefixOf (privateToUserName d) && d != ``cp_markerFree then
      let d' ← replay d
      if d' != d then sub := sub.insert d d'
  let f (e : Expr) := e.replace fun | .const c us => (sub.find? c).map (.const · us) | _ => none
  lambdaTelescope (f (ci.value! (allowOpaque := true))) fun xs body => do
    let some k ← xs.findIdxM? fun x => return (← inferType x).isAppOf ``Hd | throwError "item 1048: no head premise"
    let q := (← inferType xs[k]!).appArg!
    withLocalDeclD `hmk (mkNot (← mkAppM ``SCForbidden #[q])) fun hmk => do
      let body ← Meta.transform body (skipConstInApp := true) (pre := fun e => do
        unless e.isAppOf ``cp_markerFree do return .continue
        let q' := e.getAppArgs[0]!
        if ← isDefEq q' q then return .done hmk
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          if let some (_, l, r) := (← instantiateMVars d.type).eq? then
            if (← isDefEq l q') && (← isDefEq r q) then
              let P ← withLocalDeclD `z (mkConst ``SurfPos) fun z => do
                mkLambdaFVars #[z] (mkNot (← mkAppM ``SCForbidden #[z]))
              return .done (← mkEqMPR (← mkCongrArg P d.toExpr) hmk)
        throwError "item 1048: no marker fact at {q'}")
      let ys := xs.insertIdx! (k + 1) hmk
      let v ← instantiateMVars (← mkLambdaFVars ys body)
      addDecl <| .thmDecl { name := copy n, levelParams := [], type := ← inferType v, value := v }
      return copy n

/-- the restated statements read by the kernel -/
def replayed : List Name := [``L4YAML.Tests.Guards.PlainTail.cursor_node_stop_tail, ``mapTail_land, ``tails_land, ``park_at, ``tails_key, ``next_key_sideR, ``cursor_plain_sidesR,
  ``L4YAML.Tests.Guards.PlainKeyPieces.walk_bare_plain_of]

run_cmd Elab.Command.liftTermElabM do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let copies ← replayed.mapM fun n => return (n, ← replay n)
  for (n, m) in copies do if n == m then throwError "item 1048: {n} does not mention `CP`"
  let stop ← replayStop
  let all := copies.map (·.2) ++ [stop, ``ind_clashP, ``content_allowedP, ``suffixes_landM, ``rest_landM, ``colonVal_clashV]
    ++ (table.map (·.2)).filter fun n => n != ``PlainP && n != ``BareSidesP
  let ax ← all.mapM fun n => return (n, ((← collectAxioms n).filter (!std.contains ·)).size)
  logInfo m!"ITEM-1048-REPLAY {ax}\n{← inferType (mkConst stop)}"
  for (n, _) in copies.dropLast ++ [(``cursor_node_stop, stop)] do
    if (← getConstInfo (copy n)).getUsedConstantsAsSet.contains ``CP then throwError "item 1048: `CP` left in {n}"
  unless ax.all fun (n, k) => k == if n == copy ``L4YAML.Tests.Guards.PlainKeyPieces.walk_bare_plain_of then 29 else 0 do
    throwError "item 1048: an axiom outside the standard three"

/-! ## The directed rows: where a restated statement asks more than the landed one -/

/-- the head is `CP`'s already: there the landed statement is the reading -/
def oldB (q : SurfPos) : Bool := hdB q && q.chars.head?.all fun c => c != '-' && c != '.' && c != '?' && c != ':'
lemma old_iff {q : SurfPos} : oldB q = true ↔ Hd CP q := by
  rw [oldB, Bool.and_eq_true, P1023T.hd_iff]
  constructor
  · rintro ⟨⟨ch, r, col, rfl, h⟩, h'⟩
    exact ⟨ch, r, col, rfl, P1023T.cp_iff.2 ⟨h, by simpa [and_assoc] using h'⟩⟩
  · rintro ⟨ch, r, col, rfl, h⟩
    have h := P1023T.cp_iff.1 h
    exact ⟨⟨ch, r, col, rfl, h.1⟩, by simpa [and_assoc] using h.2⟩

def singles : List String := ["-a", "...", "---", "- a", "?a", ":a", "a", "a ", "%", "\uFEFF", "!t a", "&x a", "*a", ""]
def pairs : List String := [":", "::", "a\na", "a a", "a", "a ", "? : a", "? ::"]
def others : List String := [": [a\n\t#\n ]", "[\t-a,\t:a ]", "a\r-b", "a\r\n-b", "-a\r\n", "- &y\n  &x !t a: b", "- &y\n  &x !t a:b"]
/-- `[a PlainP head, a CP head, a document marker]` where the separations end, at the front of the text -/
def front (t : String) : List Bool :=
  let q := skipSep ⟨t.toList, 0⟩
  [hdB q, oldB q, markB q]
/-- the same three counted over every position of the text, the end included -/
def over (t : String) : List Nat :=
  let ps := (P1034.positions t.toList 0).map skipSep
  [ps.length, (ps.filter hdB).length, (ps.filter oldB).length, (ps.filter fun q => hdB q && markB q).length]
#guard singles.map front == [[true, false, false], [true, false, true], [true, false, true], [false, false, false],
  [true, false, false], [true, false, false], [true, true, false], [true, true, false], [false, false, false],
  [false, false, false], [false, false, false], [false, false, false], [true, true, false], [false, false, false]]
#guard pairs.map front == [[false, false, false], [true, false, false], [true, true, false], [true, true, false],
  [true, true, false], [true, true, false], [false, false, false], [false, false, false]]
#guard singles.map over == [[3, 2, 1, 0], [4, 3, 0, 1], [4, 2, 0, 1], [4, 2, 2, 0], [3, 2, 1, 0], [3, 2, 1, 0],
  [2, 1, 1, 0], [3, 1, 1, 0], [2, 0, 0, 0], [2, 0, 0, 0], [5, 3, 3, 0], [5, 3, 3, 0], [3, 2, 2, 0], [1, 0, 0, 0]]
#guard pairs.map over == [[2, 0, 0, 0], [3, 1, 0, 0], [4, 3, 3, 0], [4, 3, 3, 0], [2, 1, 1, 0], [3, 1, 1, 0],
  [6, 2, 2, 0], [5, 2, 0, 0]]
#guard others.map over == [[11, 9, 9, 0], [11, 10, 6, 0], [5, 4, 2, 0], [6, 5, 2, 0], [5, 2, 1, 0], [18, 7, 7, 0],
  [17, 7, 6, 0]]
end Tests.AdversarialInstantiation.P1048
