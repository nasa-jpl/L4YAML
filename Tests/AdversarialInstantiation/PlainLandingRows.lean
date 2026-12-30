import Tests.AdversarialInstantiation.PlainHeadRepair
/-! Item 1033: `optAny_land` and `park_land` stated at `PlainP` under the marker premise `¬ SCForbidden`, read
before the premise is bought at `CP`.  Both are read by proof, for every input; the directed rows say where the two
hypotheses on the position hold, on the twins `hdB` (`P1023T.hd_iff`) and `markB` (`P1023T.mark_iff`), tied both
ways by `asked_iff`. -/
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open Tests.AdversarialInstantiation.P1023H (PlainP hdB markB)
open Tests.AdversarialInstantiation.P1030 (plainP_ind)
namespace Tests.AdversarialInstantiation.P1033

/-! ## The two statements, at `PlainP`, under the marker premise -/

def OptAnyLandM : Prop := ∀ (a b : SurfPos) (e : List Event), TOpt TLAnyDocument a b e → Hd PlainP (skipSep a) →
  ¬ SCForbidden (skipSep a) → (skipSep b = skipSep a ∧ e = []) ∨ Land a b e
def ParkLandM : Prop := ∀ (i : String) (s : ScannerState) (a b : SurfPos) (e : List Event),
  (propsOf s).isEmpty = true → Node i s a b e → Hd PlainP (skipSep a) → ¬ SCForbidden (skipSep a) →
  (parkOf s = .value → explicitKey i s (topWidth s) = false → topWidth s + 1 ≤ a.col) →
  (parkOf s = .blockEntry ∨ parkOf s = .key ∨ (parkOf s = .value ∧ explicitKey i s (topWidth s) = true) →
    a.col = topWidth s + 1) →
  (skipSep b = skipSep a ∧ e = []) ∨ Land a b e

/-! ## The grammar read at a `PlainP` character -/

lemma plain_ns {ch : Char} {r : List Char} (h : PlainP ch r) : NsP ch r := flowP_ns h.1

lemma question_blank {r : List Char} {col : Nat} (h : BlockQuestionAt ⟨r, col⟩) : blankHead r = true := by
  have := h.2
  cases r with
  | nil => rfl
  | cons d r =>
    simp only [List.head?_cons, Option.all_some, isBlankBool, isWhiteSpaceBool, isSpaceBool, isTabBool,
      isLineBreakBool, isLineFeedBool, isCarriageReturnBool, Bool.or_eq_true, beq_iff_eq] at this
    simp only [blankHead, List.head?_cons, Option.all_some, Bool.or_eq_true, beq_iff_eq]
    rcases this with (h | h) | (h | h) <;> simp [h]

lemma entry_keyP {k : Nat} {x m : SurfPos} {ev : List Event} (h : TBlockMapEntry k x m ev) (hx : Hd PlainP x) :
    ∃ u e₁ e₂, TImplicitKey x u e₁ ∧ ev = e₁ ++ e₂ ∧ TSeq (Lift (GLit ':')) (Val k) u m e₂ := by
  obtain ⟨ch, r, col, rfl, hp⟩ := hx
  have cn : ∀ {s₁ : SurfPos}, GLit ':' ⟨ch :: r, col⟩ s₁ → SepHead s₁ → False := by
    intro s₁ hl hq
    cases hl; exact plainP_ind (.inr (.inl rfl)) hp ⟨rfl, sepHead_blank hq (by simp)⟩
  have cm : ∀ {s₁ s₂ : SurfPos}, GLit ':' ⟨ch :: r, col⟩ s₁ → SSLComments s₁ s₂ → False := by
    intro s₁ s₂ hl hc
    rcases sslComments_shape' hc with ⟨-, h0⟩ | hh
    · cases hl; simp at h0
    · exact cn hl hh
  cases h with
  | explicit _ _ _ _ _ _ _ _ _ hl hq => cases hl; exact (plainP_ind (.inr (.inr rfl)) hp ⟨rfl, question_blank hq⟩).elim
  | explicitEmpty _ _ _ _ _ hl hq => cases hl; exact (plainP_ind (.inr (.inr rfl)) hp ⟨rfl, question_blank hq⟩).elim
  | implicitKeyNode _ _ s₁ s₂ _ e₁ e₂ hk hl hn =>
    exact ⟨s₁, e₁, e₂, hk, rfl, TSeq.mk (P := Lift (GLit ':')) (Q := Val k) _ _ _ [] _ ⟨hl, rfl⟩ (TAlt.left _ _ _ hn)⟩
  | implicitKeyEmpty _ _ s₁ s₂ _ _ hk hl hc =>
    exact ⟨s₁, ev, [], hk, by simp, TSeq.mk (P := Lift (GLit ':')) (Q := Val k) _ _ _ [] [] ⟨hl, rfl⟩ (TAlt.right _ _ _ ⟨hc, rfl⟩)⟩
  | emptyKeyNode _ _ _ _ _ hl hn => exact (cn hl (node_sepHead hn (by cases hl; simp))).elim
  | emptyKeyEmpty _ _ _ _ hl hc => exact (cm hl hc).elim

lemma entries_keyP {k : Nat} {s x m : SurfPos} {ev : List Event} (hi : SIndent k s x) (h : TBlockMapEntries k s m ev)
    (hx : Hd PlainP x) : ∃ u e₁ e₂, TImplicitKey x u e₁ ∧ ev = e₁ ++ e₂ ∧
      TSeq (Lift (GLit ':')) (TSeq (Val k) (TCompactMapTail k)) u m e₂ := by
  cases h with
  | single _ _ s₁ _ _ hi' he =>
    cases sindent_det hi hi'
    obtain ⟨u, e₁, e₂, hk, rfl, hv⟩ := entry_keyP he hx
    cases hv; rename_i hc hv
    refine ⟨u, e₁, _, hk, ?_, TSeq.mk _ _ _ _ _ hc (TSeq.mk _ _ _ _ [] hv (.nil _ _))⟩
    simp
  | cons _ _ s₁ s₂ _ ev1 ev2 hi' he hl ht =>
    cases sindent_det hi hi'
    obtain ⟨u, e₁, e₂, hk, rfl, hv⟩ := entry_keyP he hx
    cases hv; rename_i hc hv
    refine ⟨u, e₁, _, hk, ?_, TSeq.mk _ _ _ _ _ hc (TSeq.mk _ _ _ _ _ hv (StreamBridge.mapTail_of_entries ht hl))⟩
    simp

lemma node_landP {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hn : n ≤ a.col)
    (h : TBlockNode n c a b e) (hq : Hd PlainP (skipSep a)) : (SSLComments a b ∧ e = []) ∨ Land a b e := by
  rcases node_shape hn h with hc | ⟨-, m₀, hf, hc⟩ | hb | ⟨-, P, e₁, e₂, hp, -⟩
  · exact .inl hc
  · exact .inr (.inl ⟨n, m₀, hf, hc⟩)
  · rcases hb with ⟨-, hs, -⟩ | ⟨k, s₂, c₂, -, hi, he⟩ | ⟨k, s₂, c₂, -, hi, he⟩
    · exact (hq.clash (scl_head hs) fun _ _ p q => by rcases q with rfl | rfl <;> simp [PlainP, FlowP] at p).elim
    · exact (hq.clash (seq_head_at hi he) fun _ _ p q => plainP_ind (.inl rfl) p q).elim
    · obtain ⟨u, e₁, e₂, hk, rfl, hv⟩ := entries_keyP hi he hq
      have hcol : (skipSep a).col = n + k := by rw [sindent_col hi, c₂]; omega
      exact .inr (.inr ⟨u, e₁, e₂, hk, rfl, hcol ▸ hv⟩)
  · exact (hq.clash (props_hd hp) fun _ _ p q => p.2.1 q).elim

lemma indented_landP {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hcol : a.col = n + 1)
    (h : TBlockIndented n c a b e) (hq : Hd PlainP (skipSep a)) : (SSLComments a b ∧ e = []) ∨ Land a b e := by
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
    rw [hs₁] at hq
    obtain ⟨u, k₁, k₂, hk, rfl, hv⟩ := entry_keyP he hq
    cases hv; rename_i hc hv
    have hw : s₁.col = n + 1 + m := by rw [sindent_col hi, hcol]
    refine .inr (.inr ?_)
    rw [hs₁]
    refine ⟨u, k₁, _, hk, ?_, TSeq.mk _ _ _ _ _ hc (TSeq.mk _ _ _ _ _ (hw ▸ hv) (hw ▸ ht))⟩
    simp
  | node _ _ _ _ _ hn => exact node_landP (by omega) hn hq
  | empty _ _ _ _ hc => exact .inl ⟨hc, rfl⟩

lemma val_landP {w : Nat} {a b : SurfPos} {e : List Event} (hcol : w + 1 ≤ a.col) (h : Val w a b e)
    (hq : Hd PlainP (skipSep a)) : (SSLComments a b ∧ e = []) ∨ Land a b e := by
  cases h with
  | left _ _ _ h => exact node_landP hcol h hq
  | right _ _ _ h => exact .inl h

lemma bare_landP {a b : SurfPos} {e : List Event} (h : TLBareDocument a b e) (hq : Hd PlainP (skipSep a)) :
    (SSLComments a b ∧ e = []) ∨ Land a b e := by
  cases h with
  | mk _ _ _ hn _ => exact node_landP (Nat.zero_le _) hn hq

/-- an explicit document starts at a document marker: `---` at the margin in front of a blank or the end -/
lemma explicit_marker {a b : SurfPos} {e : List Event} (h : TLExplicitDocument a b e) :
    skipSep a = a ∧ SCForbidden a := by
  obtain ⟨rest, ev, rfl, -, -, hfol⟩ := explicit_at h
  exact ⟨skipSep_stop (by simp [SepStop]), .directivesEnd rest hfol⟩

/-! ## The two readings: TRUE, for every input -/

/-- **`optAny_land` at `PlainP` under the marker premise.** -/
lemma optAnyLandM : OptAnyLandM := fun a b e h hq hm => by
  cases h with
  | none => exact .inl ⟨rfl, rfl⟩
  | some _ _ _ h =>
    cases h with
    | directive _ _ _ h =>
      have hd := dirDoc_hd h
      rw [← pct_dash_stop (hd.mono fun _ _ => Or.inl)] at hd
      exact (hq.clash hd fun _ _ p q => p.2.2.2 q).elim
    | explicit _ _ _ h => exact (hm (by rw [(explicit_marker h).1]; exact (explicit_marker h).2)).elim
    | bare _ _ _ h =>
      rcases bare_landP h hq with ⟨hc, rfl⟩ | hl
      · exact .inl ⟨(sslComments_skip hc).symm, rfl⟩
      · exact .inr hl

/-- **`park_land` at `PlainP` under the marker premise.** -/
lemma parkLandM : ParkLandM := fun i s a b e hp h hq hm hv hi => by
  have fromC : ∀ {a b e}, (SSLComments a b ∧ e = []) ∨ Land a b e → (skipSep b = skipSep a ∧ e = []) ∨ Land a b e := by
    rintro a b e (⟨hc, rfl⟩ | hl)
    · exact .inl ⟨(sslComments_skip hc).symm, rfl⟩
    · exact .inr hl
  cases hpk : parkOf s <;> simp only [Node, hpk] at h
  · simp only [hp, ↓reduceIte] at h
    cases h; rename_i a₁ e₁ e₂ hpre hdoc
    obtain ⟨hpre, rfl⟩ := hpre
    have hs : skipSep a₁ = skipSep a := by
      cases hpre with
      | comments _ _ hc => exact (gstar_slComment_skip hc).symm
      | bom rest col _ hc =>
        rw [skipSep_stop (by simp [SepStop])] at hq
        obtain ⟨_, _, _, heq, hcp⟩ := hq
        cases heq; exact absurd rfl hcp.2.2.1
    rcases optAnyLandM _ _ _ hdoc (hs ▸ hq) (hs ▸ hm) with ⟨h1, rfl⟩ | hl
    · exact .inl ⟨h1.trans hs, rfl⟩
    · exact .inr (hl.of_skip hs)
  · rcases body_cases h with hb | hc
    · exact fromC (bare_landP hb hq)
    · exact fromC (.inl hc)
  · simp only [hp, ↓reduceIte] at h
    cases h; rename_i a₁ e₁ e₂ hc h
    obtain ⟨hc, rfl⟩ := hc
    cases h; rename_i a₂ e₂ e₃ hc' hdoc
    obtain ⟨hc', rfl⟩ := hc'
    have hs : skipSep a₂ = skipSep a := ((sslComments_skip hc).trans (gstar_slComment_skip hc')).symm
    rcases optAnyLandM _ _ _ hdoc (hs ▸ hq) (hs ▸ hm) with ⟨h1, rfl⟩ | hl
    · exact .inl ⟨h1.trans hs, rfl⟩
    · exact .inr (hl.of_skip hs)
  · cases h; rename_i a₁ e₁ e₂ hc h
    obtain ⟨hc, rfl⟩ := hc
    cases h; rename_i a₂ e₂ e₃ hd h
    cases h; rename_i a₃ e₃ e₄ he hbody
    have hs : skipSep a₁ = skipSep a := by
      rcases hc with hc | hc
      · exact (gstar_slComment_skip hc).symm
      · exact (sslComments_skip hc).symm
    cases hd with
    | nil =>
      obtain ⟨h1, h2⟩ := explicit_marker (.withContent _ _ _ _ he.1 hbody)
      exact (hm (by rw [← hs, h1]; exact h2)).elim
    | cons _ _ _ _ _ h _ =>
      have hd' := directive_head h.1
      rw [← pct_dash_stop (hd'.mono fun _ _ => Or.inl), hs] at hd'
      exact (hq.clash hd' fun _ _ p q => p.2.2.2 q).elim
  ·
    split at h
    · rename_i hx; exact fromC (indented_landP (hi (.inr (.inr ⟨hpk, hx⟩))) h hq)
    · rename_i hx; exact fromC (val_landP (hv hpk (by simpa using hx)) h hq)
  · exact fromC (indented_landP (hi (.inl hpk)) h hq)
  · exact fromC (indented_landP (hi (.inr (.inl hpk))) h hq)
  · exact h.elim
  · exact h.elim

/-! ## The directed rows: where the two hypotheses on the position hold -/

/-- the two hypotheses on the position, as the twins read them -/
def askedB (q : SurfPos) : Bool := hdB (skipSep q) && !markB (skipSep q)
/-- the twin is the two hypotheses, both ways -/
lemma asked_iff {q : SurfPos} : askedB q = true ↔ Hd PlainP (skipSep q) ∧ ¬ SCForbidden (skipSep q) := by
  unfold askedB
  rw [Bool.and_eq_true, P1023T.hd_iff, ← P1023T.mark_iff]; simp

def inputs : List String := ["---", "--- a", "...", " ...", "%YAML 1.2\n---", "-a", ":a", ".a", "?a"]
def pairs : List String := [":", "::", "a\na", "a a", "a", "a ", "? : a", "? ::"]
def at_ (col : Nat) (t : String) : SurfPos := ⟨t.toList, col⟩
/-- at the margin; behind a property (`!t `, the position behind the tag); at a non-zero column; in flow (behind `[`) -/
def margin : List SurfPos := inputs.map (at_ 0)
def behindProp : List SurfPos := inputs.map fun t => at_ 2 (" " ++ t)
def column : List SurfPos := inputs.map (at_ 2)
def inFlow : List SurfPos := inputs.map fun t => at_ 1 (t ++ "]")
def thePairs : List SurfPos := pairs.map (at_ 0)
def read (l : List SurfPos) : List Bool := l.map askedB
def markers (l : List SurfPos) : Nat := (l.filter fun q => markB (skipSep q)).length

def rowMargin : Bool := read margin == [false, false, false, true, false, true, true, true, true] && markers margin == 3
def rowProp : Bool := read behindProp == [true, true, true, true, false, true, true, true, true] && markers behindProp == 0
def rowColumn : Bool := read column == [true, true, true, true, false, true, true, true, true] && markers column == 0
def rowFlow : Bool := read inFlow == [true, true, true, true, false, true, true, true, true] && markers inFlow == 0
def rowPairs : Bool := read thePairs == [false, true, true, true, true, true, false, false] && markers thePairs == 0
#guard rowMargin
#guard rowProp
#guard rowColumn
#guard rowFlow
#guard rowPairs

/-! ## The supplier of the premise the landing lemmas now take -/

/-- **`MarkerSide` is item 1029's `markerFreeAt`**: the premise `walk_bare_plain_of` carries has a supplier. -/
lemma markerSide : L4YAML.Tests.Guards.PlainKeyPieces.MarkerSide := fun i s s' p c path hpre ha =>
  P1029P.markerFreeAt i s p c s' path hpre ha

/-- the bare walk of the plain arm with the marker premise discharged: `BareSides` and `ValStartR` are what is left -/
lemma walk_bare_plain (h : L4YAML.Tests.Guards.PlainKeyPieces.BareSides)
    (hV : L4YAML.Tests.Guards.PlainSidesCorrected.ValStartR) :
    L4YAML.Tests.Guards.NodeWalkPrice.WalkM .bare .plain :=
  L4YAML.Tests.Guards.PlainKeyPieces.walk_bare_plain_of h markerSide hV

run_cmd Lean.Elab.Command.liftCoreM do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let l ← [``plain_ns, ``question_blank, ``entry_keyP, ``entries_keyP, ``node_landP, ``indented_landP, ``val_landP,
    ``bare_landP, ``explicit_marker, ``optAnyLandM, ``parkLandM, ``asked_iff, ``markerSide, ``walk_bare_plain,
    ``follow_marker, ``cp_markerFree, ``optAny_land, ``park_land, ``suffixes_land, ``rest_land,
    ``L4YAML.Tests.Guards.PlainSides.next_key_side, ``L4YAML.Tests.Guards.PlainSides.cursor_plain_sides,
    ``L4YAML.Tests.Guards.PlainSidesCorrected.next_key_sideR, ``L4YAML.Tests.Guards.PlainSidesCorrected.cursor_plain_sidesR,
    ``L4YAML.Tests.Guards.PlainKeyPieces.walk_bare_plain_of].mapM fun n => do
      return (n, (← Lean.collectAxioms n).toList)
  Lean.logInfo m!"ITEM-AXIOMS {l.map fun (n, ax) => (n, ax.length, ax.filter (!std.contains ·))}"
  -- the two that cite the library's production of the plain scan inherit its per-call-site `native_decide` axioms
  let inherits := [``walk_bare_plain, ``L4YAML.Tests.Guards.PlainKeyPieces.walk_bare_plain_of]
  let native (a : Lean.Name) : Bool :=
    a.toString.startsWith "_private.L4YAML.Proofs." && (a.toString.splitOn "._native.native_decide.ax_").length == 2
  unless l.all (fun (n, ax) => ax.all fun a => std.contains a || (inherits.contains n && native a)) do
    throwError "item 1033: a declaration depends on an axiom outside the standard three"
  unless l.all (fun (n, ax) => !inherits.contains n || (ax.filter (!std.contains ·)).length == 29) do
    throwError "item 1033: the inherited native_decide sites moved"
end Tests.AdversarialInstantiation.P1033
