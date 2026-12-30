module

public import Tests.AdversarialInstantiation.KeyDoomSkeleton
public import L4YAML.Proofs.Serialization.TraceOf.KeySide
public import Tests.AdversarialInstantiation.AheadRestNoColon
public meta import Tests.AdversarialInstantiation.KeyDoomSkeleton
public meta import Tests.AdversarialInstantiation.AheadRestNoColon

@[expose] public section

/-!
# The `key` side by the library's `NoColon`, a candidate: one stated piece, no proof

`AskedNoColon` is `SideKey`'s text with `NoColon` behind the step for its conclusion; the library's
`colonKey_of_noColon` assembles the side from it by build, for every input, with no scan premise.
The rows decide `NoColon` itself; which steps are asked is read on Boolean mirrors (`keydoomsweep`): a search.
By that search the candidate is REFUTED at an accepted input: `&x !t b⏎  c` parses and `NoColon` fails behind its asked step.
`KeyColonResidue` is what is left: the side cut by the reason `ColonKey` holds; `asked_of_premises` ties the rows to it.`nodeStepKey` proves the per-step fact `NodeStepKey` for every input; every other link here is stated and unproved.
-/

namespace Tests.AdversarialInstantiation.PKeyAsked
open L4YAML L4YAML.Scanner L4YAML.Surface Tests.AdversarialInstantiation
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.ContentTransports
export L4YAML.Proofs.Serialization.TraceOf.KeySide (KeyLineBehind dispatchContent_key_possible multiline_of_keyLine KeyColonResidue SameLineNoColon residue_of_links keyLineBehind_landed residue_of_sameLine SameLineSaved SameLineUnsaved FreshNodeArm NodeLineContent PropLineBody UnsavedNotOwed sameLineUnsaved_of_notOwed unsavedNotOwed_of_lines residue_of_arms sideKey_all_of_residue NodeStepKey PreLineFlag PreLineRearm NodeColonCheck PreLineWhites NodeLineKeyOn freshNodeArm_of_nodeLineKeyOn nodeLineKeyOn_of_links nodeLineContent_of_links not_nodeLast_docEnd allow_of_nodeLast flowIndicator_allowed nodeStepKey_step nodeStepKey content_arm NodeNic flowIndicator_nic nodeNic_step nodeNic pre_line preLineFlag preLineRearm pre_stay preLineWhites nodeColonCheck nodeLineContent nodeLineKeyOn propLineBody sameLineSaved sideKey)

/-- The candidate: behind every step the `key` side asks about, one of `NoColon`'s four facts. -/
def AskedNoColon (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
    s'.simpleKeyAllowed = false →
    KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c → (PropLast sc → PropOwed sc s_prep s' c) →
    (c = '&' ∨ c = '!' → PropStepClear input sc → PropRunOwed sc s_prep c) →
    NoColon s'

/-- **The assembly**: the candidate gives the `key` side by its `ColonKey` disjunct. -/
lemma sideKey_all_of_askedNoColon (h : ∀ input, AskedNoColon input) : ∀ input, SideKey input :=
  fun input sc s' s_prep c B h0 hp hcs ha h1 h2 h3 =>
    .inr (colonKey_of_noColon ((bundle_of_prefix B.2.2.1).step B.1) h0 (h input sc s' s_prep c B h0 hp hcs ha h1 h2 h3))

/-- A possible saved key's `pos` is a position of the input, its line the breaks before it. Recorded with its rows: no caller, not owed. -/
def KeyPosLine (input : String) : Prop :=
  ∀ s, ScanPrefix input s → s.simpleKey.possible = true →
    ∃ pre rest, s.input.toList = pre ++ rest ∧ listByteSize pre = s.simpleKey.pos.offset ∧
      s.simpleKey.pos.line = lineBreaks pre

/-- The trial: `KeyLineBehind` from the missing link and the landed `KeysBehindCursor`. -/
lemma keyLineBehind_of_posLine {input : String} (h : KeyPosLine input) : KeyLineBehind input := by
  intro s path hp
  obtain ⟨pre, rest, e, z, hl⟩ := h s path hp
  obtain ⟨sp, hc⟩ := corr_of_prefix path
  obtain ⟨p₂, e₂, z₂⟩ := hc.input_prefix
  have hlt := (bundle_of_prefix path).kbc.1 hp
  have h₂ := (hc.line_col p₂ e₂).2.2.2.1
  rw [e] at e₂
  rcases List.append_eq_append_iff.mp e₂ with ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩
  · rw [hl, h₂]; exact lineBreaks_le_append pre t
  · rw [listByteSize_append] at z; omega

/-- The mirror's "the `:` refused" tied to the constant: no `IndicatorStep` takes that `:`. -/
lemma not_indicator_of_refused {t : ScannerState}
    (h : (match scanNextToken_dispatchBlockIndicators (P146.ad (P205.prepS t)) ':' with
      | .ok (some _) => true | _ => false) = false) :
    ∀ p s'', scanNextToken_preprocess t = .ok (some (p, ':')) → ¬ IndicatorStep p s'' ':' := by
  intro p s'' hp hi
  obtain rfl := P205.prepS_eq hp
  unfold P146.ad at h
  rw [hi.2] at h
  cases h

/-- `KeyColonResidue` narrowed to its `?`-pending disjunct: a candidate to test, not the route. -/
def KeyColonPending (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
    s'.simpleKeyAllowed = false → KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c →
    (PropLast sc → PropOwed sc s_prep s' c) → c ≠ '&' → c ≠ '!' → ¬ NoColon s' →
    ∀ q s'', scanNextToken_preprocess s' = .ok (some (q, ':')) → IndicatorStep q s'' ':' →
      ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l

/-- `NoColon` behind each accepted step of a scan, the constant by `decide`. -/
def noColonAt (r : String) : List Bool := Id.run do
  let mut s := scanSeed r
  let mut out : List Bool := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) => out := out ++ [decide (NoColon t)]; s := t
    | _ => fuel := 0
  return out

-- The four separating pairs: the constant separates `:`/`::` and `? : a`/`? ::`, not `a⏎a`/`a a` nor `a`/`a `.
#guard [":", "::", "a\na", "a a", "a", "a ", "? : a", "? ::"].map noColonAt ==
  [[true], [false, true], [false], [false], [false], [false], [false, true, true], [false, false, true]]

-- The candidate's refuting row: an accepted input with `NoColon` false behind every step (no `:` is next there).
#guard (L4YAML.TokenParser.parseYaml "&x !t b\n  c").isOk && noColonAt "&x !t b\n  c" == [false, false, false]

/-- `ColonKey`'s first hypothesis false: no `:` is handed next.  Nothing to prove. -/
lemma colonKey_of_not_colon {sp : SurfPos} {s : ScannerState}
    (h : ∀ p, scanNextToken_preprocess s ≠ .ok (some (p, ':'))) : ColonKey sp s :=
  fun p _ hp _ => absurd hp (h p)

/-- `ColonKey`'s second hypothesis false: the dispatcher refuses the `:`.  Nothing to prove. -/
lemma colonKey_of_refused {sp : SurfPos} {s : ScannerState}
    (h : ∀ p s'', scanNextToken_preprocess s = .ok (some (p, ':')) → ¬ IndicatorStep p s'' ':') : ColonKey sp s :=
  fun p s'' hp hi => absurd hi (h p s'' hp)

/-- The first candidate for `FreshNodeArm`, REFUTED on the mirror at a refused step (`|⏎ a\\x01b`: a block scalar ends at a
character off the line, the key flag up); `NodeLineKeyOn` is the candidate that stands. -/
def NodeLineKey (input : String) : Prop :=
  ∀ s p c, ScanPrefix input s → s.flowLevel = 0 → scanNextToken_preprocess s = .ok (some (p, c)) →
    NodeLast s → p.line = s.line → s.col ≠ 0 → p.simpleKeyAllowed = false

lemma freshNodeArm_of_nodeLineKey {input : String} (h : NodeLineKey input) : FreshNodeArm input :=
  fun s p _ path h0 _ hp _ _ ha _ _ hN hl hz => by rw [h s p _ path h0 hp hN hl hz] at ha; cases ha

/-- The two classes give `SameLineNoColon`, and with the missing link the residue: by build. -/
lemma residue_of_classes {input : String} (hk : KeyPosLine input) (h1 : SameLineSaved input)
    (h2 : SameLineUnsaved input) : KeyColonResidue input :=
  residue_of_links (keyLineBehind_of_posLine hk) fun sc s' s_prep c B h0 hp hcs ha hK hP ha' hb hl => by
    cases h : s_prep.simpleKeyAllowed with
    | true => exact h1 sc s' s_prep c B h0 hp hcs ha hK hP ha' hb hl h
    | false => exact h2 sc s' s_prep c B h0 hp hcs ha hK hP ha' hb hl h

/-- The residue's conclusion where the mirror reads no inherited key's `:` (the three disjuncts, never a frame). -/
lemma residue_of_mirror {t q s'' : ScannerState} (h : P287.keyColonB t = false)
    (hq : scanNextToken_preprocess t = .ok (some (q, ':'))) (hi : IndicatorStep q s'' ':') :
    q.simpleKey.pos.offset = q.offset ∨ q.simpleKey.possible = false ∨
      ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l := by
  have he := P205.prepS_eq hq
  have hpre : P287.preB t ':' = true := by unfold P287.preB; rw [hq]; simp
  simp only [P287.keyColonB, hpre, Bool.true_and, ← he, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
  rcases h with ((h | h) | h) | h
  rotate_left 3
  · have h2 := hi.2
    unfold P146.ad at h
    rw [h2] at h
    cases h
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ?_)
    cases hl : q.explicitKeyLine with
    | none => rw [hl] at h; cases h
    | some l =>
      rw [hl] at h
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, bne_eq_false_iff_eq] at h
      exact ⟨l, rfl, h.1, h.2⟩

/-- "Asked", the mirror the sweep reads: no decided refutation of `KeyOwed`, `PropOwed`, `PropRunOwed` at the step. -/
def askedB (s p t : ScannerState) (c : Char) (b : Bool) : Bool :=
  !(P278.clearB s p t c || P285.compactClearB s p t c ||
      (c != '&' && c != '*' && c != '!' && c != '|' && c != '>' && p.simpleKeyAllowed &&
        (t.line != p.line || p.implicitValueLine == some p.line ||
          (match p.indents.back? with | some top => top.isSequence && top.column == (p.col : Int) | none => false)))) &&
    !(P278.propB s && P281.propClearB s p t c) && !((c == '&' || c == '!') && b && P287.propRunClearB s)

/-- **The tie, one direction**: the side's premises at a step of the walk give the mirror; the rows bound the constant. -/
lemma asked_of_premises {input : String} {s p t : ScannerState} {c : Char} {b : Bool} (fp : P287.FlagPath input s b)
    (h0 : s.flowLevel = 0) (hp : scanNextToken_preprocess s = .ok (some (p, c)))
    (hK : KeyOwed ⟨input.toList, 0⟩ s p t c) (hP : PropLast s → PropOwed s p t c)
    (hR : c = '&' ∨ c = '!' → PropStepClear input s → PropRunOwed s p c) : askedB s p t c b = true := by
  simp only [askedB, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine Bool.eq_false_iff.mpr fun h => ?_
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact P278.clear_sound hp h hK
    · exact P285.compactClear_sound hp h hK
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, ha⟩, hl⟩ := h
      refine SavedBody.not_keyOwed ⟨c1, c2, c3, ha, ?_⟩ c4 c5 hK
      rcases hl with (hl | hl) | hl
      · exact .inl hl
      · exact .inr (.inl hl)
      · refine .inr (.inr ?_)
        cases hb : p.indents.back? with
        | none => rw [hb] at hl; cases hl
        | some top =>
          rw [hb] at hl
          simp only [Bool.and_eq_true, beq_iff_eq] at hl
          exact ⟨top, rfl, hl.1, hl.2⟩
  · refine Bool.eq_false_iff.mpr fun h => ?_
    simp only [Bool.and_eq_true] at h
    exact P281.propClear_sound h.2 (hP (P278.prop_iff.mpr h.1))
  · refine Bool.eq_false_iff.mpr fun h => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact P287.propRunClear_sound hp h.2 (hR h.1.1 (P287.propStepClear_of_flag fp h.1.2 h0))

/-- The characters of `input` from byte `p`, by fuel: the list `CharsFromOffset` relates to `p`. -/
def charsFrom (input : String) : Nat → Nat → List Char
  | 0, _ => []
  | f + 1, p => if p ≥ input.utf8ByteSize then [] else
      String.Pos.Raw.get input ⟨p⟩ :: charsFrom input f (String.Pos.Raw.next input ⟨p⟩).byteIdx

lemma charsFrom_spec (input : String) : ∀ f p, input.utf8ByteSize ≤ p + f →
    CharsFromOffset input p (charsFrom input f p) := by
  intro f
  induction f with
  | zero => intro p h; exact .at_end p (by omega)
  | succ f ih =>
    intro p h
    unfold charsFrom
    split
    · exact .at_end p (by omega)
    · refine .cons p (by omega) _ _ rfl (ih _ ?_)
      have := Char.utf8Size_pos (String.Pos.Raw.get input ⟨p⟩)
      simp only [String.Pos.Raw.next, String.Pos.Raw.byteIdx_add_char]
      omega

instance (c : Char) : Decidable (L4YAML.Proofs.LineOpenGuard.OffLine c) := by
  unfold L4YAML.Proofs.LineOpenGuard.OffLine; infer_instance

/-- The mirror of `LineStop OffLine` on a list. -/
def restOffB : List Char → Bool
  | [] => true
  | c :: r => if c = ' ' ∨ c = '\t' then restOffB r else decide (L4YAML.Proofs.LineOpenGuard.OffLine c)

lemma restOffB_iff : ∀ l, restOffB l = true ↔ L4YAML.Proofs.LineOpenGuard.LineStop L4YAML.Proofs.LineOpenGuard.OffLine l := by
  intro l
  induction l with
  | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
  | cons c r ih =>
    unfold restOffB
    split
    next hw =>
      refine ⟨fun h => .white hw (ih.1 h), fun h => ?_⟩
      cases h with
      | stop _ hnw _ => exact absurd hw hnw
      | white _ t => exact ih.2 t
    next hw =>
      refine ⟨fun h => .stop r hw (of_decide_eq_true h), fun h => ?_⟩
      cases h with
      | stop _ _ hst => exact decide_eq_true hst
      | white hw' _ => exact absurd hw' hw

/-- The mirror of `NodeLast`. -/
def nodeLastB (s : ScannerState) : Bool :=
  match s.tokens.back? with
  | some t => t.val.isNodeBody || (match t.val with | .flowSequenceEnd => true | .flowMappingEnd => true | _ => false)
  | none => false

lemma nodeLastB_iff (s : ScannerState) : nodeLastB s = true ↔ NodeLast s := by
  unfold nodeLastB NodeLast
  cases h : s.tokens.back? with
  | none => simp
  | some t =>
    simp only [Option.some.injEq, exists_eq_left', Bool.or_eq_true]
    refine or_congr Iff.rfl ?_
    cases t.val <;> simp

/-- The mirror of `NodeStepKey`'s body at a state. -/
def nodeStepB (s : ScannerState) : Bool :=
  !(s.flowLevel == 0 && nodeLastB s) || !s.simpleKeyAllowed || s.col == 0 ||
    restOffB (charsFrom s.input (s.input.utf8ByteSize - s.offset) s.offset)

/-- The tie, both ways: the mirror is `NodeStepKey`'s body at the state. -/
lemma nodeStepB_iff (s : ScannerState) : nodeStepB s = true ↔ (s.flowLevel = 0 → NodeLast s →
    s.simpleKeyAllowed = false ∨ s.col = 0 ∨
      L4YAML.Proofs.LineOpenGuard.RestStop L4YAML.Proofs.LineOpenGuard.OffLine s) := by
  have hr : restOffB (charsFrom s.input (s.input.utf8ByteSize - s.offset) s.offset) = true ↔
      L4YAML.Proofs.LineOpenGuard.RestStop L4YAML.Proofs.LineOpenGuard.OffLine s := by
    have hc := charsFrom_spec s.input (s.input.utf8ByteSize - s.offset) s.offset (by omega)
    rw [restOffB_iff]
    exact ⟨fun h l hl => by rw [CharsFromOffset_unique hl hc]; exact h, fun h => h _ hc⟩
  unfold nodeStepB
  rw [← nodeLastB_iff, ← hr]
  cases s.simpleKeyAllowed <;> cases nodeLastB s <;> by_cases h0 : s.flowLevel = 0 <;> by_cases hz : s.col = 0 <;>
    simp [h0, hz]

/-- The mirror of `NodeLineKeyOn`'s body at a state. -/
def nodeLineOnB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (p, c)) => !(s.flowLevel == 0 && nodeLastB s && p.line == s.line && s.col != 0 &&
      !decide (c = ' ' ∨ c = '\t') && !decide (L4YAML.Proofs.LineOpenGuard.OffLine c)) || !p.simpleKeyAllowed
  | _ => true

/-- The tie, both ways: the mirror is `NodeLineKeyOn`'s body at the state. -/
lemma nodeLineOnB_iff (s : ScannerState) : nodeLineOnB s = true ↔ ∀ p c, s.flowLevel = 0 →
    scanNextToken_preprocess s = .ok (some (p, c)) → NodeLast s → p.line = s.line → s.col ≠ 0 →
    ¬(c = ' ' ∨ c = '\t') → ¬ L4YAML.Proofs.LineOpenGuard.OffLine c → p.simpleKeyAllowed = false := by
  unfold nodeLineOnB
  simp only [← nodeLastB_iff]
  cases h : scanNextToken_preprocess s with
  | error e => simp
  | ok o =>
    cases o with
    | none => simp
    | some pc =>
      obtain ⟨p, c⟩ := pc
      simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq, and_imp]
      constructor
      · rintro hb p' c' h0 rfl rfl hN hl hz hw ho
        simpa [h0, hN, hl, hz, hw, ho] using hb
      · intro hb
        have := hb p c
        by_cases h0 : s.flowLevel = 0 <;> by_cases hN : nodeLastB s = true <;> by_cases hl : p.line = s.line <;>
          by_cases hz : s.col = 0 <;> by_cases hw : (c = ' ' ∨ c = '\t') <;>
          by_cases ho : L4YAML.Proofs.LineOpenGuard.OffLine c <;> simp_all

/-! ## `NodeStepKey` for every input -/

/-! ### The links of `NodeLineContent` and `NodeLineKeyOn`: mirrors tied both ways, then the links -/

/-- The tie of the content arm's mirror, both ways, at a step outside flow. -/
lemma contentArmB_iff {s p t : ScannerState} {c : Char} (h_ok : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (h0 : s.flowLevel = 0) :
    P287.contentArmB s c = true ↔ ContentStep p t c := by
  constructor
  · intro h
    obtain ⟨h1, h2, -⟩ := P287.contentStep_of h h_ok
    rw [hp] at h1
    obtain ⟨rfl, -⟩ : p = P205.prepS s ∧ c = c := by simpa using h1
    exact h2
  · intro hc
    obtain ⟨hG, hb⟩ := content_arm h_ok hp hc h0
    obtain rfl := P205.prepS_eq hp
    have hnb := hc.2.1
    have hd := hc.1
    unfold scanNextToken at h_ok
    simp only [bind, Except.bind, pure, Except.pure] at h_ok
    rw [hp] at h_ok
    simp only at h_ok
    split at h_ok
    · simp at h_ok
    rename_i u1 h1
    split at h_ok
    · simp at h_ok
    rename_i u2 h2
    rw [hG.1] at h_ok
    simp only at h_ok
    split at h_ok
    · simp at h_ok
    rename_i u3 h3
    split at h_ok
    · simp at h_ok
    rename_i u4 h4
    rw [hG.2] at h_ok
    simp only at h_ok
    rw [hb] at h_ok
    simp only at h_ok
    split at h_ok
    · simp at h_ok
    rename_i u5 h5
    have h5' : scanNextToken_checkAdjacentValue (adOf (P205.prepS s)) c = .ok u5 := h5
    have hnb' : (adOf (P205.prepS s)).col = 0 → atDocumentBoundary (adOf (P205.prepS s)) = false := hnb
    have e : P146.ad (P205.prepS s) = adOf (P205.prepS s) := rfl
    simp only [P287.contentArmB, P287.gatesB, P287.preB, e, hp, h1, h2, h3, h4, h5', hG.1, hG.2, hb, hd, P287.okU,
      P287.okN, Bool.and_true, beq_self_eq_true, Bool.not_false, Bool.true_and, Bool.or_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true']
    by_cases hz : (adOf (P205.prepS s)).col = 0
    · exact .inr (hnb' hz)
    · exact .inl hz

/-- The mirror of `NodeLineContent`'s body at a state. -/
def nodeLineContentB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s, scanNextToken s with
  | .ok (some (p, c)), .ok (some _) =>
      !(s.flowLevel == 0 && P287.contentArmB s c && nodeLastB s) || p.simpleKeyAllowed
  | _, _ => true

/-- The tie, both ways: the mirror is `NodeLineContent`'s body at the state. -/
lemma nodeLineContentB_iff (s : ScannerState) : nodeLineContentB s = true ↔ ∀ p t c, s.flowLevel = 0 →
    scanNextToken s = .ok (some t) → scanNextToken_preprocess s = .ok (some (p, c)) → ContentStep p t c →
    NodeLast s → p.simpleKeyAllowed = true := by
  unfold nodeLineContentB
  constructor
  · intro hb p t c h0 h_ok hp hc hN
    rw [hp, h_ok] at hb
    simpa [h0, (contentArmB_iff h_ok hp h0).2 hc, (nodeLastB_iff s).2 hN] using hb
  · intro h
    split
    · rename_i p c t hp h_ok
      by_cases h0 : s.flowLevel = 0
      · by_cases ha : P287.contentArmB s c = true
        · by_cases hN : nodeLastB s = true
          · simp [h p t c h0 h_ok hp ((contentArmB_iff h_ok hp h0).1 ha) ((nodeLastB_iff s).1 hN)]
          · simp [hN]
        · simp [ha]
      · simp [h0]
    · rfl

/-- The mirror of `PropLineBody`'s body at a state. -/
def propLineBodyB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s, scanNextToken s with
  | .ok (some (p, c)), .ok (some _) =>
      !(s.flowLevel == 0 && P287.contentArmB s c && P278.propB s && !p.simpleKeyAllowed && c != '&' && c != '!') ||
        (c != '*' && p.offset != s.offset)
  | _, _ => true

/-- The tie, both ways: the mirror is `PropLineBody`'s body at the state, `PropLast` for the property's step. -/
lemma propLineBodyB_iff (s : ScannerState) : propLineBodyB s = true ↔ ∀ p t c, s.flowLevel = 0 →
    scanNextToken s = .ok (some t) → scanNextToken_preprocess s = .ok (some (p, c)) → ContentStep p t c →
    PropLast s → p.simpleKeyAllowed = false → c ≠ '&' → c ≠ '!' → c ≠ '*' ∧ p.offset ≠ s.offset := by
  unfold propLineBodyB
  constructor
  · intro hb p t c h0 h_ok hp hc hP hs ha hb'
    rw [hp, h_ok] at hb
    simpa [h0, (contentArmB_iff h_ok hp h0).2 hc, P278.prop_iff.1 hP, hs, ha, hb'] using hb
  · intro h
    split
    · rename_i p c t hp h_ok
      by_cases h0 : s.flowLevel = 0
      · by_cases ha : P287.contentArmB s c = true
        · by_cases hP : P278.propB s = true
          · cases hs : p.simpleKeyAllowed with
            | true => simp
            | false =>
              by_cases h1 : c = '&'
              · simp [h1]
              by_cases h2 : c = '!'
              · simp [h2]
              have := h p t c h0 h_ok hp ((contentArmB_iff h_ok hp h0).1 ha) (P278.prop_iff.2 hP) hs h1 h2
              simp [this.1, this.2]
          · simp [hP]
        · simp [ha]
      · simp [h0]
    · rfl

/-- `NodeLineContent` is its mirror at every state of the scan. -/
lemma nodeLineContent_iff_rows (input : String) :
    NodeLineContent input ↔ ∀ s, ScanPrefix input s → nodeLineContentB s = true :=
  ⟨fun h s path => (nodeLineContentB_iff s).2 fun p t c h0 h_ok hp hc hN => h s p t c path h0 h_ok hp hc hN,
    fun h s p t c path h0 h_ok hp hc hN => (nodeLineContentB_iff s).1 (h s path) p t c h0 h_ok hp hc hN⟩

/-- `PropLineBody` is its mirror at every state of the scan: behind a content step a property's step is `PropLast`. -/
lemma propLineBody_iff_rows (input : String) :
    PropLineBody input ↔ ∀ s, ScanPrefix input s → propLineBodyB s = true := by
  constructor
  · intro h s path
    refine (propLineBodyB_iff s).2 fun p t c h0 h_ok hp hc hP hs ha hb => ?_
    have hd := (L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp).symm.trans hc.1
    rcases stand path h0 hd with ⟨hN, -⟩ | ⟨r, hr⟩ | ⟨hn, -⟩
    · exact absurd hP hN.not_propLast
    · exact h r s p t c hr h0 h_ok hp hc hs ha hb
    · exact absurd hP hn
  · intro h r s p t c hr h0 h_ok hp hc hs ha hb
    obtain ⟨pr, hstep, -, q, d, -, hqc, hd⟩ := hr
    exact (propLineBodyB_iff s).1 (h s (.step pr hstep)) p t c h0 h_ok hp hc (propLast_of_prop hqc.2.2 hd) hs ha hb

/-- The mirror of `NodeNic`'s body at a state. -/
def nodeNicB (s : ScannerState) : Bool :=
  !(s.flowLevel == 0 && nodeLastB s) || !s.needIndentCheck || s.col == 0 ||
    restOffB (charsFrom s.input (s.input.utf8ByteSize - s.offset) s.offset)

/-- The tie, both ways: the mirror is `NodeNic`'s body at the state. -/
lemma nodeNicB_iff (s : ScannerState) : nodeNicB s = true ↔ (s.flowLevel = 0 → NodeLast s →
    s.needIndentCheck = false ∨ s.col = 0 ∨
      L4YAML.Proofs.LineOpenGuard.RestStop L4YAML.Proofs.LineOpenGuard.OffLine s) := by
  have hr : restOffB (charsFrom s.input (s.input.utf8ByteSize - s.offset) s.offset) = true ↔
      L4YAML.Proofs.LineOpenGuard.RestStop L4YAML.Proofs.LineOpenGuard.OffLine s := by
    have hc := charsFrom_spec s.input (s.input.utf8ByteSize - s.offset) s.offset (by omega)
    rw [restOffB_iff]
    exact ⟨fun h l hl => by rw [CharsFromOffset_unique hl hc]; exact h, fun h => h _ hc⟩
  unfold nodeNicB
  rw [← nodeLastB_iff, ← hr]
  cases s.needIndentCheck <;> cases nodeLastB s <;> by_cases h0 : s.flowLevel = 0 <;> by_cases hz : s.col = 0 <;>
    simp [h0, hz]

/-! ### The links proved -/

section
open L4YAML.Proofs.StreamAccum L4YAML.Proofs L4YAML.CharPredicates L4YAML.Proofs.SurfaceSpan

end

/-- `SameLineSaved`'s mirror at a state. It asks at MORE steps than the constant: `askedB` only excludes the decided
refutations of `KeyOwed` and `PropOwed`, and the step's `Depth0`, `TFrames0`, `PropColonKey` are not read. -/
def sameLineSavedB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s, scanNextToken s with
  | .ok (some (p, c)), .ok (some t) =>
      !(s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && !t.simpleKeyAllowed && askedB s p t c false &&
        c != '&' && c != '!' && (t.line == p.line || c == '*') && p.simpleKeyAllowed) || decide (NoColon t)
  | _, _ => true

/-- The tie, the mirror's way: where the mirror asks, it is `NoColon` at the stepped state, both ways. -/
lemma sameLineSavedB_iff {s p t : ScannerState} {c : Char} (hp : scanNextToken_preprocess s = .ok (some (p, c)))
    (h_ok : scanNextToken s = .ok (some t)) (h0 : s.flowLevel = 0) (h0' : t.flowLevel = 0) (hc : ContentStep p t c)
    (ha : t.simpleKeyAllowed = false) (hq : askedB s p t c false = true) (n1 : c ≠ '&') (n2 : c ≠ '!')
    (hl : t.line = p.line ∨ c = '*') (hs : p.simpleKeyAllowed = true) : sameLineSavedB s = true ↔ NoColon t := by
  unfold sameLineSavedB
  rw [hp, h_ok]
  simp only [h0, h0', (contentArmB_iff h_ok hp h0).2 hc, ha, hq, hs]
  rcases hl with hl | hl <;> simp [n1, n2, hl]

/-- The tie, the constant's way: the mirror at every state of the scan gives `SameLineSaved`. The converse does not
hold as stated: `KeyOwed` is not decided, the mirror asks wherever it is not refuted. -/
lemma sameLineSaved_of_rows {input : String} (h : ∀ s, ScanPrefix input s → sameLineSavedB s = true) :
    SameLineSaved input := by
  rintro sc s' s_prep c ⟨h_ok, hf0, path, -⟩ h0 hp hc hta hK hP n1 n2 hl ha
  obtain ⟨b, fp⟩ := P287.flagPath_of_prefix path
  have hq := asked_of_premises (b := b) fp hf0 hp hK hP (fun h => (h.elim n1 n2).elim)
  have hq' : askedB sc s_prep s' c false = true := by
    simpa [askedB, n1, n2] using hq
  exact (sameLineSavedB_iff hp h_ok hf0 h0 hc hta hq' n1 n2 hl ha).1 (h sc path)

open L4YAML.Proofs.StreamAccum L4YAML.Proofs.DirectiveRuns L4YAML.Proofs.DirectiveReplay
open L4YAML.Proofs L4YAML.CharPredicates
open L4YAML.Proofs.IndentStackCover (FrameLevel)

/-- The library lemmas whose call-site `native_decide` axioms `sideKey` inherits. -/
def sideKeyNative : List Lean.Name := [``L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ,
  ``L4YAML.Proofs.ScalarProduction.isPlainSafe_not_newline, ``L4YAML.Proofs.ScannerPlainContent.getLast_append_space,
  ``L4YAML.Proofs.ScannerPlainContent.head_space, ``L4YAML.Proofs.ScannerPlainContent.noColonSpaceProp_space,
  ``L4YAML.Proofs.ScannerPlainContent.noFlowIndicatorsProp_space, ``L4YAML.Proofs.ScannerPlainContent.noSpaceHashProp_space,
  ``L4YAML.Proofs.ScannerPlainScalar.canStart_not_linebreak, ``L4YAML.Proofs.ScannerPlainScalar.canStart_not_whitespace,
  ``L4YAML.Proofs.ScannerProofs.isFlowIndicator_implies_isIndicator]
run_cmd Lean.Elab.Command.liftCoreM do
  for n in [``propLineBody, ``sameLineSaved, ``sideKey] do
    for a in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a || sideKeyNative.any (fun n => ((toString a).splitOn (toString n ++ "._native.native_decide")).length > 1) do
        throwError "{n} depends on {a}"

end Tests.AdversarialInstantiation.PKeyAsked
