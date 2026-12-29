import Tests.Guards.Proofs.PlainSidesCorrected
import Tests.Guards.Proofs.PlainKeyShared
/-! Item 1022: the two loop facts of `PlainSidesCorrected`, along `collectPlainScalarLoop`. -/
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.ContentBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix adOf corr_of_prefix adOf_peek)
open L4YAML.Proofs.PropsAdjacent (adOf_inFlow adOf_line)
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.PlainSides L4YAML.Tests.Guards.PlainSidesCorrected L4YAML.Tests.Guards.PlainKeyShared
namespace L4YAML.Tests.Guards.PlainLoopFacts

/-- no break among the characters -/
def NoBreak (m : List Char) : Prop := ∀ ch ∈ m, ch ≠ '\n' ∧ ch ≠ '\r'

/-- at a `:` with a blank, a break or the end behind it the walk stops where it stands -/
lemma colon_stops {q : ScannerState} {r : List Char} {content spaces : String} (hpa : q.peekAt? 1 = r.head?)
    (hr : colonEnd r = true) :
    ∃ res, collectPlainScalar_terminates? ':' q content spaces false = some res ∧ res.state = q := by
  unfold collectPlainScalar_terminates?
  cases r with
  | nil => simp [hpa]
  | cons x r' =>
    have hx : isBlankBool x = true := by
      simp only [colonEnd, List.head?_cons, Option.all_some, Bool.or_eq_true, beq_iff_eq] at hr
      rcases hr with ((rfl | rfl) | rfl) | rfl <;> decide
    simp [hpa, hx]

/-- **The loop keeps the line** while a `:` with a blank, a break or the end behind it stands in front of the
first break. -/
lemma loop_line (fuel : Nat) : ∀ (q : ScannerState) (sp : SurfPos) (w r : List Char) (content spaces : String)
    (ci ie : Nat) (res : PlainScalarResult), ScannerSurfCorr q sp → sp.chars = w ++ ':' :: r → NoBreak w →
    colonEnd r = true → collectPlainScalarLoop q content spaces fuel false ci ie = .ok res →
    res.state.line = q.line := by
  induction fuel with
  | zero => intro q sp w r content spaces ci ie res _ _ _ _ h; unfold collectPlainScalarLoop at h; cases h; rfl
  | succ n ih =>
    intro q sp w r content spaces ci ie res hc hs hw hr h
    unfold collectPlainScalarLoop at h
    have hpk := peek_eq_head_of_corr hc
    cases w with
    | nil =>
      obtain ⟨x, hx, hxs⟩ := colon_stops (content := content) (spaces := spaces)
        (by rw [peekAt_of_corr hc 1, hs]; cases r <;> rfl) hr
      simp only [hs, List.nil_append, List.head?_cons] at hpk
      simp only [hpk, hx] at h
      cases h; rw [hxs]
    | cons ch w' =>
      simp only [hs, List.cons_append, List.head?_cons] at hpk
      obtain ⟨h1, h2⟩ := hw ch (by simp)
      have hadv : q.advance.line = q.line := advance_preserves_line_of_ne_break q ch hpk h1 h2
      obtain ⟨sp', hc', hs'⟩ := L4YAML.Proofs.StructureCoupling.advance_corr_tail q sp hc
        (by rw [hs]; simpa using Ne.symm h2 |>.symm)
      have hs'' : sp'.chars = w' ++ ':' :: r := by rw [hs', hs]; rfl
      have hw' : NoBreak w' := fun x hx => hw x (List.mem_cons_of_mem _ hx)
      have hb : isLineBreakBool ch = false := by
        simp [isLineBreakBool, isLineFeedBool, isCarriageReturnBool, h1, h2]
      simp only [hpk, hb, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i x hx; cases h
        rw [L4YAML.Proofs.ScalarWalkColFloor.terminates?_state hx]
      · split at h
        · rw [ih _ _ _ _ _ _ _ _ _ hc' hs'' hw' hr h, hadv]
        · split at h
          · cases h; rfl
          · rw [ih _ _ _ _ _ _ _ _ _ hc' hs'' hw' hr h, hadv]

/-! ## What the grammar's key reads in front of its `:` -/

lemma safe_noBreak {k : YamlContext} {ch : Char} (h : isNsPlainSafe k ch) : ch ≠ '\n' ∧ ch ≠ '\r' := by
  have h' : isNsChar ch := by cases k <;> first | exact h | exact h.1
  refine ⟨?_, ?_⟩ <;> rintro rfl <;> exact h'.1 (by simp [isLineBreakProp, isLineFeedProp, isCarriageReturnProp])
lemma first_mid {k : YamlContext} {a b : SurfPos} (h : SNsPlainFirst k a b) :
    ∃ ch, a.chars = ch :: b.chars ∧ ch ≠ '\n' ∧ ch ≠ '\r' := by
  cases h with
  | nonIndicator ch _ _ hs => exact ⟨ch, rfl, safe_noBreak hs⟩
  | dashSafe => exact ⟨'-', rfl, by decide⟩
  | colonSafe => exact ⟨':', rfl, by decide⟩
  | questionSafe => exact ⟨'?', rfl, by decide⟩
lemma char_mid {k : YamlContext} {a b : SurfPos} (h : SNsPlainChar k a b) :
    ∃ ch, a.chars = ch :: b.chars ∧ ch ≠ '\n' ∧ ch ≠ '\r' := by
  cases h with
  | safe ch _ _ hs => exact ⟨ch, rfl, safe_noBreak hs⟩
  | colonSafe => exact ⟨':', rfl, by decide⟩
lemma whites_mid {a b : SurfPos} (h : GStar SSWhite a b) : ∃ m, a.chars = m ++ b.chars ∧ NoBreak m := by
  obtain ⟨ws, h1, h2, -⟩ := GStar_SSWhite_chars' h
  exact ⟨ws, h1, fun ch hc => by
    have := h2 ch hc
    constructor <;> rintro rfl <;> revert this <;> decide⟩
lemma entry_mid {k : YamlContext} {a b : SurfPos} (h : SNbNsPlainInLineEntry k a b) :
    ∃ m, a.chars = m ++ b.chars ∧ NoBreak m := by
  cases h with
  | mk _ _ hw hc =>
    obtain ⟨m, h1, h2⟩ := whites_mid hw
    obtain ⟨ch, h3, h4⟩ := char_mid hc
    exact ⟨m ++ [ch], by simp [h1, h3], fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact h2 x hx
      · obtain rfl := List.mem_singleton.1 hx; exact h4⟩
  | hash _ hl => cases hl; exact ⟨['#'], rfl, by simp [NoBreak]⟩
lemma entries_mid {k : YamlContext} {a b : SurfPos} (h : GStar (SNbNsPlainInLineEntry k) a b) :
    ∃ m, a.chars = m ++ b.chars ∧ NoBreak m := by
  induction h with
  | nil _ => exact ⟨[], rfl, fun _ hx => by cases hx⟩
  | cons _ _ _ hx _ ih =>
    obtain ⟨m, h3, h4⟩ := ih
    obtain ⟨m', h5, h6⟩ := entry_mid hx
    exact ⟨m' ++ m, by simp [h5, h3], fun x hx => (List.mem_append.1 hx).elim (h6 x) (h4 x)⟩
/-- a one-line plain reads at least one character and no break -/
lemma oneLine_mid {k : YamlContext} {a b : SurfPos} (h : SNsPlainOneLine k a b) :
    ∃ ch m, a.chars = ch :: m ++ b.chars ∧ NoBreak (ch :: m) := by
  cases h with
  | mk _ _ hf he =>
    obtain ⟨ch, h1, h2⟩ := first_mid hf
    obtain ⟨m, h3, h4⟩ := entries_mid he
    exact ⟨ch, m, by simp [h1, h3], fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h2
      · exact h4 x hx⟩


/-- no plain scalar starts at `[` or `{` -/
lemma start_ne {ch : Char} {nx : Option Char} (h : canStartPlainScalarBool ch nx false = true) :
    ch ≠ '[' ∧ ch ≠ '{' := by
  constructor <;> rintro rfl <;> unfold canStartPlainScalarBool at h <;> rw [ite_eq_right (by decide)] at h <;>
    revert h <;> decide

/-- a flow node at a character the plain arm dispatches is a one-line plain -/
lemma node_plain {ch : Char} {r0 : List Char} {col : Nat} {m : SurfPos} {e : List Event} {nx : Option Char}
    (h : TFlowNode 0 .blockKey ⟨ch :: r0, col⟩ m e) (hst : canStartPlainScalarBool ch nx false = true)
    (h7 : ch ≠ '&' ∧ ch ≠ '*' ∧ ch ≠ '!' ∧ ch ≠ '"' ∧ ch ≠ '\'') : SNsPlainOneLine .blockKey ⟨ch :: r0, col⟩ m := by
  obtain ⟨hb, hc⟩ := start_ne hst
  have hp : ∀ {m e}, TCNsProperties 0 .blockKey ⟨ch :: r0, col⟩ m e → False := fun h => by
    rcases props_head h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · exact h7.2.2.1 rfl
    · exact h7.1 rfl
  cases h with
  | alias _ _ _ _ _ h => obtain ⟨_, _, h⟩ := alias_head h.1; cases h; exact (h7.2.1 rfl).elim
  | content _ _ _ _ _ h =>
    cases h with
    | plain _ _ _ _ hp => exact hp
    | flowSeq _ _ _ _ _ hx =>
      cases hx with
      | empty _ _ _ _ _ _ hl _ _ => cases hl; exact (hb rfl).elim
      | nonempty _ _ _ _ _ _ _ _ hl _ _ _ => cases hl; exact (hb rfl).elim
    | flowMap _ _ _ _ _ hx =>
      cases hx with
      | empty _ _ _ _ _ _ hl _ _ => cases hl; exact (hc rfl).elim
      | nonempty _ _ _ _ _ _ _ _ hl _ _ _ => cases hl; exact (hc rfl).elim
    | singleQ _ _ _ _ hx => cases hx with | mk => cases ‹GLit '\'' ⟨ch :: r0, col⟩ _›; exact (h7.2.2.2.2 rfl).elim
    | doubleQ _ _ _ _ hx => cases hx with | mk => cases ‹GLit '"' ⟨ch :: r0, col⟩ _›; exact (h7.2.2.2.1 rfl).elim
  | propsContent _ _ _ _ _ _ _ _ h => exact (hp h).elim
  | propsEmpty _ _ _ _ _ h => exact (hp h).elim

/-- **The grammar's key reads no break**: an implicit key at a character the plain arm dispatches is that
character's line up to its end. -/
lemma key_mid {ch : Char} {r0 : List Char} {col : Nat} {u : SurfPos} {e : List Event} {nx : Option Char}
    (hk : TImplicitKey ⟨ch :: r0, col⟩ u e) (hst : canStartPlainScalarBool ch nx false = true)
    (h7 : ch ≠ '&' ∧ ch ≠ '*' ∧ ch ≠ '!' ∧ ch ≠ '"' ∧ ch ≠ '\'') : ∃ w, ch :: r0 = w ++ u.chars ∧ NoBreak w := by
  have key : ∀ m, SNsPlainOneLine .blockKey ⟨ch :: r0, col⟩ m → GOpt SSeparateInLine m u →
      ∃ w, ch :: r0 = w ++ u.chars ∧ NoBreak w := fun m h hs => by
    obtain ⟨x, m', h1, h2⟩ := oneLine_mid h
    obtain ⟨m'', h3, h4⟩ : ∃ m'', m.chars = m'' ++ u.chars ∧ NoBreak m'' := by
      cases hs with
      | none => exact ⟨[], rfl, fun _ hx => by cases hx⟩
      | some _ hs' =>
        cases hs' with
        | whites _ _ hp => exact whites_mid (gplus_star hp)
        | startOfLine => exact ⟨[], rfl, fun _ hx => by cases hx⟩
    exact ⟨x :: m' ++ m'', by rw [show ch :: r0 = _ from h1, h3]; simp, fun y hy =>
      (List.mem_append.1 hy).elim (h2 y) (h4 y)⟩
  cases hk with
  | jsonKey _ _ _ _ hn hs => exact key _ (node_plain hn hst h7) hs
  | yamlKey _ _ _ hn hs => exact key _ hn hs

/-! ## The step -/

/-- no separation starts at a character a plain may start at (`PlainKeyShared.plain_sepStop`, without the
library's `native_decide`) -/
lemma start_sepStop {c : Char} {nx : Option Char} {fl : Bool} (h : canStartPlainScalarBool c nx fl = true)
    (r : List Char) (col : Nat) : SepStop ⟨c :: r, col⟩ := by
  have hwb : isWhiteSpaceBool c = false ∧ isLineBreakBool c = false := by
    have h' := h
    unfold canStartPlainScalarBool at h'
    split at h'
    · rename_i hc; rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h'; exact ⟨h'.1.1.1.2, h'.1.1.2⟩
  refine ⟨by simpa [isWhiteSpaceBool, isSpaceBool, isTabBool] using hwb.1,
    by rintro (rfl | rfl) <;> exact absurd hwb.2 (by decide), ?_⟩
  rintro rfl
  unfold canStartPlainScalarBool at h
  rw [ite_eq_right (by decide)] at h
  revert h; decide

/-- a `plain` step outside flow is the plain scan at the content character, which the surface reads there -/
lemma plain_at {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hat : Arm.plain.At p c s') :
    ∃ r0, skipSep (surf i s) = ⟨c :: r0, p.col⟩ ∧ ScannerSurfCorr (adOf p) ⟨c :: r0, p.col⟩ ∧
      (adOf p).peek? = some c ∧ (adOf p).inFlow = false ∧
      canStartPlainScalarBool c ((adOf p).peekAt? 1) false = true ∧ scanPlainScalar (adOf p) = .ok s' := by
  obtain ⟨-, hc7, hc⟩ := hat
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨q, hq, hsk⟩ := land_skip hcorr hpre
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p _ hpre
  obtain ⟨r, rfl⟩ := L4YAML.Proofs.ScalarProduction.peek_some_sp hq hpk
  have hfl : (adOf p).inFlow = false := by
    rw [adOf_inFlow]
    simp [ScannerState.inFlow, L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p _ hpre, hf]
  have hst := plain_start hc7 hc
  rw [hfl] at hst
  refine ⟨r, ?_, L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hq, by rw [adOf_peek, hpk], hfl, hst, ?_⟩
  · rw [surf_of_corr (input_of_prefix path) hcorr, hsk, skipSep_stop (start_sepStop hst _ _)]
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc7
    unfold scanNextToken_dispatchContent at hc
    simp only [beq_iff_eq, Bool.or_eq_true, h1, h2, h3, h4, h5, h6, h7, or_self, ↓reduceIte] at hc
    split at hc
    · exact hc
    · simp at hc

/-- **FIRST FACT, proved**: `StaysOnLine` at every `plain` step outside flow from a scan prefix. -/
lemma stays_on_line {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hat : Arm.plain.At p c s') : StaysOnLine i s s' := by
  intro p' c' u e r col hpre' hk hu hr
  rw [hpre] at hpre'; cases hpre'
  obtain ⟨r0, hsk, hca, -, hfl, hst, hscan⟩ := plain_at path hf hpre hat
  rw [hsk] at hk
  obtain ⟨w, hw, hn⟩ := key_mid hk hst ⟨hat.2.1.1, hat.2.1.2.1, hat.2.1.2.2.1, hat.2.1.2.2.2.2.2.1, hat.2.1.2.2.2.2.2.2⟩
  subst hu
  unfold scanPlainScalar at hscan
  simp only [hfl, bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at hscan
  split at hscan
  · cases hscan
  · rename_i res hloop
    obtain rfl := Except.ok.inj hscan
    have hl := loop_line _ _ _ w r _ _ _ _ _ hca hw hn hr hloop
    rw [adOf_line] at hl
    exact hl

/-! ## The second fact -/

/-- at a `:` the stop has no plain-safe character behind it -/
def ColonStop (st : ScannerState) : Prop :=
  st.peek? = some ':' → ∀ n, st.peekAt? 1 = some n → isBlankBool n = true ∨ isPrintableBool n = false ∨ n = '\uFEFF'

/-- **The loop's stop at a `:`** has a blank, a break, the end or an unprintable character behind it. -/
lemma loop_colon (fuel : Nat) : ∀ (s : ScannerState) (content spaces : String) (ci ie : Nat) (r : PlainScalarResult),
    collectPlainScalarLoop s content spaces fuel false ci ie = .ok r → r.terminated = true → ColonStop r.state := by
  induction fuel with
  | zero => intro s content spaces ci ie r hok hterm; unfold collectPlainScalarLoop at hok; cases hok; simp at hterm
  | succ fuel' ih =>
    intro s content spaces ci ie r hok hterm
    unfold collectPlainScalarLoop at hok
    split at hok
    · rename_i hpk; cases hok; intro hp; rw [hpk] at hp; cases hp
    · rename_i c hpk
      have hno : c ≠ ':' → ColonStop s := fun hc hp => by rw [hpk] at hp; exact (hc (Option.some.inj hp)).elim
      split at hok
      · rename_i x hx; cases hok
        rw [L4YAML.Proofs.ScalarWalkColFloor.terminates?_state hx]
        intro hp n hn
        rw [hpk] at hp; obtain rfl := Option.some.inj hp
        unfold collectPlainScalar_terminates? at hx
        simp [hn] at hx
        exact or_assoc.1 hx.1
      · split at hok
        · rename_i hbr
          have hbrk : ColonStop s := hno (by rintro rfl; revert hbr; decide)
          split at hok
          · rename_i hflow; simp at hflow
          · split at hok
            · cases hok; exact hbrk
            · rename_i content' s2 hblk
              split at hok
              · cases hok; exact hbrk
              · dsimp only [] at hok
                generalize h_loop : collectPlainScalarLoop s2 content' "" fuel' false ci ie = cont at hok
                cases cont with
                | ok inner =>
                  dsimp only [] at hok
                  split at hok
                  · cases hok; exact hbrk
                  · obtain rfl := Except.ok.inj hok; exact ih s2 content' "" ci ie _ h_loop hterm
                | error e => simp at hok
        · split at hok
          · exact ih s.advance content _ ci ie r hok hterm
          · split at hok
            · rename_i hsafe; cases hok
              exact hno (by rintro rfl; revert hsafe; decide)
            · exact ih s.advance _ "" ci ie r hok hterm

lemma char_not_white {x y z : SurfPos} (hc : SNsPlainChar .blockKey x z) (hy : SSWhite x y) : False := by
  cases hy <;> cases hc <;> exact absurd (isNsPlainSafe_not_white ‹_›) (by decide)

/-- neither a blank nor a character of a plain leaves the scan's stop -/
lemma stop_head {st : ScannerState} {sp : SurfPos} (hc : ScannerSurfCorr st sp)
    (hF : L4YAML.Proofs.ScalarWalkColFloor.PlainFollower st) (hcp : 0 < st.col) (hC : ColonStop st) :
    (∀ z, ¬ SSWhite sp z) ∧ ∀ z, ¬ SNsPlainChar .blockKey sp z := by
  have hpk := peek_eq_head_of_corr hc
  have hp1 := peekAt_of_corr hc 1
  obtain ⟨cs, col⟩ := sp
  have bad : ∀ ch, cs.head? = some ch →
      ch = ':' ∨ ch = '#' ∨ isLineBreakBool ch = true ∨ isPrintableBool ch = false ∨ ch = '\uFEFF' := by
    intro ch hch
    rcases hF with h | ⟨c, h, hx⟩ | ⟨h, -⟩
    · rw [hpk] at h; simp only at h; rw [hch] at h; cases h
    · rw [hpk] at h; simp only at h; rw [hch] at h; cases h; exact hx
    · omega
  constructor
  · intro z hz
    cases hz <;> (rcases bad _ rfl with h | h | h | h | h <;> revert h <;> decide)
  · intro z hz
    cases hz with
    | safe ch _ _ hs h1 h2 =>
      obtain ⟨a, b, c, d⟩ := hs
      rcases bad ch rfl with h | h | h | h | h
      · exact h1 h
      · exact h2 h
      · exact a ((isLineBreak_iff _).1 h)
      · exact absurd ((isPrintable_iff _).2 c) (by simp [h])
      · exact d h
    | colonSafe _ next _ _ hs =>
      obtain ⟨a, b, c, d⟩ := hs
      rcases hC (by rw [hpk]; rfl) next (by rw [hp1]; rfl) with h | h | h
      · rcases (isBlank_iff _).1 h with h | h
        · exact b h
        · exact a h
      · exact absurd ((isPrintable_iff _).2 c) (by simp [h])
      · exact d h

/-- **SECOND FACT, where it holds**: `EndNoEntry` at a `plain` step outside flow from a scan prefix whose
structural dispatcher took no step and whose scalar stops on the preprocessed state's line.  Without the line it is
false (`a⏎a`: `Tests/AdversarialInstantiation/LoopFactTie.lean`, `not_endNoEntry_of_row`). -/
lemma end_no_entry {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hstr : scanNextToken_dispatchStructural p c = .ok none)
    (hat : Arm.plain.At p c s') (hline : s'.line = p.line) : EndNoEntry i s s' := by
  obtain ⟨r0, hsk, hca, hpk, hfl, hst, hscan⟩ := plain_at path hf hpre hat
  have had : (adOf p).col = p.col ∧ atDocumentBoundary (adOf p) = atDocumentBoundary p ∧ (adOf p).input = p.input := by
    unfold adOf; split <;> exact ⟨rfl, rfl, rfl⟩
  have hnd : (adOf p).col = 0 → atDocumentBoundary (adOf p) = false := fun h => by
    rw [had.2.1]; exact L4YAML.Proofs.Serialization.TraceOf.StreamBridge.structural_none_boundary hstr (had.1 ▸ h)
  obtain ⟨g, sp', h1, h2, h3, hc'⟩ := L4YAML.Proofs.ScalarProduction.scanPlainScalar_to_blockKey_oneLine (adOf p) _
    hca hpk (by rw [hfl]; exact hst) hnd hfl (by rw [hline, adOf_line]) hscan
  have hi : s'.input = i := by
    rw [L4YAML.Proofs.StreamAccum.dispatchContent_input hca hat.2.2, had.2.2,
      L4YAML.Proofs.TabIndentBridge.preprocess_input hpre, input_of_prefix path]
  obtain ⟨hnw, hnc⟩ := stop_head hc' (L4YAML.Proofs.ScalarWalkColFloor.scanPlainScalar_follower hscan hfl)
    (L4YAML.Proofs.LineOpenGuard.scanPlainScalar_col_pos hfl hpk hst hnd hscan) (by
      unfold scanPlainScalar at hscan
      simp only [hfl, bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at hscan
      split at hscan
      · cases hscan
      · rename_i res hloop
        obtain rfl := Except.ok.inj hscan
        cases ht : res.terminated with
        | true => exact loop_colon _ _ _ _ _ _ _ hloop ht
        | false =>
          have := L4YAML.Proofs.ScalarWalkColFloor.collectPlainScalarLoop_fuel_le_of_not_terminated _ _ _ _ _ _ _
            hloop ht
          omega)
  refine ⟨g, hsk ▸ h1, surf_of_corr hi hc' ▸ h2, fun z hz => ?_⟩
  cases hz with
  | mk _ _ hw hc =>
    obtain rfl := star_det (fun _ _ _ a b => by cases a <;> cases b <;> rfl) hw (fun y hy => char_not_white hc hy)
      h2 hnw
    exact hnc _ hc
  | hash _ hl =>
    cases h2 with
    | nil => cases hl; exact h3 rfl (by rw [peek_eq_head_of_corr hc']; rfl)
    | cons _ _ _ hw _ => cases hl; cases hw

/-- **The second fact, repaired**: `EndNoEntry` where the structural dispatcher takes no step at the preprocessed
state and the scalar stops on its line.  `EndNoEntry` itself is false at `a⏎a`. -/
def EndNoEntryR (i : String) (s s' : ScannerState) : Prop :=
  ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) → scanNextToken_dispatchStructural p c = .ok none →
    s'.line = p.line → EndNoEntry i s s'

/-- `end_no_entry` is `EndNoEntryR` at a `plain` step outside flow from a scan prefix -/
lemma end_no_entry_r {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hat : Arm.plain.At p c s') : EndNoEntryR i s s' :=
  fun p' c' hpre' hstr hline => by
    rw [hpre] at hpre'; cases hpre'; exact end_no_entry path hf hpre hstr hat hline

/-- **Where `KeyStop` speaks, the line is supplied**: under `KeyStop`'s own hypotheses on the grammar's key,
`StaysOnLine` gives the line `EndNoEntryR` asks; the structural hypothesis stays the caller's. -/
lemma key_end {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hstr : scanNextToken_dispatchStructural p c = .ok none)
    (hat : Arm.plain.At p c s') {u : SurfPos} {e : List Event} {r : List Char} {col : Nat}
    (hk : TImplicitKey (skipSep (surf i s)) u e) (hu : u = ⟨':' :: r, col⟩) (hr : colonEnd r = true) :
    EndNoEntry i s s' :=
  end_no_entry_r path hf hpre hat p c hpre hstr (stays_on_line path hf hpre hat p c u e r col hpre hk hu hr)

/-- where the line moved (`a⏎a`), no implicit key ends at a `:` with a blank, a break or the end behind it:
`KeyStop` asks nothing there -/
lemma no_key_of_line {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hat : Arm.plain.At p c s') (hne : s'.line ≠ p.line)
    {u : SurfPos} {e : List Event} {r : List Char} {col : Nat} (hk : TImplicitKey (skipSep (surf i s)) u e)
    (hu : u = ⟨':' :: r, col⟩) : colonEnd r = false := by
  cases h : colonEnd r with
  | false => rfl
  | true => exact (hne (stays_on_line path hf hpre hat p c u e r col hpre hk hu h)).elim

end L4YAML.Tests.Guards.PlainLoopFacts
