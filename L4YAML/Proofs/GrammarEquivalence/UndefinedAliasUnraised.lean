module
import all L4YAML.Proofs.Serialization.TokenEvents
public import L4YAML.Proofs.GrammarEquivalence.UndeclaredTagHandleRefused
public import L4YAML.Proofs.GrammarEquivalence.UndefinedAliasUnraisedNode

@[expose] public section

/-!
# `parseStream` raises no `undefinedAlias` on a marked array of the scanner's two shapes (item 1046)

`Marked ts`: each alias stands behind an anchor of its name with no document marker between them.  An array
whose trace passes the state check is marked (`marked_of_check`).  `Start ts p`: each alias at or behind `p`
stands behind an anchor of its name that is at or behind `p`; it is `Tab` at a state with any table, and it
holds directly behind a document marker and behind `streamStart` (`start_behind`).  The stream loop carries
"`afterDocument`, or `Start` at the position": behind a document with no `...` the loop admits `---`, a
directive (then `prepareDocumentState` ends behind `---`, directives being closed) or a token that starts no
node, at which `parseNode` raises nothing.  The node is item 1039's `node_unraised`.

Capstone: `parse_iff_grammar`, leaf `shape.41` of `IffGapCensus`.  Rows:
`Tests/AdversarialInstantiation/AliasRows.lean` (`P1046 J` to `O`).
-/

namespace L4YAML.Tests.Guards.UndefinedAliasUnraised
open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.StreamShape (PropsShaped scanFiltered_PropsShaped)
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents (tokenEvents)
open L4YAML.Tests.Guards.UndeclaredTagHandleRefusedNode (isDoc)
open L4YAML.Tests.Guards.UndeclaredTagHandleRefused (inert opens valid_afterDocument parseDirectives_stay prepare_ok)
open L4YAML.Tests.Guards.UndefinedAliasUnraisedNode (Tab node_unraised node_ok)

/-- Each alias stands behind an anchor of its name, no document marker between them. -/
def Marked (ts : Toks) : Prop :=
  ∀ i n, tok ts i = some (.alias n) →
    ∃ j, j < i ∧ tok ts j = some (.anchor n) ∧ ∀ k, j < k → k < i → isDoc (tok ts k) = false

/-- Each alias at or behind `p` stands behind an anchor of its name that is at or behind `p`. -/
def Start (ts : Toks) (p : Nat) : Prop :=
  ∀ i n, p ≤ i → tok ts i = some (.alias n) → ∃ j, p ≤ j ∧ j < i ∧ tok ts j = some (.anchor n)

variable {ts : Toks}

lemma Start.tab {ps : ParseState} (ht : ps.tokens = ts) (h : Start ts ps.pos) : Tab ts ps :=
  ⟨ht, fun i n hi ha => Or.inr (h i n hi ha)⟩

/-- Directly behind a document marker, or behind `streamStart`. -/
lemma start_behind (hG : Marked ts) {p : Nat} (hp : 0 < p)
    (hm : isDoc (tok ts (p - 1)) = true ∨ (p = 1 ∧ tok ts 0 = some .streamStart)) : Start ts p := by
  intro i n hi ha
  obtain ⟨j, h1, h2, h3⟩ := hG i n ha
  refine ⟨j, Nat.le_of_not_lt fun hlt => ?_, h1, h2⟩
  rcases Nat.eq_or_lt_of_le (show j ≤ p - 1 by omega) with rfl | hj
  · rcases hm with hm | ⟨rfl, hm⟩
    · rw [h2] at hm; cases hm
    · rw [hm] at h2; cases h2
  · rcases hm with hm | ⟨rfl, -⟩
    · rw [h3 (p - 1) hj (by omega)] at hm; cases hm
    · omega

/-- `prepareDocumentState` is not refused with 41. -/
lemma prepare_not41 {ps : ParseState} {e : ScanError} (h : prepareDocumentState ps = .error e) :
    e.ctorIdx ≠ 41 := by
  by_cases hu : TagDirectivesUnique (parseDirectives ps).1
  · unfold prepareDocumentState at h
    simp only [hu, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    split at h
    all_goals (first | contradiction | (split at h <;> first | contradiction | skip) | skip)
    all_goals (first | contradiction | (split at h <;> first | contradiction | skip) | skip)
    all_goals (first | contradiction | (split at h <;> first | contradiction | skip) | skip)
    all_goals first
      | contradiction
      | (cases h; exact Nat.ne_of_beq_eq_false rfl)
      | (cases h; rename_i hq; cases hq; exact Nat.ne_of_beq_eq_false rfl)
  · have he : prepareDocumentState ps = .error .duplicateTagDirective := by
      simp [prepareDocumentState, hu, bind, Except.bind]
      rfl
    rw [he] at h
    injection h with h
    subst h
    exact Nat.ne_of_beq_eq_false rfl

/-- `parseNode` at an inert token is not refused with 41. -/
lemma node_inert {ps : ParseState} {fuel : Nat} {e : ScanError} (hi : inert ps.peek? = true)
    (h : parseNode ps fuel = .error e) : e.ctorIdx ≠ 41 := by
  cases fuel with
  | zero =>
    unfold parseNode at h
    injection h with h
    subst h
    exact Nat.ne_of_beq_eq_false rfl
  | succ fuel =>
    exfalso
    unfold parseNode at h
    cases hp : ps.peek? with
    | none => rw [hp] at hi; cases hi
    | some t =>
      rw [hp] at hi
      cases t <;> first
        | exact Bool.noConfusion hi
        | (simp [parseNodeProperties, validateNodeProps, parseNodeContent, hp, bind, Except.bind, pure,
            Except.pure, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
            show List.range' 0 2 1 = [0, 1] from by decide] at h)

/-- At a token that opens a document, directives closed, an accepted prefix ends directly behind `---`. -/
lemma prepare_behind (ps : ParseState) (dirs : Array Directive) (ps' : ParseState)
    (h : prepareDocumentState ps = .ok (dirs, ps')) (hsz : ps.pos ≤ ps.tokens.size)
    (hD : DirectivesClosed ps.tokens) (ho : opens (tok ps.tokens ps.pos) = true) :
    0 < ps'.pos ∧ tok ps.tokens (ps'.pos - 1) = some .documentStart := by
  have hu : TagDirectivesUnique (parseDirectives ps).1 := by
    by_cases hu : TagDirectivesUnique (parseDirectives ps).1
    · exact hu
    · have he : prepareDocumentState ps = .error .duplicateTagDirective := by
        simp [prepareDocumentState, hu, bind, Except.bind]
        rfl
      rw [he] at h
      cases h
  unfold prepareDocumentState at h
  simp only [hu, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind] at h
  generalize hpd : parseDirectives ps = pr at h
  obtain ⟨dirs₀, ps_d⟩ := pr
  obtain ⟨t_d, p1, p2, d_d, nd, lst, r⟩ := parseDirectives_cf ps dirs₀ ps_d hpd hsz
  try dsimp only at h
  generalize htc : ParseState.tryConsume _ YamlToken.documentStart = tc at h
  obtain ⟨b, ps_t⟩ := tc
  try dsimp only at h
  rcases tryConsume_eq _ _ _ _ htc with ⟨rfl, rfl, hne⟩ | ⟨rfl, hpkT, rfl⟩
  · exfalso
    have hpos : ps_d.pos = ps.pos := by
      rcases lst with ⟨hp, -, -⟩ | ⟨hlt, hdir⟩
      · exact hp
      · exfalso
        rcases hD (ps_d.pos - 1) hdir with h1 | h1
        · rw [show ps_d.pos - 1 + 1 = ps_d.pos by omega, ← t_d] at h1
          rw [h1] at nd; exact Bool.noConfusion nd
        · apply hne
          rw [peek_eq_tok]
          show tok ps_d.tokens ps_d.pos = some .documentStart
          rw [t_d, ← h1, show ps_d.pos - 1 + 1 = ps_d.pos by omega]
    have hnds : tok ps.tokens ps.pos ≠ some .documentStart := by
      intro hds; apply hne
      rw [peek_eq_tok]
      show tok ps_d.tokens ps_d.pos = some .documentStart
      rw [t_d, hpos]; exact hds
    have hndir : isDirectiveTok (tok ps.tokens ps.pos) = false := by rw [← hpos, ← t_d]; exact nd
    cases ht : tok ps.tokens ps.pos with
    | none => rw [ht] at ho; cases ho
    | some t =>
      rw [ht] at ho hndir
      cases t <;> first | exact Bool.noConfusion ho | exact Bool.noConfusion hndir | exact hnds ht
  · have hlt := pos_lt_of_peek hpkT
    have hq : tok ps.tokens ps_d.pos = some .documentStart := by
      rw [peek_eq_tok] at hpkT
      rw [← t_d]; exact hpkT
    have hclose : ∀ dirs' ps'', (dirs', ps'') = (dirs, ps') →
        ps'' = ParseState.advance { ps_d with tagHandles := dirs₀.filterMap (fun d : Directive => match d with
          | .tag handle tagPrefix => some (handle, tagPrefix) | _ => none) } →
        0 < ps'.pos ∧ tok ps.tokens (ps'.pos - 1) = some .documentStart := by
      intro dirs' ps'' heq h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      subst h2
      simp only [ParseState.advance]
      exact ⟨Nat.succ_pos _, by simpa using hq⟩
    split at h
    all_goals (first | contradiction | (split at h <;> first | contradiction | skip) | skip)
    all_goals (first | contradiction | (split at h <;> first | contradiction | skip) | skip)
    all_goals (first | contradiction | (split at h <;> first | contradiction | skip) | skip)
    all_goals (simp only [Except.ok.injEq] at h; exact hclose _ _ h rfl)

/-- The state a document's node is read from: `Tab`, or at an inert token. -/
lemma prepared (hD : DirectivesClosed ts) (hG : Marked ts) {ps : ParseState} (ht : ps.tokens = ts)
    (hsz : ps.pos ≤ ps.tokens.size)
    (hr : Start ts ps.pos ∨ opens (tok ts ps.pos) = true ∨ inert (tok ts ps.pos) = true)
    {dirs : Array Directive} {ps_p : ParseState} (h : prepareDocumentState ps = .ok (dirs, ps_p)) :
    ps_p.tokens = ts ∧ (Tab ts ps_p ∨ inert ps_p.peek? = true) := by
  subst ht
  obtain ⟨t_p, -, -, stay, -⟩ := prepare_ok ps dirs ps_p h hsz hD
  refine ⟨t_p, ?_⟩
  cases ho : opens (tok ps.tokens ps.pos) with
  | true =>
    obtain ⟨h1, h2⟩ := prepare_behind ps dirs ps_p h hsz hD ho
    exact Or.inl (Start.tab t_p (start_behind hG h1 (Or.inl (by rw [h2]; rfl))))
  | false =>
    have hpos := stay ho
    rcases hr with h0 | h0 | h0
    · exact Or.inl (Start.tab t_p (hpos ▸ h0))
    · rw [ho] at h0; cases h0
    · exact Or.inr (by rw [peek_eq_tok, t_p, hpos]; exact h0)

/-- The document: no 41, and the array is kept. -/
lemma document_ok (hP : PropsShaped ts) (hD : DirectivesClosed ts) (hG : Marked ts) {ps : ParseState}
    (ht : ps.tokens = ts) (hsz : ps.pos ≤ ps.tokens.size)
    (hr : Start ts ps.pos ∨ opens (tok ts ps.pos) = true ∨ inert (tok ts ps.pos) = true) :
    (∀ e, parseDocument ps = .error e → e.ctorIdx ≠ 41) ∧
    ∀ d ps', parseDocument ps = .ok (d, ps') → ps'.tokens = ts := by
  refine ⟨fun e h => ?_, fun d ps' h => ?_⟩
  · unfold parseDocument at h
    simp only [bind, Except.bind] at h
    split at h
    · rename_i e' hpre
      injection h with h
      subst h
      exact prepare_not41 hpre
    · rename_i pr hpre
      obtain ⟨dirs, ps_p⟩ := pr
      dsimp only at h
      split at h
      · cases h
      · cases h
      · cases h
      · split at h
        · rename_i e' hpn
          injection h with h
          subst h
          rcases (prepared hD hG ht hsz hr hpre).2 with hk | hi
          · exact node_unraised hP hk hpn
          · exact node_inert hi hpn
        · cases h
  · unfold parseDocument at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i pr hpre
      obtain ⟨dirs, ps_p⟩ := pr
      dsimp only at h
      have t_p := (prepared hD hG ht hsz hr hpre).1
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact t_p
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact t_p
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact t_p
      · split at h
        · cases h
        · rename_i a hpn
          obtain ⟨v, ps_n⟩ := a
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact (parseNode_cf _ _ _ _ hpn).1.trans t_p

/-- The stream loop: behind a document with no `...`, or where `Start` holds. -/
lemma loop_unraised (hP : PropsShaped ts) (hD : DirectivesClosed ts) (hG : Marked ts) (fuel : Nat) :
    ∀ (ps : ParseState) (docs : Array YamlDocument) (st : StreamState) (e : ScanError),
      parseStreamLoop ps docs st fuel = .error e → ps.tokens = ts →
      (st = .afterDocument ∨ Start ts ps.pos) → e.ctorIdx ≠ 41 := by
  induction fuel with
  | zero => intro ps docs st e h; unfold parseStreamLoop at h; cases h
  | succ fuel ih =>
    intro ps docs st e h ht hinv
    unfold parseStreamLoop at h
    split at h
    · cases h
    · cases h
    · rename_i hpk
      split at h
      rename_i b ps_t htc
      rw [tryConsume_of_peek _ _ hpk] at htc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj htc
      refine ih ps.advance docs .afterDocumentEnd e h ht (Or.inr (start_behind hG (Nat.succ_pos _) (Or.inl ?_)))
      show isDoc (tok ts (ps.pos + 1 - 1)) = true
      rw [Nat.add_sub_cancel, ← ht, ← peek_eq_tok, hpk]; rfl
    · rename_i _ t hne1 hne2 hpk
      split at h
      · injection h with h; subst h; exact Nat.ne_of_beq_eq_false rfl
      · rename_i hvalid
        have hdoc := document_ok hP hD hG ht (Nat.le_of_lt (pos_lt_of_peek hpk)) (by
          rcases hinv with rfl | h0
          · right
            rw [← ht, ← peek_eq_tok, hpk]
            exact valid_afterDocument (by simpa using hvalid) hne1 hne2
          · exact Or.inl h0)
        generalize hpd : parseDocument ps = pr at h
        rcases pr with e' | ⟨doc, ps_d⟩
        · injection h with h
          subst h
          exact hdoc.1 _ hpd
        · try dsimp only at h
          have t_d := hdoc.2 _ _ hpd
          generalize htc : ParseState.tryConsume _ YamlToken.documentEnd = tc at h
          obtain ⟨b, ps_t⟩ := tc
          try dsimp only at h
          rcases tryConsume_eq _ _ _ _ htc with ⟨rfl, rfl, -⟩ | ⟨rfl, hpkR, rfl⟩
          · split at h
            · injection h with h; subst h; exact Nat.ne_of_beq_eq_false rfl
            · exact ih _ _ _ e h t_d (Or.inl (by simp))
          · split at h
            · injection h with h; subst h; exact Nat.ne_of_beq_eq_false rfl
            · refine ih _ _ _ e h t_d (Or.inr (start_behind hG (Nat.succ_pos _) (Or.inl ?_)))
              rw [peek_eq_tok] at hpkR
              simp only [ParseState.advance, Nat.add_sub_cancel]
              rw [← t_d]; rw [show tok ps_d.tokens ps_d.pos = some YamlToken.documentEnd from hpkR]; rfl

/-- **The parser half.**  A marked array of the scanner's two shapes is not refused with 41. -/
lemma unraised {e : ScanError} (hP : PropsShaped ts) (hD : DirectivesClosed ts) (hG : Marked ts)
    (h : parseStream ts = .error e) : e.ctorIdx ≠ 41 := by
  unfold parseStream at h
  simp only [bind, Except.bind] at h
  generalize hex : ParseState.expect _ YamlToken.streamStart "STREAM-START" = ex at h
  rcases ex with e1 | ps1
  · injection h with h
    subst h
    unfold ParseState.expect at hex
    repeat (split at hex)
    all_goals first
      | (injection hex with hex; subst hex; exact Nat.ne_of_beq_eq_false rfl)
      | cases hex
  · try dsimp only at h
    unfold ParseState.expect at hex
    split at hex
    · rename_i t hpk
      split at hex
      · rename_i hb
        have ht : t = .streamStart := eq_of_beq hb
        subst ht
        simp only [Except.ok.injEq] at hex
        subst hex
        rw [peek_eq_tok] at hpk
        exact loop_unraised hP hD hG ts.size _ #[] .initial e h rfl
          (Or.inr (start_behind hG (Nat.succ_pos _) (Or.inr ⟨rfl, hpk⟩)))
      · cases hex
    · cases hex

/-! ## The scanner half, under the trace -/

lemma declareAll_anchors (env : Env) (l : List String) : (declareAll env l).anchors = env.anchors := by
  induction l generalizing env with
  | nil => rfl
  | cons h hs ih => exact ih _

/-- Along a run of the checker from the empty state, each anchor it holds is behind, no marker since. -/
lemma run_anchors (ts : Toks) : ∀ i, i ≤ ts.size → ∀ s, runToks (seg ts 0 i) ({}, []) = some s →
    ∀ n ∈ s.1.anchors, ∃ j, j < i ∧ tok ts j = some (.anchor n) ∧
      ∀ k, j < k → k < i → isDoc (tok ts k) = false := by
  intro i
  induction i with
  | zero =>
    intro _ s hr n hn
    simp only [seg_self, runToks, Option.some.injEq] at hr
    subst hr
    cases hn
  | succ i ih =>
    intro hi s hr n hn
    obtain ⟨p, hp⟩ : ∃ p, ts[i]? = some p := ⟨ts[i], Array.getElem?_eq_getElem (by omega)⟩
    rw [seg_append ts (Nat.zero_le i) (Nat.le_succ i), runToks_append, seg_one ts hp] at hr
    cases h0 : runToks (seg ts 0 i) ({}, []) with
    | none => rw [h0] at hr; cases hr
    | some s₀ =>
      rw [h0] at hr
      simp only [Option.bind_some, runToks] at hr
      have htk : tok ts i = some p.val := by simp [tok, hp]
      have keep : s.1.anchors = s₀.1.anchors → isDoc (some p.val) = false →
          ∃ j, j < i + 1 ∧ tok ts j = some (.anchor n) ∧ ∀ k, j < k → k < i + 1 → isDoc (tok ts k) = false := by
        intro he hd
        obtain ⟨j, h1, h2, h3⟩ := ih (by omega) s₀ h0 n (he ▸ hn)
        refine ⟨j, by omega, h2, fun k hk1 hk2 => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk2) with rfl | hk
        · rw [htk]; exact hd
        · exact h3 k hk1 hk
      generalize p.val = v at hr htk keep
      cases v
      case anchor m =>
        simp only [stepTok, Option.bind_some, Option.some.injEq] at hr
        subst hr
        rcases List.mem_cons.mp hn with rfl | hn'
        · exact ⟨i, Nat.lt_succ_self _, htk, fun k h1 h2 => by omega⟩
        · obtain ⟨j, h1, h2, h3⟩ := ih (by omega) s₀ h0 n hn'
          refine ⟨j, by omega, h2, fun k hk1 hk2 => ?_⟩
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk2) with rfl | hk
          · rw [htk]; rfl
          · exact h3 k hk1 hk
      case documentStart =>
        simp only [stepTok] at hr
        split at hr
        · simp only [Option.bind_some, Option.some.injEq] at hr
          subst hr
          rw [declareAll_anchors] at hn
          cases hn
        · cases hr
      case documentEnd =>
        simp only [stepTok, Option.bind_some, Option.some.injEq] at hr
        subst hr
        cases hn
      all_goals
        simp only [stepTok] at hr
        first
          | (simp only [Option.bind_some, Option.some.injEq] at hr; subst hr; exact keep rfl rfl)
          | (split at hr
             · simp only [Option.bind_some, Option.some.injEq] at hr; subst hr; exact keep rfl rfl
             · first
               | cases hr
               | (split at hr
                  · simp only [Option.bind_some, Option.some.injEq] at hr; subst hr; exact keep rfl rfl
                  · cases hr))

/-- **The scanner half, under the trace.**  An array whose trace passes the state check is marked. -/
lemma marked_of_check (h : checkFrom {} (tokenEvents ts) = true) : Marked ts := by
  intro i n ha
  unfold tokenEvents at h
  obtain ⟨s', hr, -⟩ := (checkFrom_go_iff ts.toList {} []).1 h
  have hi : i < ts.size := by
    rcases Nat.lt_or_ge i ts.size with hc | hc
    · exact hc
    · simp [tok, Array.getElem?_eq_none hc] at ha
  obtain ⟨p, hp⟩ : ∃ p, ts[i]? = some p := ⟨ts[i], Array.getElem?_eq_getElem hi⟩
  have hv : p.val = .alias n := by simpa [tok, hp] using ha
  have h0 : ts.toList = seg ts 0 ts.size := by
    simp only [seg, List.drop_zero, Nat.sub_zero]
    exact (List.take_of_length_le (by simp)).symm
  rw [h0, seg_append ts (Nat.zero_le i) (Nat.le_of_lt hi), runToks_append] at hr
  cases h1 : runToks (seg ts 0 i) ({}, []) with
  | none => rw [h1] at hr; cases hr
  | some s₀ =>
    rw [h1, Option.bind_some, seg_append ts (Nat.le_succ i) (show i + 1 ≤ ts.size from hi), runToks_append,
      seg_one ts hp] at hr
    simp only [runToks, hv, stepTok] at hr
    split at hr
    · rename_i hal
      exact run_anchors ts i (Nat.le_of_lt hi) s₀ h1 n hal
    · cases hr

/-- A scan whose trace passes the state check is not refused with 41. -/
lemma scan_unraised {input : String} {e : ScanError} (hs : L4YAML.Scanner.scanFiltered input = .ok ts)
    (hc : checkFrom {} (tokenEvents ts) = true) (h : parseStream ts = .error e) : e.ctorIdx ≠ 41 :=
  unraised (scanFiltered_PropsShaped input ts hs)
    (L4YAML.Proofs.Serialization.ScannerShape.scanFiltered_DirectivesClosed input ts hs) (marked_of_check hc) h

end L4YAML.Tests.Guards.UndefinedAliasUnraised
