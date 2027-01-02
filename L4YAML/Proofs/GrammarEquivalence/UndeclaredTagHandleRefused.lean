module
import all L4YAML.Proofs.Serialization.TokenEvents
public import L4YAML.Proofs.GrammarEquivalence.UndeclaredTagHandleRefusedNode

@[expose] public section

/-!
# A stream refused with `undeclaredTagHandle` fails the state check (item 844)

`refused`: a token array of the scanner's two shapes (`TagUsesShaped`, `DirectivesClosed`) that
`parseStream` refuses with constructor 39 has `checkFrom {} (tokenEvents ts) = false`.  The walk is
`DuplicateTagDirectiveRefused.loop_fails` continued into the refused document, where item 843's
`node_refused_check` fails the checker.  What the loop carries beside it: the checker has no handle, or
the stream state is `afterDocument`.  In that state `StreamState.validNextToken` admits `---`, a
directive, or a token that starts no node (`inert`); behind `---` the checker's handles are the
directive run's, each in the parser's table (`prepare_ok`); at an inert token `parseNode` is not refused
with 39 (`node_inert`).
-/

namespace L4YAML.Tests.Guards.UndeclaredTagHandleRefused
open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents (tokenEvents)
open L4YAML.Tests.Guards.UndeclaredTagHandleRefusedNode (isDoc C Stop KS node_refused_check)

/-- The tokens the stream loop admits behind a document with no `...` that start no node. -/
def inert : Option YamlToken → Bool
  | some .key | some .value | some .blockEnd | some .flowEntry | some .flowMappingEnd
  | some .flowSequenceEnd | some (.comment _) | some .placeholder => true
  | _ => false

/-- A token that opens an explicit document: `---` or a directive. -/
def opens : Option YamlToken → Bool
  | some .documentStart | some (.tagDirective ..) | some (.versionDirective ..) => true
  | _ => false

/-- Behind a document with no `...`, a token the loop admits and hands to `parseDocument` opens an
explicit document or is inert. -/
lemma valid_afterDocument {t : YamlToken} (h : StreamState.afterDocument.validNextToken t = true)
    (h1 : t ≠ .streamEnd) (h2 : t ≠ .documentEnd) : opens (some t) = true ∨ inert (some t) = true := by
  cases t <;> simp_all [StreamState.validNextToken, opens, inert]

/-- `parseNode` at an inert token is not refused with 39. -/
lemma node_inert {ps : ParseState} {fuel : Nat} {e : ScanError} (hi : inert ps.peek? = true)
    (h : parseNode ps fuel = .error e) : e.ctorIdx ≠ 39 := by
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

/-- `prepareDocumentState` is not refused with 39. -/
lemma prepare_not39 {ps : ParseState} {e : ScanError} (h : prepareDocumentState ps = .error e) :
    e.ctorIdx ≠ 39 := by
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

/-- At a token that is no directive, `parseDirectives` reads nothing. -/
lemma parseDirectives_stay (ps : ParseState) (hn : isDirectiveTok (tok ps.tokens ps.pos) = false) :
    parseDirectives ps = (#[], ps) := by
  rw [← peek_eq_tok] at hn
  unfold parseDirectives
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  cases hl : List.range' 0 (ps.tokens.size - ps.pos) with
  | nil => rfl
  | cons a l =>
    rw [List.forIn_cons]
    cases hp : ps.peek? with
    | none => simp; rfl
    | some t =>
      rw [hp] at hn
      cases t <;> first | exact Bool.noConfusion hn | (simp; rfl)

lemma mem_of_declareAll (env : Env) (l : List String) (x : String)
    (hx : x ∈ (declareAll env l).tagHandles) : x ∈ env.tagHandles ∨ x ∈ l := by
  induction l generalizing env with
  | nil => exact Or.inl hx
  | cons h hs ih =>
    rcases ih _ hx with h1 | h1
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact Or.inr List.mem_cons_self
      · exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h1)

/-- The prefix of a document, accepted: where the checker has no handle or the document is explicit,
the checker fails on the prefix or ends it with no handle the parser's table lacks.  A prefix that is not
explicit consumes nothing. -/
lemma prepare_ok (ps : ParseState) (dirs : Array Directive) (ps' : ParseState)
    (h : prepareDocumentState ps = .ok (dirs, ps'))
    (hsz : ps.pos ≤ ps.tokens.size) (hD : DirectivesClosed ps.tokens) :
    ps'.tokens = ps.tokens ∧ ps.pos ≤ ps'.pos ∧ ps'.pos ≤ ps.tokens.size ∧
    (opens (tok ps.tokens ps.pos) = false → ps'.pos = ps.pos) ∧
    ∀ s : CS, s.2 = [] → (s.1.tagHandles = [] ∨ opens (tok ps.tokens ps.pos) = true) →
      runToks (seg ps.tokens ps.pos ps'.pos) s = none ∨
      ∃ s', runToks (seg ps.tokens ps.pos ps'.pos) s = some s' ∧
        ∀ x ∈ s'.1.tagHandles, ∃ p ∈ ps'.tagHandles, p.1 = x := by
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
  have hstay := parseDirectives_stay ps
  generalize hpd : parseDirectives ps = pr at h hstay
  obtain ⟨dirs₀, ps_d⟩ := pr
  obtain ⟨t_d, p1, p2, d_d, nd, lst, r⟩ := parseDirectives_cf ps dirs₀ ps_d hpd hsz
  have hopen : opens (tok ps.tokens ps.pos) = false →
      isDirectiveTok (tok ps.tokens ps.pos) = false ∧ tok ps.tokens ps.pos ≠ some .documentStart := by
    intro ho
    cases ht : tok ps.tokens ps.pos with
    | none => exact ⟨rfl, by simp⟩
    | some t => rw [ht] at ho; cases t <;> first | exact Bool.noConfusion ho | exact ⟨rfl, by simp⟩
  try dsimp only at h
  generalize htc : ParseState.tryConsume _ YamlToken.documentStart = tc at h
  obtain ⟨b, ps_t⟩ := tc
  try dsimp only at h
  rcases tryConsume_eq _ _ _ _ htc with ⟨rfl, rfl, hne⟩ | ⟨rfl, hpkT, rfl⟩
  · -- `---` absent: the directive run is empty, nothing is consumed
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
    have hclose : ∀ dirs' ps'', (dirs', ps'') = (dirs, ps') → ps''.tokens = ps_d.tokens →
        ps''.pos = ps_d.pos →
        ps'.tokens = ps.tokens ∧ ps.pos ≤ ps'.pos ∧ ps'.pos ≤ ps.tokens.size ∧
        (opens (tok ps.tokens ps.pos) = false → ps'.pos = ps.pos) ∧
        ∀ s : CS, s.2 = [] → (s.1.tagHandles = [] ∨ opens (tok ps.tokens ps.pos) = true) →
          runToks (seg ps.tokens ps.pos ps'.pos) s = none ∨
          ∃ s', runToks (seg ps.tokens ps.pos ps'.pos) s = some s' ∧
            ∀ x ∈ s'.1.tagHandles, ∃ p ∈ ps'.tagHandles, p.1 = x := by
      intro dirs' ps'' heq h1 h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨h1.trans t_d, by omega, by omega, fun _ => h2.trans hpos, fun s hs0 hs => ?_⟩
      right
      rw [h2, hpos, seg_self]
      refine ⟨s, rfl, fun x hx => ?_⟩
      rcases hs with h0 | ho
      · rw [h0] at hx; cases hx
      · exfalso
        cases ht : tok ps.tokens ps.pos with
        | none => rw [ht] at ho; cases ho
        | some t =>
          rw [ht] at ho hndir
          cases t <;> first | exact Bool.noConfusion ho | exact Bool.noConfusion hndir | exact hnds ht
    split at h
    all_goals (first | contradiction | (split at h <;> first | contradiction | skip) | skip)
    all_goals (first | contradiction | (split at h <;> first | contradiction | skip) | skip)
    all_goals (first | contradiction | (split at h <;> first | contradiction | skip) | skip)
    all_goals (simp only [Except.ok.injEq] at h; exact hclose _ _ h rfl rfl)
  · -- `---` consumed: the checker's handles behind it are the directive run's
    have hlt := pos_lt_of_peek hpkT
    simp only [t_d] at hlt
    have hclose : ∀ dirs' ps'', (dirs', ps'') = (dirs, ps') →
        ps'' = ParseState.advance { ps_d with tagHandles := dirs₀.filterMap (fun d : Directive => match d with
          | .tag handle tagPrefix => some (handle, tagPrefix) | _ => none) } →
        ps'.tokens = ps.tokens ∧ ps.pos ≤ ps'.pos ∧ ps'.pos ≤ ps.tokens.size ∧
        (opens (tok ps.tokens ps.pos) = false → ps'.pos = ps.pos) ∧
        ∀ s : CS, s.2 = [] → (s.1.tagHandles = [] ∨ opens (tok ps.tokens ps.pos) = true) →
          runToks (seg ps.tokens ps.pos ps'.pos) s = none ∨
          ∃ s', runToks (seg ps.tokens ps.pos ps'.pos) s = some s' ∧
            ∀ x ∈ s'.1.tagHandles, ∃ p ∈ ps'.tagHandles, p.1 = x := by
      intro dirs' ps'' heq h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      subst h2
      simp only [ParseState.advance]
      refine ⟨t_d, by omega, by omega, fun ho => ?_, fun s hs0 _ => ?_⟩
      · exfalso
        obtain ⟨hnd, hnds⟩ := hopen ho
        obtain ⟨-, rfl⟩ := Prod.mk.inj (hstay hnd)
        apply hnds
        rw [← peek_eq_tok]
        exact hpkT
      · obtain ⟨pending', hr, -, hex⟩ := r s.1 s.2
        obtain ⟨q, hq, hv⟩ := peek_some hpkT
        simp only [t_d] at hq hv
        rw [seg_append _ p1 (Nat.le_succ _), runToks_append, hr, seg_one _ hq]
        simp only [runToks, hv, stepTok, Option.bind_some]
        split
        · right
          refine ⟨_, rfl, fun x hx => ?_⟩
          rcases mem_of_declareAll _ _ _ hx with h1 | h1
          · simp [Env.reset] at h1
          · rw [List.mem_reverse, ← hex hs0, List.mem_reverse] at h1
            obtain ⟨d, hd, hf⟩ := List.mem_filterMap.mp h1
            cases d
            case tag h' p' =>
              simp only [Option.some.injEq] at hf
              subst hf
              exact ⟨(h', p'), Array.mem_filterMap.mpr ⟨_, Array.mem_toList_iff.mp hd, rfl⟩, rfl⟩
            all_goals simp at hf
        · left; rfl
    split at h
    all_goals (first | contradiction | (split at h <;> first | contradiction | skip) | skip)
    all_goals (first | contradiction | (split at h <;> first | contradiction | skip) | skip)
    all_goals (first | contradiction | (split at h <;> first | contradiction | skip) | skip)
    all_goals (simp only [Except.ok.injEq] at h; exact hclose _ _ h rfl)

/-- The first document marker at or behind `i`, or the size. -/
lemma exists_stop (ts : Toks) : ∀ (d i : Nat), i + d = ts.size →
    ∃ B, i ≤ B ∧ B ≤ ts.size ∧ (isDoc (tok ts B) = true ∨ tok ts B = none) ∧
      ∀ k, i ≤ k → k < B → isDoc (tok ts k) = false := by
  intro d
  induction d with
  | zero =>
    intro i hi
    exact ⟨i, Nat.le_refl _, by omega, Or.inr (by simp [tok, Array.getElem?_eq_none (by omega : ts.size ≤ i)]),
      fun k h1 h2 => by omega⟩
  | succ d ih =>
    intro i hi
    cases hm : isDoc (tok ts i) with
    | true => exact ⟨i, Nat.le_refl _, by omega, Or.inl hm, fun k h1 h2 => by omega⟩
    | false =>
      obtain ⟨B, b1, b2, b3, b4⟩ := ih (i + 1) (by omega)
      refine ⟨B, by omega, b2, b3, fun k h1 h2 => ?_⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact hm
      · exact b4 k h1 h2

/-- The refused document: the checker fails before the end of the array. -/
lemma document_fails {ps : ParseState} {e : ScanError} (h : parseDocument ps = .error e)
    (he : e.ctorIdx = 39) (hsz : ps.pos ≤ ps.tokens.size) (hD : DirectivesClosed ps.tokens)
    (s : CS) (hs0 : s.2 = [])
    (hs : s.1.tagHandles = [] ∨ opens (tok ps.tokens ps.pos) = true ∨ inert (tok ps.tokens ps.pos) = true) :
    runToks (seg ps.tokens ps.pos ps.tokens.size) s = none := by
  unfold parseDocument at h
  simp only [bind, Except.bind] at h
  split at h
  · rename_i e' hpre
    injection h with h
    subst h
    exact absurd he (prepare_not39 hpre)
  · rename_i pr hpre
    obtain ⟨dirs, ps_p⟩ := pr
    dsimp only at h
    obtain ⟨t_p, p1, p2, stay, r_p⟩ := prepare_ok ps dirs ps_p hpre hsz hD
    split at h
    · cases h
    · cases h
    · cases h
    · split at h
      · rename_i e' hpn
        injection h with h
        subst h
        by_cases hin : inert (tok ps.tokens ps.pos) = true ∧ opens (tok ps.tokens ps.pos) = false
        · exfalso
          have hpos := stay hin.2
          exact node_inert (by rw [peek_eq_tok, t_p, hpos]; exact hin.1) hpn he
        · have hs' : s.1.tagHandles = [] ∨ opens (tok ps.tokens ps.pos) = true := by
            rcases hs with h1 | h1 | h1
            · exact Or.inl h1
            · exact Or.inr h1
            · right
              cases ho : opens (tok ps.tokens ps.pos) with
              | true => rfl
              | false => exact absurd ⟨h1, ho⟩ hin
          rw [seg_append _ p1 p2, runToks_append]
          rcases r_p s hs0 hs' with h0 | ⟨s₁, hr₁, hsub⟩
          · rw [h0]; rfl
          · rw [hr₁]
            obtain ⟨B, b1, b2, b3, b4⟩ := exists_stop ps.tokens (ps.tokens.size - ps_p.pos) ps_p.pos (by omega)
            exact node_refused_check (c := ⟨ps.tokens, ps_p.tagHandles, ps_p.pos, B⟩) b3 b4
              ⟨t_p, rfl, Nat.le_refl _, b1⟩ hpn he s₁ hsub b2
      · cases h

/-- The stream loop refused with 39: the documents in front were accepted, and the checker stands at
the refused one with no handle unless the loop is behind a document with no `...`. -/
lemma loop_fails (fuel : Nat) : ∀ (ps : ParseState) (docs : Array YamlDocument) (st : StreamState)
    (e : ScanError), parseStreamLoop ps docs st fuel = .error e → e.ctorIdx = 39 →
    ps.pos ≤ ps.tokens.size → ps.declaredAnchors = #[] → DirectivesClosed ps.tokens →
    TagUsesShaped ps.tokens → ∀ s : CS, s.2 = [] → (st = .afterDocument ∨ s.1.tagHandles = []) →
    runToks (seg ps.tokens ps.pos ps.tokens.size) s = none := by
  induction fuel with
  | zero => intro ps docs st e h; unfold parseStreamLoop at h; cases h
  | succ fuel ih =>
    intro ps docs st e h he hsz hdecl hD hT s hs0 hinv
    unfold parseStreamLoop at h
    split at h
    · cases h
    · cases h
    · rename_i hpk
      split at h
      rename_i b ps_t htc
      rw [tryConsume_of_peek _ _ hpk] at htc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj htc
      have hlt := pos_lt_of_peek hpk
      have key := ih ps.advance docs .afterDocumentEnd e h he
        (by simp only [ParseState.advance]; omega) hdecl hD hT (s.1.reset, s.2) hs0 (Or.inr rfl)
      simp only [ParseState.advance] at key
      obtain ⟨p, hp, hv⟩ := peek_some hpk
      rw [seg_append _ (Nat.le_succ _) (by omega : ps.pos + 1 ≤ ps.tokens.size), runToks_append,
        seg_one _ hp]
      simpa [runToks, hv, stepTok] using key
    · rename_i _ t hne1 hne2 hpk
      split at h
      · injection h with h; subst h; exact absurd he (Nat.ne_of_beq_eq_false rfl)
      · rename_i hvalid
        generalize hpd : parseDocument ps = pr at h
        rcases pr with e' | ⟨doc, ps_d⟩
        · injection h with h
          subst h
          refine document_fails hpd he hsz hD s hs0 ?_
          rcases hinv with rfl | h0
          · right
            rw [← peek_eq_tok, hpk]
            exact valid_afterDocument (by simpa using hvalid) hne1 hne2
          · exact Or.inl h0
        · try dsimp only at h
          obtain ⟨t_d, p1, p2, -, r_d⟩ := parseDocument_cf ps doc ps_d hpd hsz hD hT hdecl
          generalize htc : ParseState.tryConsume _ YamlToken.documentEnd = tc at h
          obtain ⟨b, ps_t⟩ := tc
          try dsimp only at h
          obtain ⟨s₁, hr₁, hs1⟩ := r_d s hs0
          rcases tryConsume_eq _ _ _ _ htc with ⟨rfl, rfl, -⟩ | ⟨rfl, hpkR, rfl⟩
          · split at h
            · injection h with h; subst h; exact absurd he (Nat.ne_of_beq_eq_false rfl)
            · have key := ih _ _ _ e h he (by simpa [t_d] using p2) rfl (by simpa [t_d] using hD)
                (by simpa [t_d] using hT) s₁ hs1 (Or.inl (by simp))
              simp only [t_d] at key
              rw [seg_append _ p1 p2, runToks_append, hr₁]
              exact key
          · have hlt := pos_lt_of_peek hpkR
            simp only [t_d] at hlt
            split at h
            · injection h with h; subst h; exact absurd he (Nat.ne_of_beq_eq_false rfl)
            · obtain ⟨q, hq, hv⟩ := peek_some hpkR
              simp only [t_d] at hq hv
              have key := ih _ _ _ e h he (by simp only [ParseState.advance, t_d]; omega) rfl
                (by simpa [ParseState.advance, t_d] using hD)
                (by simpa [ParseState.advance, t_d] using hT) (s₁.1.reset, s₁.2) hs1 (Or.inr rfl)
              simp only [ParseState.advance, t_d] at key
              rw [seg_append _ p1 p2, runToks_append, hr₁,
                seg_append _ (Nat.le_succ _) (by omega : ps_d.pos + 1 ≤ ps.tokens.size)]
              simp only [Option.bind_some]
              rw [runToks_append, seg_one _ hq]
              simpa [runToks, hv, stepTok] using key

/-- Item 844: a token array of the scanner's two shapes that `parseStream` refuses with
`undeclaredTagHandle` fails the state check. -/
lemma refused {ts : Toks} {e : ScanError} (hT : TagUsesShaped ts) (hD : DirectivesClosed ts)
    (h : parseStream ts = .error e) (he : e.ctorIdx = 39) : checkFrom {} (tokenEvents ts) = false := by
  cases hc : checkFrom {} (tokenEvents ts) with
  | false => rfl
  | true =>
    exfalso
    unfold tokenEvents at hc
    obtain ⟨s', hr, hs'⟩ := (checkFrom_go_iff ts.toList {} []).1 hc
    unfold parseStream at h
    simp only [bind, Except.bind] at h
    generalize hex : ParseState.expect _ YamlToken.streamStart "STREAM-START" = ex at h
    rcases ex with e1 | ps1
    · injection h with h
      subst h
      unfold ParseState.expect at hex
      repeat (split at hex)
      all_goals first
        | (injection hex with hex; subst hex; exact absurd he (Nat.ne_of_beq_eq_false rfl))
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
          have hlt := pos_lt_of_peek hpk
          simp only at hlt
          obtain ⟨p, hp, hv⟩ := peek_some hpk
          simp only at hp hv
          have key := loop_fails ts.size _ #[] .initial e h he
            (by simp only [ParseState.advance]; omega) rfl hD hT ({}, []) rfl (Or.inr rfl)
          simp only [ParseState.advance] at key
          have h0 : ts.toList = seg ts 0 ts.size := by
            simp only [seg, List.drop_zero, Nat.sub_zero]
            exact (List.take_of_length_le (by simp)).symm
          rw [h0, seg_append _ (Nat.zero_le 1) (by omega : 1 ≤ ts.size), runToks_append, seg_one _ hp] at hr
          simp only [runToks, hv, stepTok, Option.bind_some] at hr
          rw [key] at hr
          cases hr
        · cases hex
      · cases hex

end L4YAML.Tests.Guards.UndeclaredTagHandleRefused
