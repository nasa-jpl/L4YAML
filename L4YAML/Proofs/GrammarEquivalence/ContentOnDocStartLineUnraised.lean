module
public import L4YAML.Parser.TokenParser
public import L4YAML.Proofs.Serialization.ParseCheckFrom
public import L4YAML.Proofs.Parser.TokenGrammar
public import L4YAML.Proofs.Parser.ParserWellBehaved
public import L4YAML.Proofs.GrammarEquivalence.NodeWalk

@[expose] public section

/-!
# `contentOnDocumentStartLine` is raised only at a block start on its `---`'s line (item 861)

`prepareDocumentState` is the one place the parser raises `contentOnDocumentStartLine` (constructor 32):
the eighteen node functions never return it (`NodeWalk.all_ok` at that constructor).  At the raise the cursor stood on a
`---`, and the token behind it is a block start on the same line (`prepare_raised`): the token grammar's
`DocStartLineOk` fails there.  The documents in front were accepted, so the array is the one the stream
began with (`parseDocument_cf`).  `raised`: on a token array of the scanner's two shapes,
`parseStream ts = .error e → e.ctorIdx = 32 → ∃ d, L4YAML.Proofs.TokenGrammar.tok ts d = some YamlToken.documentStart ∧ ¬ DocStartLineOk ts d`.
-/

namespace L4YAML.Tests.Guards.ContentOnDocStartLineUnraised
open L4YAML L4YAML.TokenParser

open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.TokenGrammar (DocStartLineOk isBlockStart lineAt posAt)

/-- `parseDocument` returns 32 only out of `prepareDocumentState`. -/
lemma document_raised {ps : ParseState} {e : ScanError} (h : parseDocument ps = .error e)
    (he : e.ctorIdx = 32) : prepareDocumentState ps = .error e := by
  cases hp : prepareDocumentState ps with
  | error e' =>
    unfold parseDocument at h
    simp only [bind, Except.bind, hp] at h
    injection h with h
    rw [h]
  | ok p =>
    exfalso
    obtain ⟨dirs, ps₁⟩ := p
    unfold parseDocument at h
    simp only [bind, Except.bind, hp] at h
    split at h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · split at h
      · rename_i err hm
        injection h with h
        subst h
        exact ((NodeWalk.all_ok (NodeWalk.validate_free (by decide)) _).node _ rfl).err _ hm he
      · exact nomatch h

lemma peekPos_of {ps : ParseState} {p : Positioned YamlToken} (h : ps.tokens[ps.pos]? = some p) :
    ps.peekPos? = some p.pos := by
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  simp [ParseState.peekPos?, hlt]

/-- The claim: a `---` with a block start behind it on its line. -/
def Bad (ts : L4YAML.Proofs.TokenGrammar.Toks) : Prop := ∃ d, L4YAML.Proofs.TokenGrammar.tok ts d = some YamlToken.documentStart ∧ ¬ DocStartLineOk ts d

/-- `prepareDocumentState` returns 32 only at a `---` with a block start behind it on its line. -/
lemma prepare_raised {ps : ParseState} {e : ScanError} (h : prepareDocumentState ps = .error e)
    (he : e.ctorIdx = 32) : Bad ps.tokens := by
  unfold prepareDocumentState at h
  simp only [bind, Except.bind] at h
  split at h
  · injection h with h; subst h; exact absurd he (Nat.ne_of_beq_eq_false rfl)
  generalize hq : ParseState.mk _ _ _ _ _ _ _ _ _ _ = q at h
  have ht : q.tokens = ps.tokens := by
    rw [← hq]; exact L4YAML.Proofs.ParserWellBehaved.parseDirectives_tokens ps
  clear hq
  split at h
  · rename_i dsLine hds
    split at hds
    · rename_i hpk
      have hpk' : q.peek? = some YamlToken.documentStart := eq_of_beq hpk
      obtain ⟨p, hp, hv⟩ := peek_some hpk'
      rw [peekPos_of hp] at hds
      simp only [Option.map_some, Option.some.injEq] at hds
      rw [tryConsume_of_peek _ _ hpk'] at h
      have key : ∀ t, q.advance.peek? = some t → isBlockStart (some t) = true →
          ((q.advance.peekPos?.getD { offset := 0, line := 0, col := 0 }).line == dsLine) = true →
          Bad ps.tokens := fun t h1 h2 h3 => by
        obtain ⟨p', hp', hv'⟩ := peek_some h1
        rw [peekPos_of hp'] at h3
        have hp1 : ps.tokens[q.pos + 1]? = some p' := ht ▸ hp'
        rw [ht] at hp
        refine ⟨q.pos, by simp [L4YAML.Proofs.TokenGrammar.tok, hp, hv], fun hok => ?_⟩
        refine hok (by simp [L4YAML.Proofs.TokenGrammar.tok, hp1, hv', h2]) ?_
        simp only [lineAt, posAt, hp, hp1]
        rw [hds]; exact eq_of_beq h3
      split at h
      · rename_i h1
        split at h
        · rename_i h3; exact key _ h1 rfl h3
        · cases h
      · rename_i h1
        split at h
        · rename_i h3; exact key _ h1 rfl h3
        · cases h
      · cases h
    · cases hds
  · cases h

/-- The stream loop refused with 32: the documents in front were accepted, so the array is unchanged. -/
lemma loop_raised (fuel : Nat) : ∀ (ps : ParseState) (docs : Array YamlDocument) (st : StreamState)
    (e : ScanError), parseStreamLoop ps docs st fuel = .error e → e.ctorIdx = 32 →
    ps.pos ≤ ps.tokens.size → ps.declaredAnchors = #[] → DirectivesClosed ps.tokens →
    TagUsesShaped ps.tokens → Bad ps.tokens := by
  induction fuel with
  | zero => intro ps docs st e h; unfold parseStreamLoop at h; cases h
  | succ fuel ih =>
    intro ps docs st e h he hsz hdecl hD hT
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
      exact ih ps.advance docs .afterDocumentEnd e h he (by simp only [ParseState.advance]; omega) hdecl hD hT
    · rename_i t hpk
      split at h
      · injection h with h; subst h; exact absurd he (Nat.ne_of_beq_eq_false rfl)
      · generalize hpd : parseDocument ps = pr at h
        rcases pr with e' | ⟨doc, ps_d⟩
        · injection h with h
          subst h
          exact prepare_raised (document_raised hpd he) he
        · try dsimp only at h
          obtain ⟨t_d, p1, p2, -, -⟩ := parseDocument_cf ps doc ps_d hpd hsz hD hT hdecl
          generalize htc : ParseState.tryConsume _ YamlToken.documentEnd = tc at h
          obtain ⟨b, ps_t⟩ := tc
          try dsimp only at h
          rcases tryConsume_eq _ _ _ _ htc with ⟨rfl, rfl, -⟩ | ⟨rfl, hpkR, rfl⟩
          · split at h
            · injection h with h; subst h; exact absurd he (Nat.ne_of_beq_eq_false rfl)
            · have key := ih _ _ _ e h he (by simpa [t_d] using p2) rfl (by simpa [t_d] using hD)
                (by simpa [t_d] using hT)
              simpa only [t_d] using key
          · have hlt := pos_lt_of_peek hpkR
            simp only [t_d] at hlt
            split at h
            · injection h with h; subst h; exact absurd he (Nat.ne_of_beq_eq_false rfl)
            · have key := ih _ _ _ e h he (by simp only [ParseState.advance, t_d]; omega) rfl
                (by simpa [ParseState.advance, t_d] using hD)
                (by simpa [ParseState.advance, t_d] using hT)
              simpa only [ParseState.advance, t_d] using key

/-- Item 861: a token array of the scanner's two shapes that `parseStream` refuses with
`contentOnDocumentStartLine` has a `---` with a block start behind it on its line. -/
lemma raised {ts : L4YAML.Proofs.TokenGrammar.Toks} {e : ScanError} (hT : TagUsesShaped ts)
    (hD : DirectivesClosed ts) (h : parseStream ts = .error e) (he : e.ctorIdx = 32) : Bad ts := by
  unfold parseStream at h
  simp only [bind, Except.bind] at h
  generalize hex : ParseState.expect _ YamlToken.streamStart "STREAM-START" = ex at h
  rcases ex with e1 | ps1
  · injection h with h
    subst h
    exact absurd he ((NodeWalk.expect_ok rfl _ _).err _ hex)
  · try dsimp only at h
    unfold ParseState.expect at hex
    split at hex
    · rename_i t hpk
      split at hex
      · simp only [Except.ok.injEq] at hex
        subst hex
        have hlt := pos_lt_of_peek hpk
        simp only at hlt
        exact loop_raised ts.size _ #[] .initial e h he (by simp only [ParseState.advance]; omega) rfl hD hT
      · cases hex
    · cases hex

end L4YAML.Tests.Guards.ContentOnDocStartLineUnraised
