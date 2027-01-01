module
public import L4YAML.Proofs.GrammarEquivalence.GrammarStreamClosure
public import L4YAML.Proofs.Production.Acceptance.BlockScalar

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.ScalarCoupling
open L4YAML.Proofs.ScalarProduction L4YAML.Proofs.Acceptance
open L4YAML.Proofs.Serialization.TraceOf
namespace L4YAML.Tests.Guards.StreamBlock

lemma brk {q r : SurfPos} (h : SBBreak q r) : ∃ t, SBBreakOk q t := by
  cases h with
  | lf => exact ⟨_,.lf _ _⟩
  | crLf => exact ⟨_,.crLf _ _⟩
  | cr rest col =>
    by_cases hh : rest.head?=some '\n'
    · cases rest <;> cases hh; exact ⟨_,.crLf _ _⟩
    · exact ⟨_,.cr _ _ hh⟩

lemma white {q a r : SurfPos} (w : GStar SSWhite q a) (h : SBComment a r) : ∃ t, HeaderTailOk q t := by
  cases h with
  | eof => exact ⟨_,.eof _ _ w⟩
  | «break» => rename_i hb; obtain ⟨_,hh⟩ := brk hb; exact ⟨_,.break_ _ _ _ w hh⟩

lemma tail {q r : SurfPos} (h : SSBComment q r) (hp : q.col>0) : ∃ t, HeaderTailOk q t := by
  cases h with
  | noSep => rename_i hb; exact white (.nil _) hb
  | withSep =>
    rename_i hw ho hb
    cases hw with
    | startOfLine => cases hp
    | whites =>
      rename_i hw
      cases ho with
      | none => exact white (GPlus.toGStar hw) hb
      | some =>
        rename_i h
        cases h with
        | mk =>
          rename_i hg
          have hc := GStar_mono (Q:=GChar CommentCharOk) (fun _ _ hh => by
            cases hh; constructor
            unfold CommentCharOk
            exact Bool.eq_false_iff.mpr (fun h => by
              have := (L4YAML.CharPredicates.isLineBreak_iff _).mp h; contradiction)) hg
          cases hb with
          | eof => exact ⟨_,.commentEof _ _ _ _ hw hc⟩
          | «break» => rename_i hb; obtain ⟨_,hh⟩ := brk hb; exact ⟨_,.commentBreak _ _ _ _ _ hw hc hh⟩

lemma indicators {q r : SurfPos}
    (h : GAlt (GSeq SCIndentationIndicator SCChompingIndicator)
      (GSeq SCChompingIndicator SCIndentationIndicator) q r) :
    q.col ≤ r.col ∧ ∃ c m, HeaderIndicatorsOk c m q r := by
  have hi : ∀ a b, SCIndentationIndicator a b → a.col≤b.col ∧ ∃ m, IndentOk m a b := by
    intro a b h
    cases h with
    | empty => exact ⟨Nat.le_refl _,_,.auto _⟩
    | digit =>
      rename_i h; cases h; rename_i hh
      exact ⟨Nat.le_succ _,_,.digit _ _ _ hh.1 hh.2⟩
  have hc : ∀ a b, SCChompingIndicator a b → a.col≤b.col ∧ ∃ c, ChompOk c a b := by
    intro a b h
    cases h with
    | empty => exact ⟨Nat.le_refl _,_,.clip _⟩
    | strip => rename_i h; cases h; exact ⟨Nat.le_succ _,_,.strip _ _⟩
    | keep => rename_i h; cases h; exact ⟨Nat.le_succ _,_,.keep _ _⟩
  cases h with
  | left =>
    rename_i h; cases h; rename_i h1 h2
    obtain ⟨a,_,ha⟩ := hi _ _ h1
    obtain ⟨b,_,hb⟩ := hc _ _ h2
    exact ⟨Nat.le_trans a b,_,_,.indentFirst _ _ _ _ _ ha hb⟩
  | right =>
    rename_i h; cases h; rename_i h1 h2
    obtain ⟨a,_,ha⟩ := hc _ _ h1
    obtain ⟨b,_,hb⟩ := hi _ _ h2
    exact ⟨Nat.le_trans a b,_,_,.chompFirst _ _ _ _ _ ha hb⟩

lemma header {s : ScannerState} {q r : SurfPos} (hc : ScannerSurfCorr s q)
    (h : SCBBlockHeader q r) (hp : q.col>0) :
    ∃ t, scanBlockScalarConsumeNewline (scanBlockScalarSkipComment (skipWhitespace
      (parseBlockHeaderLoop s .clip none 2).2.2))=.ok t := by
  cases h with
  | mk =>
    rename_i ha hb
    obtain ⟨hle,_,_,hi⟩ := indicators ha
    obtain ⟨_,ht⟩ := tail hb (by omega)
    obtain ⟨u,he,hu,_⟩ := parseBlockHeaderLoop_accepts s hc hi ht.head
    obtain ⟨t,hh,_⟩ := blockHeaderTail_accepts u hu ht
    rw [he]; exact ⟨t,hh⟩
lemma autoDetect_paid (probe : ScannerState) (cs : List Char) (col w wl n fuel ie : Nat)
    (hcorr : ScannerSurfCorr probe ⟨cs, col⟩)
    (h_fuel : fuel ≥ ie - probe.offset + 1) (h_ie : probe.inputEnd ≤ ie)
    (hstop : blockAutoIndent n cs col w ≠ none) :
    (autoDetectBlockScalarIndentLoop probe w wl n fuel ie).2.2.2 = none := by
  induction fuel generalizing probe cs col w wl with
  | zero => omega
  | succ fuel' ih =>
    have hs := skipSpaces_exact hcorr
    have hpk := peek_eq_head hs
    have hcol : (skipSpaces probe).col = col + (cs.takeWhile (· == ' ')).length := hs.col_eq.symm
    have ho := L4YAML.Proofs.ScannerCorrectness.skipSpaces_offset_ge probe
    have hie := skipSpaces_inputEnd probe
    simp only at hpk
    rw [blockAutoIndent_eq] at hstop
    unfold autoDetectBlockScalarIndentLoop
    dsimp only []
    rw [hpk,hcol]
    generalize hjd : (cs.takeWhile (· == ' ')).length = j at *
    cases hD : cs.dropWhile (· == ' ') with
    | nil => simp only [List.head?_nil]; split <;> rfl
    | cons c rest =>
      rw [hD] at hs hstop
      simp only [List.head?_cons]
      have hpeek : (skipSpaces probe).peek? = some c := by rw [peek_eq_head hs]; rfl
      have hmore := peek_some_has_more hpeek
      split
      · rename_i h; simp [h] at hstop
      · rename_i h
        simp only [h, Bool.false_eq_true, ↓reduceIte] at hstop
        split
        · rename_i hlb
          simp only [hlb, ↓reduceIte] at hstop
          have ho2 := consumeNewline_offset_advance _ c hpeek hlb
          have ho2a := ho2.1
          apply ih _ _ _ _ _ (consumeNewline_exact hs hlb) (by omega) (by rw [ho2.2,hie]; exact h_ie)
          have eq : (if col+j>w then col+j else w) = max w (col+j) := by split <;> omega
          rwa [eq]
        · rename_i hlb
          split
          · rename_i hw; simp [hlb,hw] at hstop
          · rfl

def Safe (s : ScannerState) : Prop := ∀ e, scanBlockScalar s=.error e → e.ctorIdx=0

lemma block {s : ScannerState} {c : Char} {rest : List Char} {col : Nat} {t m : SurfPos}
    (hc : ScannerSurfCorr s ⟨c::rest,col⟩) (hn : isLineBreakBool c=false)
    (hh : SCBBlockHeader ⟨rest,col+1⟩ t)
    (hs : blockScalarStop (max 0 (s.currentIndent+1)).toNat ⟨c::rest,col⟩=some m) : Safe s := by
  have ha := adv_corr hc hn
  obtain ⟨u,hu⟩ := header ha hh (Nat.succ_pos _)
  obtain ⟨sp_hdr, hprod_hdr, hcorr_hdr⟩ := parseBlockHeaderLoop_prod s.advance _ ha 2
  obtain ⟨sp_ws, hprod_ws, hcorr_ws⟩ :=
    skipWhitespace_corr (parseBlockHeaderLoop s.advance .clip none 2).2.2 sp_hdr hcorr_hdr
  obtain ⟨sp_cmt, hprod_cmt, hcorr_cmt⟩ := scanBlockScalarSkipComment_prod _ sp_ws hcorr_ws
  have hnl := consumeHeaderNewline_exact hcorr_cmt hu
  rw [← afterLine_comment hprod_cmt, ← afterLine_white hprod_ws, ← afterLine_header hprod_hdr] at hnl
  have hd : (parseBlockHeaderLoop s.advance .clip none 2).2.1 = blockHeaderDigit false none 2 rest := by
    simpa using headerDigit_exact 2 s.advance .clip none rest (col+1) ha
  intro e he
  unfold scanBlockScalar at he
  simp only [hu] at he
  unfold scanBlockScalarBody at he
  rw [hd] at he
  simp only [blockScalarStop] at hs
  generalize afterLine ⟨rest,col+1⟩ = a at hs hnl
  obtain ⟨cs,l⟩ := a
  cases h : blockHeaderDigit false none 2 rest with
  | some d =>
    rw [h] at he
    dsimp only at he
    split at he <;> cases he
    rfl
  | none =>
    rw [h] at hs he
    have hne : blockAutoIndent (max 0 (s.currentIndent+1)).toNat cs l 0 ≠ none := by
      intro heq
      simp only [heq,Option.bind_none] at hs; cases hs
    have herr := autoDetect_paid u cs l 0 0 _ _ _ hnl (Nat.le_refl _) (scanBlockScalar_afterNewline_inputEnd hu) hne
    simp only [autoDetectBlockScalarIndent,herr] at he
    split at he <;> cases he
    rfl

end L4YAML.Tests.Guards.StreamBlock
