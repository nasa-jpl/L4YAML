module
public import L4YAML.Proofs.Production.Acceptance.BlockScalar
public import L4YAML.Proofs.Production.Acceptance.Properties

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
namespace L4YAML.Tests.Guards.GrammarScalarHeader

lemma indent_ok {q r : SurfPos} (h : SCIndentationIndicator q r) :
    ∃ m, IndentOk m q r ∧ q.col≤r.col := by
  cases h with
  | empty => exact ⟨none,.auto _,Nat.le_refl _⟩
  | digit =>
    rename_i h
    cases h with
    | mk c rest col hc => exact ⟨_,.digit c rest col hc.1 hc.2,by simp⟩

lemma chomp_ok {q r : SurfPos} (h : SCChompingIndicator q r) :
    ∃ c, ChompOk c q r ∧ q.col≤r.col := by
  cases h with
  | empty => exact ⟨.clip,.clip _,Nat.le_refl _⟩
  | strip => rename_i h; cases h; exact ⟨.strip,.strip _ _,by simp⟩
  | keep => rename_i h; cases h; exact ⟨.keep,.keep _ _,by simp⟩

lemma indicators_ok {q r : SurfPos}
    (h : GAlt (GSeq SCIndentationIndicator SCChompingIndicator)
      (GSeq SCChompingIndicator SCIndentationIndicator) q r) :
    ∃ c m, HeaderIndicatorsOk c m q r ∧ q.col≤r.col := by
  cases h with
  | left h =>
    cases h
    rename_i hi hc
    obtain ⟨m,hm,hmi⟩ := indent_ok hi
    obtain ⟨c,hc,hci⟩ := chomp_ok hc
    exact ⟨c,m,.indentFirst _ _ _ _ _ hm hc,Nat.le_trans hmi hci⟩
  | right h =>
    cases h
    rename_i hc hi
    obtain ⟨m,hm,hmi⟩ := indent_ok hi
    obtain ⟨c,hc,hci⟩ := chomp_ok hc
    exact ⟨c,m,.chompFirst _ _ _ _ _ hc hm,Nat.le_trans hci hmi⟩

/-- CRLF normalization may consume one more byte than a particular source
    derivation of bare CR. The header never refuses in either case. -/
lemma break_ok_exists {q r : SurfPos} (h : SBBreak q r) : ∃ r', SBBreakOk q r' := by
  cases h with
  | crLf rest col => exact ⟨_,.crLf rest col⟩
  | lf rest col => exact ⟨_,.lf rest col⟩
  | cr rest col =>
    by_cases he : rest.head?=some '\n'
    · cases rest with
      | nil => simp at he
      | cons c cs => simp at he; subst c; exact ⟨_,.crLf cs col⟩
    · exact ⟨_,.cr rest col he⟩

lemma tails_no_comment {q r e : SurfPos} (hw : GStar SSWhite q r) (hb : SBComment r e) :
    ∃ f, HeaderTailOk q f := by
  cases hb with
  | eof col => exact ⟨_,.eof q col hw⟩
  | «break» =>
    rename_i hb
    obtain ⟨f,hf⟩ := break_ok_exists hb
    exact ⟨f,.break_ q _ f hw hf⟩

lemma tails_comment {q r e : SurfPos} (hw : GPlus SSWhite q r) (h : SCNbCommentText r e) {f : SurfPos}
    (hb : SBComment e f) : ∃ f', HeaderTailOk q f' := by
  cases h with
  | mk rest col e htext =>
    have hc := GStar_mono (P:=SCommentChar) (Q:=GChar CommentCharOk) (fun _ _ hstep => by
      cases hstep with
      | mk c cs k hn =>
        exact GChar.mk _ _ _ (Bool.eq_false_iff.mpr (fun hh => hn ((isLineBreak_iff c).1 hh)))) htext
    cases hb with
    | eof col' => exact ⟨_,.commentEof q rest col col' hw hc⟩
    | «break» =>
      rename_i hb
      obtain ⟨f',hf⟩ := break_ok_exists hb
      exact ⟨f',.commentBreak q e f' rest col hw hc hf⟩

lemma tails_ok {q r : SurfPos} (h : SSBComment q r) (hpos : 0<q.col) :
    ∃ r', HeaderTailOk q r' := by
  cases h with
  | noSep => rename_i hb; exact tails_no_comment (.nil _) hb
  | withSep =>
    rename_i hs hc hb
    cases hs with
    | startOfLine => simp at hpos
    | whites _ _ hwhite =>
      cases hc with
      | none => exact tails_no_comment (GPlus_toGStar hwhite) hb
      | some => rename_i hcm; exact tails_comment hwhite hcm hb

/-- The original block-header grammar proves the actual scanner header
    parse and newline consume succeed, independently of the body. -/
lemma native_header_ok {p : ScannerState} {q r : SurfPos} {c : Char} {a : SurfPos}
    (hp : ScannerSurfCorr p q) (hl : GLit c q a) (hc : c='|' ∨ c='>')
    (h : SCBBlockHeader a r) :
    ∃ t, scanBlockScalarConsumeNewline
      (scanBlockScalarSkipComment (skipWhitespace (parseBlockHeaderLoop p.advance .clip none 2).2.2))=.ok t := by
  have ha : ScannerSurfCorr p.advance a := by
    cases hl
    exact advance_corr hp (by rcases hc with rfl|rfl <;> decide) (by rcases hc with rfl|rfl <;> decide)
  have hpos : 0<a.col := by cases hl; simp
  cases h with
  | mk =>
    rename_i hind htail
    obtain ⟨chomp,m,hind',hcol⟩ := indicators_ok hind
    obtain ⟨f,htail'⟩ := tails_ok htail (by omega)
    obtain ⟨p1,he,hp1,_⟩ := parseBlockHeaderLoop_accepts p.advance ha hind' htail'.head
    obtain ⟨p2,hok,_,_⟩ := blockHeaderTail_accepts p1 hp1 htail'
    exact ⟨p2,by simpa [he] using hok⟩

end L4YAML.Tests.Guards.GrammarScalarHeader
