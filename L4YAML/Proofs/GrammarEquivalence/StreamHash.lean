module
public import L4YAML.Proofs.GrammarEquivalence.GrammarStreamClosure

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.PreprocessProduction
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarRoleTape (Role Read Action)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin)
open L4YAML.Tests.Guards.GrammarOwnedColonTape (Tape)
open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarRoute
open L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
namespace L4YAML.Tests.Guards.StreamHash

def Naked (q : SurfPos) : Prop := q.chars.head?=some '#' ∧ q.col≠0

lemma bad_head {q : SurfPos} (h : Naked q) (he : SepHead q) : False := by
  obtain ⟨cs,col⟩ := q
  cases cs <;> simp_all [Naked,SepHead]

lemma held {q r : SurfPos} (h : Naked q) (he : q=r ∨ SepHead q) : Naked r := by
  rcases he with rfl|he
  · exact h
  · exact (bad_head h he).elim

lemma persist {q r : SurfPos} {a b ps qs : List Bool} {u v : Role}
    (hf : Fragment q r a b u v ps qs) (h : Naked q) : Naked r := by
  have he := h.1
  cases hf with
  | seqOpen hl _ | mapOpen hl _ | seqClose hl _ | mapClose hl _ => cases hl; cases he
  | neutral hr _ _ =>
    cases hr with
    | sep ht => exact held h (sep_shape ht)
    | inlineSep ht => exact held h (sepInLine_shape ht)
    | comments ht => exact held h (sslComments_shape ht)
    | lineComment ht => exact (bad_head h (slComment_head ht)).elim
    | indent ht => cases ht <;> first | exact h | cases he
    | emptyNode ht => cases ht; exact h
    | docPrefix ht =>
      cases ht with
      | bom => cases he
      | comments _ _ ht =>
        cases ht with
        | nil => exact h
        | cons _ _ _ hx _ => exact (bad_head h (slComment_head hx)).elim
    | directive ht => cases ht <;> cases he
    | docStart ht | docEnd ht | literal ht _ | folded ht _ => cases ht; cases he
    | plain ht _ _ =>
      obtain ⟨c,rest,hq,_⟩ := plain_facts ht
      rw [hq] at he
      cases he
      obtain ⟨_,hfirst,_⟩ := plain_steps ht
      have hs := L4YAML.Tests.Guards.GrammarLicensedExecution.plain_first_sepStop hfirst
      simp [SepStop,hq] at hs
    | quotedSingle ht _ _ => cases ht; cases ‹GLit '\'' q _›; cases he
    | quotedDouble ht _ => cases ht; cases ‹GLit '"' q _›; cases he
    | tag ht _ => cases ht <;> cases he
    | anchor ht | alias ht _ | dash ht | question ht _ | colon ht _ | gluedColon ht | comma ht => cases ht; cases he

lemma tape {q r : SurfPos} {a b ps qs : List Bool} {u v : Role}
    {ls ex : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape q r a b u v ps qs ls ex floor lock) : Naked q → Naked r := by
  induction h with
  | nil _ => exact id
  | atom h _ _ _ _ => exact persist h
  | append _ _ ih1 ih2 => exact fun hx => ih2 (ih1 hx)
  | pending _ _ _ _ _ _ _ _ h _ _ ih | started _ _ _ _ _ _ h _ _ ih
  | explicitPending _ _ _ _ _ _ h _ _ ih | explicitStarted _ _ _ _ _ h _ _ ih =>
    exact fun hx => persist h (ih hx)

lemma comment_moves {w : ScannerState} (hp : w.peek?=some '#') (ho : CommentOk w) :
    skipToContentComment w ≠ w := by
  have hb : (w.col == 0 || match w.peekBack? with | some c => isWhiteSpaceBool c || isLineBreakBool c || c == '\uFEFF' | none => true)=true := by
    rcases ho with he|he|⟨ch,he,hb⟩ <;> simp_all
  intro he
  have hoff : (skipToContentComment w).offset = (collectCommentTextLoop w.advance "" (w.advance.inputEnd-w.advance.offset)).2.offset := by
    unfold skipToContentComment
    simp only [hp]
    split <;> simp_all
  rw [he] at hoff
  have hmore := peek_some_hasMore w '#' hp
  have ⟨h_off,_⟩ := collectCommentTextLoop_offset_mono w.advance "" (w.advance.inputEnd - w.advance.offset)
  have hadv_gt : w.advance.offset > w.offset := by
    rw [advance_offset_eq w hmore]; exact raw_next_gt _ _
  omega

lemma ws {s w : ScannerState} {q : SurfPos} (hc : ScannerSurfCorr s q)
    (hg : s.peek?=some '#' → CommentOk s) (hw : skipToContentWs s=.ok w)
    (hp : w.peek?=some '#') : CommentOk w := by
  obtain ⟨a,ha,hcw⟩ := skipToContentWs_ok_corr s q w hc hw
  have hi := skipToContentWs_input _ _ hw
  cases ha with
  | nil =>
    have hoff := ScannerSurfCorr_same_offset hcw hc hi
    have hcol : w.col=s.col := hcw.col_eq.symm.trans hc.col_eq
    have hpe := (peek_eq_head_of_corr hc).trans ((peek_eq_head_of_corr hcw).symm.trans hp)
    simpa only [CommentOk,ScannerState.peekBack?,hi,hoff,hcol] using hg hpe
  | cons _ _ _ h1 h2 =>
    obtain ⟨c,hc',hh⟩ := GrammarFlowCommentNative.peekBack_white_of_whites hc hcw hi (.mk _ _ _ h1 h2)
    exact .inr (.inr ⟨c,hc',by simp [hh]⟩)

lemma loop (fuel : Nat) {s t : ScannerState} {q : SurfPos}
    (hfuel : fuel ≥ s.inputEnd-s.offset+1)
    (h : skipToContentLoop s fuel=.ok t) (hc : t.peek?=some '#')
    (hsrc : ScannerSurfCorr s q) (hg : s.peek?=some '#' → CommentOk s) : False := by
  induction fuel generalizing s t q with
  | zero => omega
  | succ f ih =>
    unfold skipToContentLoop at h
    dsimp only [] at h
    split at h
    · contradiction
    · rename_i w hw
      split at h
      · rename_i d hd
        split at h
        · rename_i hlb
          obtain ⟨hwa,hwe⟩ := skipToContentWs_offset_mono s w hw
          obtain ⟨hca,hce⟩ := skipToContentComment_offset_mono w
          obtain ⟨hna,hne⟩ := consumeNewline_offset_advance (skipToContentComment w) d hd hlb
          have hie : (consumeNewline (skipToContentComment w)).inputEnd=s.inputEnd := by rw [hne,hce,hwe]
          have hlt := peek_some_hasMore (skipToContentComment w) d hd
          have hslt : s.offset<s.inputEnd := by rw [hce,hwe] at hlt; omega
          have hnext : f ≥ (consumeNewline (skipToContentComment w)).inputEnd-(consumeNewline (skipToContentComment w)).offset+1 := by rw [hie]; omega
          obtain ⟨_,_,hcw⟩ := skipToContentWs_ok_corr _ _ _ hsrc hw
          obtain ⟨_,_,hcm,_⟩ := skipToContentComment_corr _ _ hcw
          obtain ⟨a,_,hz,ha⟩ := consumeNewline_break_prod _ _ _ hcm hd hlb
          have hcol := ha.col_eq.symm.trans hz
          split at h
          · exact ih (s:={consumeNewline (skipToContentComment w) with simpleKeyAllowed:=true}) (q:=a)
              hnext h hc ⟨ha.chars_from,ha.col_eq,ha.end_eq,ha.input_prefix,ha.indent_cols_nonneg,ha.line_col⟩ (fun _ => .inl hcol)
          · exact ih hnext h hc ha (fun _ => .inl hcol)
        · rename_i hnb
          cases h
          have hid := skipToContentComment_identity_of_content_peek w d hd hnb
          rw [hid] at hc
          exact comment_moves hc (ws hsrc hg hw hc) hid
      · rename_i hh
        cases h; rw [hh] at hc; contradiction

lemma no_hash {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hi : Inside i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) : c≠'#' := by
  intro he
  subst c
  obtain ⟨_,_,_,_,_,_,hcut⟩ := hi
  have hz := collection_depth path hcut
  obtain ⟨w,hw,he⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_inFlow_elim (by omega) hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq _ _ _ hp
  rw [he] at hpk
  have hpeek := (L4YAML.Proofs.ScanStrictCoupling.saveSimpleKey_peek _).symm.trans hpk
  obtain ⟨q,hq⟩ := corr_of_prefix path
  apply loop _ (Nat.le_refl _) hw hpeek hq
  intro hhash
  by_cases h0 : s.col=0
  · exact .inl h0
  have hn : Naked (surf i s) := by
    rw [surf_of_corr (prefix_input path) hq]
    exact ⟨(peek_eq_head_of_corr hq).symm.trans hhash,by rw [hq.col_eq]; exact h0⟩
  cases hcut with
  | seq hl ht | map hl ht =>
    obtain ⟨_,_,_,_,_,_,_,_,⟨_,heq⟩,_,htape,_⟩ := ht
    rcases heq with rfl | hcom
    · have hb := (tape htape hn).1
      cases hl; cases hb
    · exact hcom

lemma no_hash_all {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c))) : c≠'#' := by
  rcases GrammarStreamClosure.classify_clean hm path with hi|⟨_,_,gate⟩
  · exact no_hash path hi hp
  intro he; subst c
  obtain ⟨q,hq⟩ := corr_of_prefix path
  unfold scanNextToken_preprocess at hp
  simp only [bind,Except.bind,pure,Except.pure] at hp
  split at hp
  · cases hp
  · rename_i w hw
    split at hp
    · cases hp
    · split at hp
      · split at hp
        · cases hp
        · split at hp
          · cases hp
          · rename_i d hd
            have hd' : w.peek?=some d := by
              rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_peek,
                L4YAML.Proofs.ScanStrictCoupling.saveSimpleKey_peek] at hd
              change (unwindIndents w w.col).peek?=some d at hd
              rwa [L4YAML.Proofs.ColFloor.unwindIndents_peek] at hd
            have he : d='#' := (Prod.mk.inj (Option.some.inj (Except.ok.inj hp))).2
            subst d
            exact loop _ (Nat.le_refl _) hw hd' hq gate
      · split at hp
        · cases hp
        · split at hp
          · cases hp
          · rename_i d hd
            have hd' : w.peek?=some d := by
              simpa [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_peek,
                L4YAML.Proofs.ScanStrictCoupling.saveSimpleKey_peek] using hd
            have he : d='#' := (Prod.mk.inj (Option.some.inj (Except.ok.inj hp))).2
            subst d
            exact loop _ (Nat.le_refl _) hw hd' hq gate

end L4YAML.Tests.Guards.StreamHash
