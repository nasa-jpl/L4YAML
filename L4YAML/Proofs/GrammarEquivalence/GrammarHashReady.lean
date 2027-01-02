module
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowCommentNative
public import L4YAML.Proofs.GrammarEquivalence.HashBoundarySource

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.PreprocessProduction
open L4YAML.Proofs.Acceptance
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScalarProduction (consumeNewline_sbreak_corr)
open L4YAML.Tests.Guards.GrammarFlowCommentNative (peekBack_white_of_whites GStar_SSWhite_chars)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarHashReady

/-- A hash at the actual cursor has the original comment-start gate.
This is weaker than requiring a particular comment parse or token shape. -/
def HashReady (s : ScannerState) : Prop := s.peek?=some '#' → CommentOk s

lemma comment_gate {s : ScannerState} (h : CommentOk s) :
    (s.col == 0 || match s.peekBack? with
      | some c => isWhiteSpaceBool c || isLineBreakBool c || c == '\uFEFF'
      | none => true)=true := by
  rcases h with he|he|⟨c,he,h⟩
  · simp [he]
  · simp [he]
  · simp only [he]; change (s.col == 0 || (isWhiteSpaceBool c || isLineBreakBool c || c == '\uFEFF'))=true; simp [h]

lemma comment_no_hash {s : ScannerState} (hr : HashReady s) :
    (skipToContentComment s).peek? ≠ some '#' := by
  intro hh
  have he := skipToContentComment_identity_of_content_peek s '#' hh (by decide)
  have hs : s.peek?=some '#' := by simpa [he] using hh
  have hg := comment_gate (hr hs)
  have hstop := collectCommentTextLoop_stops_at_break_or_eof
    s.advance "" (s.advance.inputEnd-s.advance.offset) (Nat.le_refl _)
  unfold skipToContentComment at hh
  simp only [hs,hg,ite_true] at hh
  split at hh <;> rename_i hback
  all_goals
    rw [hback] at hg
    dsimp only [] at hg
    simp only [hg,ite_true] at hh
    have hpk : (collectCommentTextLoop s.advance "" (s.advance.inputEnd-s.advance.offset)).2.peek?=some '#' := hh
    rcases hstop with hnone|⟨c,hc,hb⟩
    · rw [hnone] at hpk; cases hpk
    · rw [hpk] at hc; cases hc; exact absurd hb (by decide)

lemma same_cursor_hash {s t : ScannerState} {q : SurfPos}
    (hs : ScannerSurfCorr s q) (ht : ScannerSurfCorr t q) (hi : t.input=s.input)
    (h : HashReady s) : HashReady t := by
  intro hp
  obtain ⟨pre,hpre,hbytes⟩ := hs.input_prefix
  obtain ⟨pre',hpre',hbytes'⟩ := ht.input_prefix
  have he : pre'=pre := List.append_cancel_right (by rw [←hpre',hi,hpre])
  have hoff : t.offset=s.offset := by rw [←hbytes',he,hbytes]
  have hcol : t.col=s.col := ht.col_eq.symm.trans hs.col_eq
  have hback : t.peekBack?=s.peekBack? := by unfold ScannerState.peekBack?; rw [hi,hoff]
  have hpeek := (peek_eq_head_of_corr hs).trans (peek_eq_head_of_corr ht).symm
  rcases h (hpeek.trans hp) with he|he|⟨c,he,hh⟩
  · exact .inl (hcol.trans he)
  · exact .inr (.inl (hback.trans he))
  · exact .inr (.inr ⟨c,hback.trans he,hh⟩)

lemma ws_hash {s t : ScannerState} {q : SurfPos}
    (hc : ScannerSurfCorr s q) (hp : skipToContentWs s=.ok t) (hr : HashReady s) :
    HashReady t := by
  obtain ⟨r,hw,hcorr⟩ := skipToContentWs_ok_corr s q t hc hp
  have hi := L4YAML.Proofs.ScannerCoupling.skipToContentWs_input s t hp
  cases hw with
  | nil => exact same_cursor_hash hc hcorr hi hr
  | cons a b c hs ht =>
    obtain ⟨w,hback,hwhite⟩ := peekBack_white_of_whites hc hcorr hi (.mk _ _ _ hs ht)
    exact fun _ => .inr (.inr ⟨w,hback,by simp [hwhite]⟩)

lemma skip_hash (fuel : Nat) : ∀ {s t : ScannerState} {q : SurfPos},
    ScannerSurfCorr s q → fuel ≥ s.inputEnd-s.offset+1 → HashReady s →
    skipToContentLoop s fuel=.ok t → t.peek?≠some '#' := by
  induction fuel with
  | zero => intro s t q hc hf hr hp; omega
  | succ fuel ih =>
    intro s t q hc hf hr hp
    unfold skipToContentLoop at hp
    dsimp only [] at hp
    split at hp
    · cases hp
    · rename_i s1 hws
      obtain ⟨r,hw,hcr⟩ := skipToContentWs_ok_corr s q s1 hc hws
      obtain ⟨v,hcomment,hcv,hok⟩ := skipToContentComment_corr s1 r hcr
      have hsafe := comment_no_hash (ws_hash hc hws hr)
      split at hp
      · rename_i c hpk
        split at hp
        · rename_i hlb
          obtain ⟨q',hc'⟩ := consumeNewline_corr (skipToContentComment s1) v c hcv hpk hlb
          have ⟨h_ws_off,h_ws_end⟩ := skipToContentWs_offset_mono s s1 hws
          have ⟨h_sc_off,h_sc_end⟩ := skipToContentComment_offset_mono s1
          have ⟨h_cn_off,h_cn_end⟩ := consumeNewline_offset_advance (skipToContentComment s1) c hpk hlb
          have hie : (consumeNewline (skipToContentComment s1)).inputEnd=s.inputEnd := by rw [h_cn_end,h_sc_end,h_ws_end]
          have hf' : fuel≥ (consumeNewline (skipToContentComment s1)).inputEnd-(consumeNewline (skipToContentComment s1)).offset+1 := by
            have hmore := peek_some_hasMore (skipToContentComment s1) c hpk
            rw [h_sc_end,h_ws_end] at hmore
            rw [hie]; omega
          have hz : (consumeNewline (skipToContentComment s1)).col=0 := by
            have ⟨z,hb,hcz⟩ := consumeNewline_sbreak_corr (skipToContentComment s1) v c hcv hpk hlb
            rw [←hcz.col_eq]; cases hb <;> rfl
          split at hp
          · exact ih (corr_of_simpleKeyAllowed_update true hc') hf' (fun _ => .inl hz) hp
          · exact ih hc' hf' (fun _ => .inl hz) hp
        · cases hp; exact hsafe
      · rename_i hnone
        cases hp; rw [hnone]; simp

lemma prep_no_hash {i : String} {s p : ScannerState}
    (path : ScanPrefix i s) (hr : HashReady s)
    (hp : scanNextToken_preprocess s=.ok (some (p,'#'))) : False := by
  obtain ⟨q,hcorr⟩ := corr_of_prefix path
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
            exact skip_hash (s.inputEnd-s.offset+1) hcorr (by omega) hr hw hd'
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
            exact skip_hash (s.inputEnd-s.offset+1) hcorr (by omega) hr hw hd'



open L4YAML.Tests.Guards.HashBoundarySource
lemma from_boundary {s : ScannerState} {q : SurfPos} (hc : ScannerSurfCorr s q)
    (hb : HashBoundary q) : HashReady s := by
  intro hp
  rcases hb with hz|hh
  · exact .inl (hc.col_eq.symm.trans hz)
  · exact (hh ((peek_eq_head_of_corr hc).symm.trans hp)).elim

lemma from_borrowed {s : ScannerState} {q r : SurfPos} (hc : ScannerSurfCorr s r)
    (hs : q.chars <:+ s.input.toList) (hw : GStar SSWhite q r)
    (hb : HashBoundary q) : HashReady s := by
  cases hw with
  | nil => exact from_boundary hc hb
  | cons a b c h1 ht =>
    obtain ⟨pre,hpre⟩ := hs
    obtain ⟨ws,hws,hall⟩ := GStar_SSWhite_chars (.cons _ _ _ h1 ht)
    have hne : ws≠[] := by
      intro hz; rw [hz] at hws
      have hl := GStar_SSWhite_length ht
      have hlen := congrArg List.length hws
      cases h1 <;> simp only [List.nil_append,List.length_cons] at hlen hl <;> omega
    obtain ⟨post,hpost,hbytes⟩ := hc.input_prefix
    have he : post=pre++ws := List.append_cancel_right (by rw [←hpost,←hpre,hws,List.append_assoc])
    have hp' : post≠[] := by rw [he]; simp [hne]
    have hback := peekBack_eq_last_prefix hpost hbytes hp'
    have hlast : post.getLast hp'=ws.getLast hne := by subst post; exact List.getLast_append_right hne
    have hw' := hall (ws.getLast hne) (List.getLast_mem hne)
    exact fun _ => .inr (.inr ⟨_,hback,by rw [hlast,hw']; rfl⟩)

end L4YAML.Tests.Guards.GrammarHashReady
