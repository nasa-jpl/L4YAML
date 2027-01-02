module
public import L4YAML.Proofs.GrammarEquivalence.GrammarSignificant

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.PreprocessProduction
open L4YAML.Proofs.Serialization.TraceOf
namespace L4YAML.Tests.Guards.GrammarNativeLanding

lemma whitespace_stop {s t : ScannerState} {c : Char}
    (h : skipToContentWs s=.ok t) (hc : t.peek?=some c) : isWhiteSpaceBool c=false := by
  unfold skipToContentWs at h
  split at h
  · dsimp only [] at h
    split at h
    · split at h
      · split at h <;> try split at h <;> try split at h
        all_goals first | contradiction | (cases h; exact skipWhitespace_peek_not_ws _ _ hc)
      · cases h
        rename_i ht
        have hspace : c ≠ ' ' := fun he => L4YAML.Proofs.LandingTab.skipSpaces_peek_ne_space s (he ▸ hc)
        have htab : c ≠ '\t' := by intro he; subst c; simp_all
        simp [isWhiteSpaceBool,isSpaceBool,isTabBool,hspace,htab]
    · cases h; exact skipWhitespace_peek_not_ws _ _ hc
  · cases h; exact skipWhitespace_peek_not_ws _ _ hc

lemma loop_not_white (fuel : Nat) {s t : ScannerState} {c : Char}
    (hfuel : fuel ≥ s.inputEnd-s.offset+1)
    (h : skipToContentLoop s fuel=.ok t) (hc : t.peek?=some c) : isWhiteSpaceBool c=false := by
  induction fuel generalizing s t with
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
          split at h
          · exact ih (s := {consumeNewline (skipToContentComment w) with simpleKeyAllowed := true}) hnext h hc
          · exact ih hnext h hc
        · rename_i hnb
          cases h
          have he := Option.some.inj (hd.symm.trans hc)
          have hid := skipToContentComment_identity_of_content_peek w d hd hnb
          rw [hid] at hc
          exact whitespace_stop hw hc
      · rename_i hh
        cases h; rw [hh] at hc; contradiction

lemma skip_not_white {s t : ScannerState} {c : Char} (h : skipToContent s=.ok t) (hc : t.peek?=some c) :
    isWhiteSpaceBool c=false := loop_not_white _ (Nat.le_refl _) h hc


/-- Both block and flow preprocessing stop at a nonblank byte whenever
they produce a character. The optional unwind cannot move the cursor. -/
lemma prep_not_blank {s p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) : isBlankBool c=false := by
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
            have he : d=c := (Prod.mk.inj (Option.some.inj (Except.ok.inj hp))).2
            subst c
            simp [isBlankBool,skip_not_white hw hd',skipToContent_peek_not_break _ _ _ hw hd']
      · split at hp
        · cases hp
        · split at hp
          · cases hp
          · rename_i d hd
            have hd' : w.peek?=some d := by
              simpa [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_peek,
                L4YAML.Proofs.ScanStrictCoupling.saveSimpleKey_peek] using hd
            have he : d=c := (Prod.mk.inj (Option.some.inj (Except.ok.inj hp))).2
            subst c
            simp [isBlankBool,skip_not_white hw hd',skipToContent_peek_not_break _ _ _ hw hd']

lemma prep_noncomment_stop {s p : ScannerState} {c : Char} {q : SurfPos}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hhash : c ≠ '#') : skipSep q=q := by
  have hp' := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hhead := (peek_eq_head_of_corr hc).symm.trans hp'
  obtain ⟨chars,col⟩ := q
  cases chars with
  | nil => simp at hhead
  | cons ch rest =>
    simp at hhead; subst ch
    have hb := prep_not_blank hp
    simp [isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool] at hb
    simp [skipSep,skip,hb,hhash]


end L4YAML.Tests.Guards.GrammarNativeLanding
