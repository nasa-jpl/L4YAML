module
public import L4YAML.Proofs.GrammarEquivalence.QuotedTabFold

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.ScalarCoupling
open L4YAML.Proofs.ScalarProduction (peek_some_sp peek_some_has_more foldQuotedNewlines_prod parseHexEscape_prod)
open L4YAML.Tests.Guards.DoubleQuotedWalk (fold_lt fold_ctors trailing_ctors chars_nil)
open L4YAML.Tests.Guards.QuotedMarkerWalk (escape_land_col dq_hex_run dq_short sq_short)
open L4YAML.Tests.Guards.GrammarQuoteFloor
open L4YAML.Tests.Guards.QuotedSentinel
open L4YAML.Proofs.EmitterScannability
open L4YAML.Proofs.PreprocessIndentStable (currentIndent_of_indents_eq)
open L4YAML.Tests.Guards.QuotedFloorWalk (dq_length sq_length drop_dq drop_sq span0_line dq_landing sq_landing)
open L4YAML.Tests.Guards.QuotedTabFold
namespace L4YAML.Tests.Guards.QuotedTabWalk
lemma advance_floor {n : Nat} {s : ScannerState} (h : s.currentIndent<(n:Int)) :
    s.advance.currentIndent<(n:Int) := by rw [currentIndent_of_indents_eq (advance_preserves_indents s)]; exact h
lemma fold_floor {n : Nat} {s t : ScannerState} {x : String} (h : s.currentIndent<(n:Int))
    (hf : foldQuotedNewlines s=.ok (x,t)) : t.currentIndent<(n:Int) := by
  rw [currentIndent_of_indents_eq (foldQuotedNewlines_preserves_indents s (x,t) hf)]; exact h
lemma escape_floor {n : Nat} {s t : ScannerState} {c : Char} (h : s.currentIndent<(n:Int))
    (he : processEscape s=.ok (c,t)) : t.currentIndent<(n:Int) := by
  rw [currentIndent_of_indents_eq (processEscape_preserves_indents s (c,t) he)]; exact h
lemma sq_loop (n fuel : Nat) : ∀ (sc : ScannerState) (sp z : SurfPos) (content : String)
    (startPos : YamlPos) (inFlow : Bool) (ci : Int) (ie : Nat) (e : ScanError),
    ScannerSurfCorr sc sp → sqSent sp=tail z → Span n sp z → sc.currentIndent<(n:Int) →
    collectSingleQuotedLoop sc content fuel startPos inFlow ci ie=.error e → e.ctorIdx=0 → False := by
  induction fuel with
  | zero => intro sc sp z content startPos inFlow ci ie e hc he hf hfloor h hk; simp [collectSingleQuotedLoop] at h; subst e; exact (Nat.ne_of_beq_eq_false rfl) hk
  | succ fuel ih =>
    intro sc sp z content startPos inFlow ci ie e hcorr hend hspan hfloor h hk
    unfold collectSingleQuotedLoop at h
    split at h
    · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
    · rename_i hpeek
      obtain ⟨rest,rfl⟩ := peek_some_sp hcorr hpeek
      have hc1 := advance_non_newline_corr sc _ rest hcorr (peek_some_has_more hpeek) (by decide) (by decide)
      dsimp only [] at h
      split at h
      · rename_i hpeek2
        obtain ⟨rest2,hrest⟩ := peek_some_sp hc1 hpeek2
        obtain rfl : rest='\''::rest2 := congrArg SurfPos.chars hrest
        have hc2 := L4YAML.Proofs.Acceptance.advance_corr hc1 (by decide) (by decide)
        apply ih _ _ z _ _ _ _ _ e hc2 ?_ ?_ (advance_floor (advance_floor hfloor)) h hk
        · exact hend
        · exact drop_sq hspan (span0_line (p:=['\'','\'']) rfl (by decide) rfl) hend
      · cases h
    · rename_i c hne_quote hpeek
      obtain ⟨rest,rfl⟩ := peek_some_sp hcorr hpeek
      have hq : c≠'\'' := by rintro rfl; exact hne_quote rfl
      split at h
      · rename_i hlb
        simp only [bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
        split at h
        · rename_i hfold
          obtain ⟨_,hgood⟩ := sq_fold_accept hcorr hspan hend hfloor hpeek hlb
          rw [hgood] at hfold; cases hfold
        · rename_i fold_result hfold
          obtain ⟨folded,s_fold⟩ := fold_result
          obtain ⟨_,_,sp3,hbr,hem,hpre,hc3⟩ := foldQuotedNewlines_prod sc _ c hcorr hpeek hlb hfold
          have hd := ((sqSent_ws.sbbreak hbr).trans ((sqSent_ws.gstar_slEmpty hem).trans
            (sqSent_ws.flowLinePrefix hpre))).symm.trans hend
          have hf := drop_sq hspan (fold_span hbr hem hpre) hd
          have hland := sq_landing hf hd hc3 hfold
          split at h
          · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
          · split at h
            · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
            · exact ih _ _ z _ _ _ _ _ _ hc3 hd hf (fold_floor hfloor hfold) h hk
      · rename_i hlb
        split at h
        · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
        · have hn1 : c≠'\n' := by rintro rfl; exact hlb (by decide)
          have hn2 : c≠'\r' := by rintro rfl; exact hlb (by decide)
          have hc1 := advance_non_newline_corr sc c rest hcorr (peek_some_has_more hpeek) hn1 hn2
          apply ih _ _ z _ _ _ _ _ e hc1 ?_ ?_ (advance_floor hfloor) h hk
          · cases rest <;> simpa [sqSent,tail,sqScan,hq,hn1,hn2] using hend
          · apply drop_sq hspan (span0_line (p:=[c]) rfl (by simp [hlb]) rfl)
            cases rest <;> simpa [sqSent,tail,sqScan,hq,hn1,hn2] using hend

lemma dq_loop (n fuel : Nat) : ∀ (sc : ScannerState) (sp z : SurfPos) (content : String)
    (startPos : YamlPos) (inFlow : Bool) (ci : Int) (ie pl : Nat) (e : ScanError),
    ScannerSurfCorr sc sp → dqSent sp=tail z → Span n sp z → sc.currentIndent<(n:Int) →
    collectDoubleQuotedLoop sc content fuel startPos inFlow ci ie pl=.error e → e.ctorIdx=0 → False := by
  induction fuel with
  | zero => intro sc sp z content startPos inFlow ci ie pl e hc he hf hfloor h hk; simp [collectDoubleQuotedLoop] at h; subst e; exact (Nat.ne_of_beq_eq_false rfl) hk
  | succ fuel ih =>
    intro sc sp z content startPos inFlow ci ie pl e hcorr hend hspan hfloor h hk
    unfold collectDoubleQuotedLoop at h
    split at h
    · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
    · cases h
    · rename_i hpeek
      obtain ⟨rest,rfl⟩ := peek_some_sp hcorr hpeek
      have hc1 := advance_non_newline_corr sc _ rest hcorr (peek_some_has_more hpeek) (by decide) (by decide)
      dsimp only [] at h
      split at h
      · rename_i c2 hpeek2
        obtain ⟨rest2,hr2⟩ := peek_some_sp hc1 hpeek2
        obtain rfl : rest=c2::rest2 := congrArg SurfPos.chars hr2
        split at h
        · rename_i hlb
          simp only [bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
          split at h
          · rename_i hfold
            have he1 : dqSent ⟨c2::rest2,sc.col+1⟩=tail z := by
              rcases L4YAML.Tests.Guards.QuotedSites.break_cases hlb with rfl|rfl <;> simpa [dqSent,tail,dqScan] using hend
            have hf1 := drop_dq hspan (span0_line (p:=['\\']) rfl (by decide) rfl) he1
            obtain ⟨_,hgood⟩ := dq_fold_accept hc1 hf1 he1 (advance_floor hfloor) hpeek2 hlb
            rw [hgood] at hfold; cases hfold
          · rename_i fold_result hfold
            obtain ⟨folded,s_fold⟩ := fold_result
            obtain ⟨_,_,sp3,hbr,hem,hpre,hc3⟩ := foldQuotedNewlines_prod sc.advance _ c2 hc1 hpeek2 hlb hfold
            have he1 : dqSent ⟨c2::rest2,sc.col+1⟩=tail z := by
              rcases L4YAML.Tests.Guards.QuotedSites.break_cases hlb with rfl|rfl <;> simpa [dqSent,tail,dqScan] using hend
            have hd := ((dqSent_ws.sbbreak hbr).trans ((dqSent_ws.gstar_slEmpty hem).trans
              (dqSent_ws.flowLinePrefix hpre))).symm.trans he1
            have hpre0 : Span 0 ⟨'\\'::c2::rest2,sc.col⟩ sp3 :=
              (span0_line (p:=['\\']) rfl (by decide) rfl).trans (fold_span hbr hem hpre)
            have hf := drop_dq hspan hpre0 hd
            have hland := dq_landing hf hd hc3 hfold
            split at h
            · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
            · split at h
              · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
              · exact ih _ _ _ _ _ _ _ _ _ _ hc3 hd hf (fold_floor (advance_floor hfloor) hfold) h hk
        · rename_i hlb
          simp only [bind,Except.bind] at h
          split at h
          · rename_i hproc; cases h
            have hno : e.ctorIdx≠0 := by
              unfold processEscape at hproc
              split at hproc
              · cases hproc; exact Nat.ne_of_beq_eq_false rfl
              · dsimp only [] at hproc
                split at hproc <;> try (first | (cases hproc; done) | (cases hproc; exact Nat.ne_of_beq_eq_false rfl))
                all_goals unfold parseHexEscape at hproc; dsimp only [] at hproc; split at hproc <;>
                  first | (cases hproc; exact Nat.ne_of_beq_eq_false rfl) | (split at hproc <;> cases hproc <;> exact Nat.ne_of_beq_eq_false rfl)
            exact hno hk
          · rename_i er hproc
            obtain ⟨ch,s2⟩ := er
            obtain ⟨ds,rest',rfl,hds,hc2⟩ := escape_land_col hc1 hpeek2 hproc
            have hn1 : c2≠'\n' := by rintro rfl; exact hlb (by decide)
            have hn2 : c2≠'\r' := by rintro rfl; exact hlb (by decide)
            have he2 : dqSent ⟨rest',sc.col+1+1+ds.length⟩=tail z := by
              simp only [dqSent,tail,List.cons_append,dqScan,hn1,hn2,false_or,ite_false] at hend
              rw [List.append_assoc,dq_hex_run ds hds] at hend
              exact hend
            have hf2 := drop_dq hspan (span0_line (p:='\\'::c2::ds) rfl (by
              simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true']
              refine ⟨rfl,?_,?_⟩
              · exact Bool.eq_false_iff.mpr hlb
              · rw [List.all_eq_true]; intro ch hc
                simp [L4YAML.Tests.Guards.GrammarBlockKeySource.hex_nb (hds ch hc)]) (by simp;omega)) he2
            exact ih _ _ _ _ _ _ _ _ _ _ hc2 he2 hf2 (escape_floor (advance_floor hfloor) hproc) h hk
      · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
    · rename_i c hne_dq hne_bs hpeek
      obtain ⟨rest,rfl⟩ := peek_some_sp hcorr hpeek
      have hq : c≠'"' := by rintro rfl; exact hne_dq rfl
      have hb : c≠'\\' := by rintro rfl; exact hne_bs rfl
      split at h
      · rename_i hlb
        simp only [bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
        split at h
        · rename_i hfold
          obtain ⟨_,hgood⟩ := dq_fold_accept hcorr hspan hend hfloor hpeek hlb
          rw [hgood] at hfold; cases hfold
        · rename_i fold_result hfold
          obtain ⟨folded,s_fold⟩ := fold_result
          obtain ⟨_,_,sp3,hbr,hem,hpre,hc3⟩ := foldQuotedNewlines_prod sc _ c hcorr hpeek hlb hfold
          have hd := ((dqSent_ws.sbbreak hbr).trans ((dqSent_ws.gstar_slEmpty hem).trans
            (dqSent_ws.flowLinePrefix hpre))).symm.trans hend
          have hf := drop_dq hspan (fold_span hbr hem hpre) hd
          have hland := dq_landing hf hd hc3 hfold
          split at h
          · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
          · split at h
            · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
            · exact ih _ _ _ _ _ _ _ _ _ _ hc3 hd hf (fold_floor hfloor hfold) h hk
      · rename_i hlb
        split at h
        · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
        · have hn1 : c≠'\n' := by rintro rfl; exact hlb (by decide)
          have hn2 : c≠'\r' := by rintro rfl; exact hlb (by decide)
          have hc1 := advance_non_newline_corr sc c rest hcorr (peek_some_has_more hpeek) hn1 hn2
          apply ih _ _ z _ _ _ _ _ _ e hc1 ?_ ?_ (advance_floor hfloor) h hk
          · cases rest <;> simpa [dqSent,tail,dqScan,hq,hb,hn1,hn2] using hend
          · apply drop_dq hspan (span0_line (p:=[c]) rfl (by simp [hlb]) rfl)
            cases rest <;> simpa [dqSent,tail,dqScan,hq,hb,hn1,hn2] using hend

lemma dq_dispatch {p : ScannerState} {q z : SurfPos} {e : ScanError} {n : Nat} {ctx : YamlContext}
    (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '"') (hg : SCDoubleQuoted n ctx q z)
    (hqn : n≤q.col) (hfloor : p.currentIndent < (n:Int)) (h : scanNextToken_dispatchContent p '"'=.error e) :
    e.ctorIdx≠0 := by
  intro hk
  obtain ⟨rest,rfl⟩ := peek_some_sp hq hpk
  have hc1 := advance_non_newline_corr p _ rest hq (peek_some_has_more hpk) (by decide) (by decide)
  have hend : dqSent ⟨rest,p.col+1⟩=tail z := (dq_end_sent hg).symm
  have hf := drop_dq (dq_span hg hqn) (span0_line (p:=['"']) rfl (by decide) rfl) hend
  cases hs : scanDoubleQuoted p with
  | ok s' => simp [scanNextToken_dispatchContent, hs, bind, Except.bind, pure, Except.pure] at h
  | error e' =>
    obtain rfl : e'=e := by simpa [scanNextToken_dispatchContent,hs,bind,Except.bind,pure,Except.pure] using h
    unfold scanDoubleQuoted at hs
    simp only [bind,Except.bind] at hs
    split at hs
    · rename_i hloop; cases hs
      exact dq_loop n _ _ _ _ _ _ _ _ _ _ _ hc1 hend hf (advance_floor hfloor) hloop hk
    · repeat' split at hs
      all_goals first | (cases hs; done) | (rename_i ht; cases hs; exact absurd (trailing_ctors ht) (by omega))

lemma sq_dispatch {p : ScannerState} {q z : SurfPos} {e : ScanError} {n : Nat} {ctx : YamlContext}
    (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '\'') (hg : SCSingleQuoted n ctx q z) (hn : NotQuote z)
    (hqn : n≤q.col) (hfloor : p.currentIndent < (n:Int)) (h : scanNextToken_dispatchContent p '\''=.error e) :
    e.ctorIdx≠0 := by
  intro hk
  obtain ⟨rest,rfl⟩ := peek_some_sp hq hpk
  have hc1 := advance_non_newline_corr p _ rest hq (peek_some_has_more hpk) (by decide) (by decide)
  have hend : sqSent ⟨rest,p.col+1⟩=tail z := (sq_end_sent hg hn).symm
  have hf := drop_sq (sq_span hg hqn) (span0_line (p:=['\'']) rfl (by decide) rfl) hend
  cases hs : scanSingleQuoted p with
  | ok s' => simp [scanNextToken_dispatchContent, hs, bind, Except.bind, pure, Except.pure] at h
  | error e' =>
    obtain rfl : e'=e := by simpa [scanNextToken_dispatchContent,hs,bind,Except.bind,pure,Except.pure] using h
    unfold scanSingleQuoted at hs
    simp only [bind,Except.bind] at hs
    split at hs
    · rename_i hloop; cases hs
      exact sq_loop n _ _ _ _ _ _ _ _ _ _ hc1 hend hf (advance_floor hfloor) hloop hk
    · repeat' split at hs
      all_goals first | (cases hs; done) | (rename_i ht; cases hs; exact absurd (trailing_ctors ht) (by omega))



end L4YAML.Tests.Guards.QuotedTabWalk
