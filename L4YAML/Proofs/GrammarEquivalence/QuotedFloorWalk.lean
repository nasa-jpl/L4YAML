module
public import L4YAML.Proofs.GrammarEquivalence.QuotedSentinel

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.ScalarCoupling
open L4YAML.Proofs.ScalarProduction (peek_some_sp peek_some_has_more foldQuotedNewlines_prod parseHexEscape_prod)
open L4YAML.Tests.Guards.DoubleQuotedWalk (fold_lt fold_ctors trailing_ctors chars_nil)
open L4YAML.Tests.Guards.QuotedMarkerWalk (escape_land_col dq_hex_run dq_short sq_short)
open L4YAML.Tests.Guards.GrammarQuoteFloor
open L4YAML.Tests.Guards.QuotedSentinel
namespace L4YAML.Tests.Guards.QuotedFloorWalk

lemma dq_length {b z : SurfPos} (h : dqSent b=tail z) : z.chars.length<b.chars.length := by
  have hl := dq_short (b.chars++['x']) b.col (by simp)
  change (dqSent b).chars.length < (b.chars++['x']).length at hl
  rw [h] at hl; simp [tail] at hl; omega
lemma sq_length {b z : SurfPos} (h : sqSent b=tail z) : z.chars.length<b.chars.length := by
  have hl := sq_short (b.chars++['x']) b.col (by simp)
  change (sqSent b).chars.length < (b.chars++['x']).length at hl
  rw [h] at hl; simp [tail] at hl; omega
lemma drop_dq {n : Nat} {a b z : SurfPos} (h : Span n a z) (hp : Span 0 a b)
    (hd : dqSent b=tail z) : Span n b z := h.drop hp (by have := dq_length hd;omega)
lemma drop_sq {n : Nat} {a b z : SurfPos} (h : Span n a z) (hp : Span 0 a b)
    (hd : sqSent b=tail z) : Span n b z := h.drop hp (by have := sq_length hd;omega)
lemma span0_line {a b : SurfPos} {p : List Char} (he : a.chars=p++b.chars)
    (hn : p.all (fun ch => !isLineBreakBool ch)=true) (hc : b.col=a.col+p.length) : Span 0 a b :=
  of_line ⟨p,he,hn,hc⟩ (by omega)
lemma landing {n : Nat} {b z : SurfPos} {s s' : ScannerState} {x : String}
    (hf : Span n b z) (hl : z.chars.length<b.chars.length)
    (hc : ScannerSurfCorr s' b) (hs : foldQuotedNewlines s=.ok (x,s')) : n≤s'.col := by
  cases hh : b.chars with
  | nil => simp [hh] at hl
  | cons c cs =>
    have hpk := peek_eq_head hc
    rw [hh] at hpk
    have hnon := foldQuotedNewlines_landing hs c hpk
    rw [←hc.col_eq]
    exact hf.head_floor hl (by simp [hh]) hnon.1 hnon.2
lemma dq_landing {n : Nat} {b z : SurfPos} {s s' : ScannerState} {x : String}
    (hf : Span n b z) (hd : dqSent b=tail z)
    (hc : ScannerSurfCorr s' b) (hs : foldQuotedNewlines s=.ok (x,s')) : n≤s'.col :=
  landing hf (dq_length hd) hc hs
lemma sq_landing {n : Nat} {b z : SurfPos} {s s' : ScannerState} {x : String}
    (hf : Span n b z) (hd : sqSent b=tail z)
    (hc : ScannerSurfCorr s' b) (hs : foldQuotedNewlines s=.ok (x,s')) : n≤s'.col :=
  landing hf (sq_length hd) hc hs
lemma sq_loop (n fuel : Nat) : ∀ (sc : ScannerState) (sp z : SurfPos) (content : String)
    (startPos : YamlPos) (inFlow : Bool) (ci : Int) (ie : Nat) (e : ScanError),
    ScannerSurfCorr sc sp → sqSent sp=tail z → Span n sp z → ci<(n:Int) →
    collectSingleQuotedLoop sc content fuel startPos inFlow ci ie=.error e → e.ctorIdx=20 → False := by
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
        apply ih _ _ z _ _ _ _ _ e hc2 ?_ ?_ hfloor h hk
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
        · rename_i hfold; cases h; exact absurd (fold_ctors hfold) (by omega)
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
            · rename_i hh; change (s_fold.col:Int)≤ci at hh; omega
            · exact ih _ _ z _ _ _ _ _ _ hc3 hd hf hfloor h hk
      · rename_i hlb
        split at h
        · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
        · have hn1 : c≠'\n' := by rintro rfl; exact hlb (by decide)
          have hn2 : c≠'\r' := by rintro rfl; exact hlb (by decide)
          have hc1 := advance_non_newline_corr sc c rest hcorr (peek_some_has_more hpeek) hn1 hn2
          apply ih _ _ z _ _ _ _ _ e hc1 ?_ ?_ hfloor h hk
          · cases rest <;> simpa [sqSent,tail,sqScan,hq,hn1,hn2] using hend
          · apply drop_sq hspan (span0_line (p:=[c]) rfl (by simp [hlb]) rfl)
            cases rest <;> simpa [sqSent,tail,sqScan,hq,hn1,hn2] using hend

lemma dq_loop (n fuel : Nat) : ∀ (sc : ScannerState) (sp z : SurfPos) (content : String)
    (startPos : YamlPos) (inFlow : Bool) (ci : Int) (ie pl : Nat) (e : ScanError),
    ScannerSurfCorr sc sp → dqSent sp=tail z → Span n sp z → ci<(n:Int) →
    collectDoubleQuotedLoop sc content fuel startPos inFlow ci ie pl=.error e → e.ctorIdx=20 → False := by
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
          · rename_i hfold; cases h; exact absurd (fold_ctors hfold) (by omega)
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
              · rename_i hh; change (s_fold.col:Int)≤ci at hh; omega
              · exact ih _ _ _ _ _ _ _ _ _ _ hc3 hd hf hfloor h hk
        · rename_i hlb
          simp only [bind,Except.bind] at h
          split at h
          · rename_i hproc; cases h
            have hno : e.ctorIdx≠20 := by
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
            exact ih _ _ _ _ _ _ _ _ _ _ hc2 he2 hf2 hfloor h hk
      · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
    · rename_i c hne_dq hne_bs hpeek
      obtain ⟨rest,rfl⟩ := peek_some_sp hcorr hpeek
      have hq : c≠'"' := by rintro rfl; exact hne_dq rfl
      have hb : c≠'\\' := by rintro rfl; exact hne_bs rfl
      split at h
      · rename_i hlb
        simp only [bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
        split at h
        · rename_i hfold; cases h; exact absurd (fold_ctors hfold) (by omega)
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
            · rename_i hh; change (s_fold.col:Int)≤ci at hh; omega
            · exact ih _ _ _ _ _ _ _ _ _ _ hc3 hd hf hfloor h hk
      · rename_i hlb
        split at h
        · cases h; exact (Nat.ne_of_beq_eq_false rfl) hk
        · have hn1 : c≠'\n' := by rintro rfl; exact hlb (by decide)
          have hn2 : c≠'\r' := by rintro rfl; exact hlb (by decide)
          have hc1 := advance_non_newline_corr sc c rest hcorr (peek_some_has_more hpeek) hn1 hn2
          apply ih _ _ z _ _ _ _ _ _ e hc1 ?_ ?_ hfloor h hk
          · cases rest <;> simpa [dqSent,tail,dqScan,hq,hb,hn1,hn2] using hend
          · apply drop_dq hspan (span0_line (p:=[c]) rfl (by simp [hlb]) rfl)
            cases rest <;> simpa [dqSent,tail,dqScan,hq,hb,hn1,hn2] using hend

lemma dq_dispatch {p : ScannerState} {q z : SurfPos} {e : ScanError} {n : Nat} {ctx : YamlContext}
    (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '"') (hg : SCDoubleQuoted n ctx q z)
    (hqn : n≤q.col) (hfloor : p.currentIndent < (n:Int)) (h : scanNextToken_dispatchContent p '"'=.error e) :
    e.ctorIdx≠20 := by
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
      exact dq_loop n _ _ _ _ _ _ _ _ _ _ _ hc1 hend hf hfloor hloop hk
    · repeat' split at hs
      all_goals first | (cases hs; done) | (rename_i ht; cases hs; exact absurd (trailing_ctors ht) (by omega))

lemma sq_dispatch {p : ScannerState} {q z : SurfPos} {e : ScanError} {n : Nat} {ctx : YamlContext}
    (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '\'') (hg : SCSingleQuoted n ctx q z) (hn : NotQuote z)
    (hqn : n≤q.col) (hfloor : p.currentIndent < (n:Int)) (h : scanNextToken_dispatchContent p '\''=.error e) :
    e.ctorIdx≠20 := by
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
      exact sq_loop n _ _ _ _ _ _ _ _ _ _ hc1 hend hf hfloor hloop hk
    · repeat' split at hs
      all_goals first | (cases hs; done) | (rename_i ht; cases hs; exact absurd (trailing_ctors ht) (by omega))


end L4YAML.Tests.Guards.QuotedFloorWalk
