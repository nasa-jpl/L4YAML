module
public import L4YAML.Proofs.Serialization.TraceOf.BlockScalarStop

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.ScalarCoupling
open L4YAML.Proofs.ScalarProduction
namespace L4YAML.Tests.Guards.BlockScalarSourceAccept

/-- The source stop's successful auto-detection is a receipt in both
directions. A refused native probe is incompatible with the source's
successful computation at the same floor. -/
lemma autoDetect_from_source (probe : ScannerState) (cs : List Char) (col w wl n fuel ie k : Nat)
    (hcorr : ScannerSurfCorr probe ⟨cs, col⟩)
    (h_fuel : fuel ≥ ie - probe.offset + 1) (h_ie : probe.inputEnd ≤ ie)
    (hsource : blockAutoIndent n cs col w=some k) :
    (autoDetectBlockScalarIndentLoop probe w wl n fuel ie).1=k ∧
    (autoDetectBlockScalarIndentLoop probe w wl n fuel ie).2.2.2=none := by
  induction fuel generalizing probe cs col w wl k with
  | zero => omega
  | succ fuel' ih =>
    have hs := skipSpaces_exact hcorr
    have hpk := peek_eq_head hs
    have hcol : (skipSpaces probe).col = col + (cs.takeWhile (· == ' ')).length := hs.col_eq.symm
    have ho := L4YAML.Proofs.ScannerCorrectness.skipSpaces_offset_ge probe
    have hie := skipSpaces_inputEnd probe
    simp only at hpk
    rw [blockAutoIndent_eq] at hsource
    unfold autoDetectBlockScalarIndentLoop
    dsimp only []
    rw [hpk,hcol]
    generalize hjd : (cs.takeWhile (· == ' ')).length = j at *
    cases hD : cs.dropWhile (· == ' ') with
    | nil =>
      rw [hD] at hsource
      simp only [List.head?_nil]
      simp only [Option.some.injEq] at hsource
      split <;> (constructor <;> first | omega | rfl)
    | cons c rest =>
      rw [hD] at hs hsource
      simp only [List.head?_cons]
      have hpeek : (skipSpaces probe).peek? = some c := by rw [peek_eq_head hs]; rfl
      have hmore := peek_some_has_more hpeek
      split
      · rename_i h; simp [h] at hsource
      · rename_i h
        simp only [h, Bool.false_eq_true, ↓reduceIte] at hsource
        split
        · rename_i hlb
          simp only [hlb, ↓reduceIte] at hsource
          have ho2 := consumeNewline_offset_advance _ c hpeek hlb
          have ho2a := ho2.1
          have he : (if col+j>w then col+j else w)=max w (col+j) := by split <;> omega
          rw [he]
          exact ih _ _ _ _ _ _ (consumeNewline_exact hs hlb) (by omega)
            (by rw [ho2.2,hie]; exact h_ie) hsource
        · rename_i hlb
          simp only [hlb,Bool.false_eq_true, ↓reduceIte] at hsource
          split
          · rename_i hw; simp [hw] at hsource
          · rename_i hw
            simp only [hw, ↓reduceIte,Option.some.injEq] at hsource
            exact ⟨hsource,rfl⟩

lemma block_stop_tab_false {sc : ScannerState} {sp : SurfPos}
    (hc : ScannerSurfCorr sc sp) (h : BlockScalarStopAt sp) :
    blockScalarTabStop sc=false := by
  obtain ⟨cs,col⟩ := sp
  have hs := skipSpaces_exact hc
  have hp := peek_eq_head hs
  unfold blockScalarTabStop
  rw [hp]
  unfold BlockScalarStopAt at h
  cases hd : cs.dropWhile (· == ' ') with
  | nil => rfl
  | cons c rest =>
    simp [hd] at h
    simp [hd,h.1]

def sourceIndent (p : ScannerState) (cs : List Char) (col : Nat) (off : Option Nat) : Option Nat :=
  match off with
  | some d => some (max 0 (p.currentIndent+(d:Int))).toNat
  | none => blockAutoIndent (max 0 (p.currentIndent+1)).toNat cs col 0

/-- The complete actual block scalar body succeeds when the exact original
stop succeeds, including the tab guard after the final consumed line. -/
lemma scalar_body_from_source (sc_orig sc_nl : ScannerState) (cs : List Char) (col : Nat)
    (chomp : ChompStyle) (off : Option Nat) (isLiteral : Bool) (startPos : YamlPos)
    (hcorr : ScannerSurfCorr sc_nl ⟨cs,col⟩) (h_ie : sc_nl.inputEnd≤sc_orig.inputEnd)
    (h : ∃ k, sourceIndent sc_orig cs col off=some k ∧
        BlockScalarStopAt (blockLoopStop k cs col)) :
    ∃ t, scanBlockScalarBody sc_orig sc_nl chomp off isLiteral startPos=.ok t := by
  obtain ⟨k,hk,hstop⟩ := h
  have hc := collectBlockScalarLoop_exact sc_nl cs col "" _ k sc_orig.inputEnd hcorr (Nat.le_refl _) h_ie
  have htab := block_stop_tab_false hc hstop
  unfold scanBlockScalarBody
  unfold sourceIndent at hk
  cases off with
  | some d =>
    simp only [Option.some.injEq] at hk
    rw [←hk] at htab
    simp [htab]
  | none =>
    have ha := autoDetect_from_source sc_nl cs col 0 0 (max 0 (sc_orig.currentIndent+1)).toNat
      (sc_orig.inputEnd-sc_nl.offset+1) sc_orig.inputEnd k hcorr (Nat.le_refl _) h_ie hk
    have haut : autoDetectBlockScalarIndent sc_nl (max 0 (sc_orig.currentIndent+1)).toNat sc_orig.inputEnd=(k,none) := by
      unfold autoDetectBlockScalarIndent
      exact Prod.ext ha.1 ha.2
    simp [haut,htab]

lemma block_scalar_accept {p : ScannerState} {q z : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr p q) (hchar : c='|' ∨ c='>') (hpeek : p.peek?=some c)
    (hlo : -1≤p.currentIndent)
    (hstop : blockScalarStop (max 0 (p.currentIndent+1)).toNat q=some z)
    (hheader : ∃ t, scanBlockScalarConsumeNewline
      (scanBlockScalarSkipComment (skipWhitespace (parseBlockHeaderLoop p.advance .clip none 2).2.2))=.ok t) :
    ∃ t, scanBlockScalar p=.ok t := by
  obtain ⟨cs,col⟩ := q
  have hpk := peek_eq_head hcorr
  cases cs with
  | nil => simp [blockScalarStop] at hstop
  | cons c0 rest =>
    have hadv : ScannerSurfCorr p.advance ⟨rest,col+1⟩ := adv_corr hcorr (by
      rw [hpeek] at hpk
      have he : c=c0 := Option.some.inj hpk
      subst c0
      rcases hchar with rfl|rfl <;> decide)
    obtain ⟨sp_hdr,hprod_hdr,hcorr_hdr⟩ := parseBlockHeaderLoop_prod p.advance _ hadv 2
    obtain ⟨sp_ws,hprod_ws,hcorr_ws⟩ :=
      skipWhitespace_corr (parseBlockHeaderLoop p.advance .clip none 2).2.2 sp_hdr hcorr_hdr
    obtain ⟨sp_cmt,hprod_cmt,hcorr_cmt⟩ := scanBlockScalarSkipComment_prod _ sp_ws hcorr_ws
    have hdig := headerDigit_exact 2 p.advance .clip none rest (col+1) hadv
    obtain ⟨s_nl,hcn⟩ := hheader
    have hnl := consumeHeaderNewline_exact hcorr_cmt hcn
    rw [←afterLine_comment hprod_cmt,←afterLine_white hprod_ws,←afterLine_header hprod_hdr] at hnl
    simp only [blockScalarStop] at hstop
    generalize hline : afterLine ⟨rest,col+1⟩=s1 at hnl hstop
    obtain ⟨cs1,col1⟩ := s1
    have hdig' : (parseBlockHeaderLoop p.advance .clip none 2).2.1=blockHeaderDigit false none 2 rest := by simpa using hdig
    have hbody : ∃ k, sourceIndent p cs1 col1 (parseBlockHeaderLoop p.advance .clip none 2).2.1=some k ∧
        BlockScalarStopAt (blockLoopStop k cs1 col1) := by
      unfold sourceIndent
      rw [hdig']
      cases hd : blockHeaderDigit false none 2 rest with
      | none =>
        rw [hd] at hstop
        cases ha : blockAutoIndent (max 0 (p.currentIndent+1)).toNat cs1 col1 0 with
        | none => simp [ha] at hstop
        | some k =>
          simp only [ha,Option.bind_some] at hstop
          split at hstop
          · exact ⟨k,rfl,by assumption⟩
          · cases hstop
      | some d =>
        rw [hd] at hstop
        simp only [Option.bind_some] at hstop
        have hpos := blockHeaderDigit_pos 2 false none rest (fun _ h => by cases h) hd
        have he : (max 0 (p.currentIndent+1)).toNat+d-1=(max 0 (p.currentIndent+(d:Int))).toNat := by omega
        rw [he] at hstop
        split at hstop
        · exact ⟨_,rfl,by assumption⟩
        · cases hstop
    obtain ⟨t,ht⟩ := scalar_body_from_source p s_nl cs1 col1 (parseBlockHeaderLoop p.advance .clip none 2).1 (parseBlockHeaderLoop p.advance .clip none 2).2.1 (p.peek? == some '|') p.currentPos hnl (scanBlockScalar_afterNewline_inputEnd hcn) hbody
    exact ⟨t,by unfold scanBlockScalar; dsimp only []; rw [hcn]; exact ht⟩

end L4YAML.Tests.Guards.BlockScalarSourceAccept
