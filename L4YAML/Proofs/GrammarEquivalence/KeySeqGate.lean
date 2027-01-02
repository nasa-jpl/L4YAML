module
public import L4YAML.Proofs.GrammarEquivalence.KeyDemandFrontier

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Tests.Guards.KeyDemandFrontier
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute
namespace L4YAML.Tests.Guards.KeySeqGate

/-- A key kept at the top sequence's column cannot be completed by a block
colon, independent of the original producer, including arbitrary flow closes. -/
lemma inherited_colon_no_seq_column {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) (hd : InheritedColon s)
    {top : IndentEntry} (hb : s.indents.back? = some top) (hs : top.isSequence = true)
    (hcol : top.column = (s.simpleKey.pos.col : Int)) : False := by
  obtain ⟨p,t,hp,hi,hpos,hposs,hex⟩ := hd
  have hr := inherited_colon_right path h0 hp hi hpos
  have hkeep := (preprocess_indents_or_underIndent (h_nb := notBoundary_of_col0 (hi.not_boundary hp)) hp).resolve_right (by omega)
  have hNf : p.inFlow = false := by unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hp,h0]; rfl
  have hKey : p.simpleKey = s.simpleKey := by
    rcases preprocess_some_savedKey_shape hp with h | h
    · exact (hpos (by rw [h.2]; rfl)).elim
    · exact h
  have hKept : KeyKept p := by
    intro l hl
    by_cases h : l = p.line
    · exact .inl h
    · exact .inr ⟨hpos,fun hk => hex ⟨l,hl,h,hk⟩⟩
  have hPoss : p.simpleKey.possible = true := by simpa using hposs
  have hline := colon_key_line hi hNf hPoss hKept
  have hBack : p.indents.back? = some top := by rw [hkeep]; exact hb
  have hcolP : top.column = (p.simpleKey.pos.col : Int) := by rwa [hKey]
  have hmain : ∀ q : ScannerState, q.simpleKey = p.simpleKey → q.line = p.line →
      q.explicitKeyLine = p.explicitKeyLine → q.inFlow = false → q.offset = p.offset →
      q.indents = p.indents → scanNextToken_dispatchBlockIndicators q ':' = .ok (some t) → False := by
    intro q hk hl he hf ho hind hdisp
    have h := dispatchBlock_colon_scanValue hdisp
    have hid : scanValueClearKey q = q :=
      KeyKept.clearKey (fun l h => by rw [hk,hl,ho]; exact hKept l (by rwa [← he]))
    unfold scanValue at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i u hval
      rw [hid] at hval
      exact scanValueValidate_not_ok_of_seqCol hf (by rwa [hk]) (by rwa [hk,hl])
        (by rwa [hind]) hs (by rwa [hk]) u hval
  exact hmain _ (by split <;> rfl) (by split <;> rfl) (by split <;> rfl)
    (by unfold ScannerState.inFlow at hNf ⊢; split <;> exact hNf) (by split <;> rfl)
    (by split <;> rfl) hi.2


open L4YAML.Proofs.IndentStackCover (FrameLevel) in
/-- At or to the left of the current level, a demanded key must stand at
a mapping column (possibly with its sequence overlay). This eliminates the
shared off-map/off-sequence at-or-left residual for content and flow opens. -/
lemma demanded_landing_map_or_seq {input : String} {p t : ScannerState}
    (path : ScanPrefix input t) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (hi : t.indents = p.indents) (hk : t.simpleKey.pos = p.simpleKey.pos)
    (hPoss : p.simpleKey.possible = true) (hpLine : p.simpleKey.pos.line = p.line)
    (hcf : L4YAML.Proofs.ColFloor.ColFloor p)
    (hleft : (p.col : Int) ≤ p.currentIndent) :
    (∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∨ SeqTop p := by
  obtain ⟨_,hp,hl⟩ := inherited_colon_same_line path h0 hd
  have hbehind := hcf.key hPoss
  unfold L4YAML.Proofs.ColFloor.Behind at hbehind
  have hc := ((bundle_of_prefix path).lkt.1 hp hl).1
  change (match t.indents.back? with | some e => e.column | none => -1) ≤ _ at hc
  rw [hi,hk] at hc
  change p.currentIndent ≤ _ at hc
  have hcol : p.simpleKey.pos.col = p.col := by omega
  have hci : p.currentIndent = (p.col : Int) := by omega
  have hbase := (bundle_of_prefix path).base.of_indents_eq hi.symm
  have hsz : 1 < p.indents.size := by
    apply Classical.byContradiction
    intro hn
    have h := hbase.currentIndent_of_size_le_one (by omega)
    omega
  cases hb : p.indents.back? with
  | none =>
    unfold ScannerState.currentIndent at hci
    rw [hb] at hci
    simp at hci
  | some top =>
    have hctop : top.column = (p.col : Int) := by
      unfold ScannerState.currentIndent at hci
      rwa [hb] at hci
    have hnt : top.isSequence = false := by
      cases h : top.isSequence with
      | false => rfl
      | true =>
        exfalso
        apply inherited_colon_no_seq_column path h0 hd (by rw [hi]; exact hb) h
        rw [hk,hcol]; exact hctop
    obtain ⟨ks,hks⟩ := levelsOf_top hsz hb
    unfold frameOf at hks
    have he : FrameLevel.ofEntry top = FrameLevel.map p.col := by
      unfold FrameLevel.ofEntry
      simp [hnt,hctop]
    rw [he,hnt,hctop] at hks
    simp at hks
    split at hks
    · exact .inr ⟨ks,by simpa using hks⟩
    · exact .inl ⟨ks,by simpa using hks⟩


/-- The original content producer's stack and saved position are conserved,
also for a property or an alias. -/
lemma content_demand_left_map_or_seq {input : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (ht : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (hle : (p.col : Int) ≤ p.currentIndent) :
    (∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∨ SeqTop p := by
  obtain ⟨hpipe,hgt,_,hl,hPoss,_,_⟩ := content_demand_same_line path ht hp hc h0 hd
  have hi : t.indents = p.indents := by
    rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hc.2.2]
    split <;> rfl
  have hdisp : scanNextToken_dispatchContent (adOf p) c = .ok t := hc.2.2
  have hk : t.simpleKey.pos = p.simpleKey.pos := by
    by_cases hAmp : c = '&'
    · subst c
      have hK := (dispatchContent_anchor_simpleKey hdisp).1
      unfold adOf at hK
      split at hK <;> exact congrArg SimpleKeyState.pos hK
    by_cases hBang : c = '!'
    · subst c
      have hK := (dispatchContent_tag_simpleKey hdisp).1
      unfold adOf at hK
      split at hK <;> exact congrArg SimpleKeyState.pos hK
    have hK := (dispatchContent_value_key_facts hdisp hAmp hBang hpipe hgt).1
    unfold adOf at hK
    split at hK <;> exact hK.2.2
  exact demanded_landing_map_or_seq (path.step ht) h0 hd hi hk hPoss hl
    (L4YAML.Proofs.ColFloor.preprocess_colfloor hp (bundle_of_prefix path).cf (bundle_of_prefix path).base) hle


/-- Both actual residual variants reduce to these three alternatives.
The at-or-left off-map/off-sequence class is impossible. -/
def KeyRouteReduced (sp : SurfPos) (s p : ScannerState) : Prop :=
  ((∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∧ KeyWhiteRun s p) ∨
  (SeqTop p ∧ KeyWhiteRun s p) ∨
  ((¬ ∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∧ ¬ SeqTop p ∧
    (OpenFinished sp s ∨
      (∃ sp_scan, ScannerSurfCorr s sp_scan ∧ sp_scan.col = 0 ∧ s.allowDirectives = false) ∨
      (KeyWhiteRun s p ∧ CompactGuard s p)))

lemma route_reduced {sp : SurfPos} {s p : ScannerState} (h : KeyRouteRest sp s p)
    (hm : (p.col : Int) ≤ p.currentIndent →
      (∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∨ SeqTop p) : KeyRouteReduced sp s p := by
  unfold KeyRouteRest at h
  unfold KeyRouteReduced
  rcases h with h | h | ⟨hn,hs,hfin | hline | hw | hle⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨hn,hs,.inl hfin⟩)
  · exact .inr (.inr ⟨hn,hs,.inr (.inl hline)⟩)
  · exact .inr (.inr ⟨hn,hs,.inr (.inr hw)⟩)
  · exact ((hm hle).elim hn hs).elim

lemma content_demand_route_reduced {input : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (ht : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (ho : KeyOwed ⟨input.toList,0⟩ s p t c) :
    KeyRouteReduced ⟨input.toList,0⟩ s p :=
  route_reduced (key_owed_route_rest path ht hp hc h0 hd ho)
    (content_demand_left_map_or_seq path ht hp hc h0 hd)


end L4YAML.Tests.Guards.KeySeqGate
