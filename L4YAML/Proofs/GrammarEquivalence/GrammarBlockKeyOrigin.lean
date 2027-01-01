module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockPlainOwnedReplay
public import L4YAML.Proofs.GrammarEquivalence.GrammarKeyLineWitness

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarBlockKeyOrigin

/-- A block key requires all three native coordinates, not the flow
ledger's line alone. Do not assume no explicit key is open: a block
implicit mapping may be the node behind an earlier `?`. -/
structure Origin (i : String) (k : SimpleKeyState) (key : SurfPos) : Prop where
  possible : k.possible=true
  line : KeyAt i k key
  offset : CharsFromOffset i k.pos.offset key.chars
  column : k.pos.col=key.col
  sourcePrefix : ∃ pre, i.toList=pre++key.chars ∧
    listByteSize pre=k.pos.offset ∧ ColAt k.pos.col pre

abbrev Active (s : ScannerState) (key : SurfPos) := Origin s.input s.simpleKey key
def Held (s : ScannerState) (key : SurfPos) : Prop := Active s key ∧ s.simpleKeyAllowed=false

lemma origin_transport {i j : String} {k k' : SimpleKeyState} {key : SurfPos}
    (h : Origin i k key) (hi : j=i) (hp : k'.possible=k.possible) (hpos : k'.pos=k.pos) :
    Origin j k' key := by
  subst j
  refine ⟨hp.trans h.possible,?_,?_,?_,?_⟩
  · obtain ⟨pre,hpre,hline,hcr⟩ := h.line
    exact ⟨pre,hpre,by rwa [hpos],hcr⟩
  · rw [hpos]; exact h.offset
  · rw [hpos]; exact h.column
  · rw [hpos]; exact h.sourcePrefix

lemma origin_at_cursor {p : ScannerState} {key : SurfPos}
    (hc : ScannerSurfCorr p key) (hpos : p.simpleKey.pos=p.currentPos)
    (hposs : p.simpleKey.possible=true) : Active p key := by
  obtain ⟨pre,hpre,hbytes⟩ := hc.input_prefix
  have h := hc.line_col pre hpre
  refine ⟨hposs,⟨pre,hpre,?_,h.2.2.2.2.1⟩,?_,?_,?_⟩
  · rw [hpos]; exact h.2.2.2.1.symm
  · rw [hpos]; exact hc.chars_from
  · rw [hpos]; exact hc.col_eq.symm
  · exact ⟨pre,hpre,by simpa [hpos,ScannerState.currentPos] using hbytes,by simpa [hpos,ScannerState.currentPos] using h.2.2.2.2.2⟩

lemma fresh_block_origin {s p : ScannerState} {key : SurfPos} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p key)
    (hf : p.inFlow=false) (ha : s.simpleKeyAllowed=true) : Active p key := by
  obtain ⟨hpossible,hpos⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_saved_key_fresh ha hf hp
  exact origin_at_cursor hc hpos hpossible

/-- When native preparation crosses a new line the block reservation is
fresh even when the preceding completed node had the key flag down. -/
lemma new_line_origin {s p : ScannerState} {key : SurfPos} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p key)
    (hf : p.inFlow=false) (hl : p.line≠s.line) : Active p key := by
  obtain ⟨u,k,hskip,hp',hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
  have hlu : u.line=k.line := by
    rcases hu with rfl|rfl
    · rfl
    · exact unwindIndents_preserves_line _ _
  have hpl : p.line=u.line := by
    rw [hp',L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  have hk : k.line≠s.line := by intro h; exact hl (hpl.trans (hlu.trans h))
  have hka := L4YAML.Proofs.StaleCursorFloor.skipToContent_allowed_of_line_ne hskip (by unfold ScannerState.inFlow at *; rwa [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp] at hf) hk
  have hua : u.simpleKeyAllowed=true := by
    rcases hu with rfl|rfl
    · exact hka
    · show (unwindIndents k k.col).simpleKeyAllowed=true
      rw [L4YAML.Proofs.EntryBoundaryLayout.unwindIndents_preserves_simpleKeyAllowed]
      exact hka
  have huf : u.inFlow=false := by
    rw [←L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_inFlow u,
      ←L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_inFlow,←hp']
    exact hf
  have hsave : p.simpleKey.possible=true ∧ p.simpleKey.pos=p.currentPos := by
    rw [hp',L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
      L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_currentPos]
    unfold saveSimpleKey
    simp [huf,hua,ScannerState.currentPos,ScannerState.emit]
  exact origin_at_cursor hc hsave.2 hsave.1

lemma held_block_prepare {s p : ScannerState} {key : SurfPos} {c : Char}
    (h : Held s key) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hl : p.line=s.line) : Active p key := by
  have hk := (preprocess_of_line_eq hp hl).2 h.2
  exact origin_transport h.1 (L4YAML.Proofs.TabIndentBridge.preprocess_input hp)
    (congrArg SimpleKeyState.possible hk) (congrArg SimpleKeyState.pos hk)

/-- Every actual key-compatible content arm keeps the full original saved
position. This includes properties, aliases, ordinary/plain and quoted keys. -/
lemma key_content {p t : ScannerState} {key q : SurfPos} {c : Char}
    (h : Active p key) (hc : ScannerSurfCorr p q)
    (hd : scanNextToken_dispatchContent p c=.ok t)
    (hpipe : c≠'|') (hfold : c≠'>') : Held t key := by
  have hi := dispatchContent_input hc hd
  by_cases ha : c='&'
  · subst c
    obtain ⟨hk,hal⟩ := dispatchContent_anchor_simpleKey hd
    exact ⟨origin_transport h hi (congrArg SimpleKeyState.possible hk) (congrArg SimpleKeyState.pos hk),hal⟩
  by_cases ht : c='!'
  · subst c
    obtain ⟨hk,hal⟩ := dispatchContent_tag_simpleKey hd
    exact ⟨origin_transport h hi (congrArg SimpleKeyState.possible hk) (congrArg SimpleKeyState.pos hk),hal⟩
  obtain ⟨⟨hposs,_,hpos⟩,hal⟩ := dispatchContent_value_key_facts hd ha ht hpipe hfold
  exact ⟨origin_transport h hi hposs hpos,hal⟩

/-- An exact retained key origin and the original single-line span yield
both the actual column and strict offset relation used by the colon grant. -/
lemma colon_from_origin {i : String} {s p t : ScannerState} {key q r : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hs : scanNextToken s=.ok (some t)) (hcorr : ScannerSurfCorr p q)
    (hz : p.flowLevel=0) (hl : GLit ':' q r) (hd : scanValue (adOf p)=.ok t)
    (ho : Active p key) (hkeycol : key.col≤q.col)
    (hspan : q.chars.length<key.chars.length) (hline : KeyOneLine key q) :
    NativeWarrant i t (.implicitValue key q) := by
  have hline' := keyLine_of_oneLine ho.line hcorr (Nat.le_of_lt hspan) hline
  have hbehind : p.simpleKey.pos.offset≠p.offset := by
    intro he
    have hch := ho.offset
    rw [he] at hch
    have hsame := CharsFromOffset_unique hch hcorr.chars_from
    rw [hsame] at hspan
    omega
  exact implicit_colon_grant path hp hs hcorr hz hl hd hkeycol ho.possible hline' hbehind ho.column

/-- A block reservation suspended underneath an original flow collection
retains all three coordinates at its exact native stack slot. -/
def Parked (s : ScannerState) (j : Nat) (key : SurfPos) : Prop :=
  ∃ k, s.simpleKeyStack[j]?=some k ∧ Origin s.input k key

lemma park_transport {s t : ScannerState} {j : Nat} {key : SurfPos}
    (h : Parked s j key) (hi : t.input=s.input)
    (hk : t.simpleKeyStack[j]?=s.simpleKeyStack[j]?) : Parked t j key := by
  obtain ⟨k,hk',ho⟩ := h
  exact ⟨k,hk.trans hk',hi.symm ▸ ho⟩

lemma parked_index {s : ScannerState} {j : Nat} {key : SurfPos} (h : Parked s j key) :
    j<s.simpleKeyStack.size := by
  obtain ⟨k,hk,_⟩ := h
  by_cases hn : j<s.simpleKeyStack.size
  · exact hn
  · have he := Array.getElem?_eq_none (xs:=s.simpleKeyStack) (i:=j) (by omega)
    rw [he] at hk; cases hk

lemma parked_prepare {s p : ScannerState} {j : Nat} {key : SurfPos} {c : Char}
    (h : Parked s j key) (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    Parked p j key :=
  park_transport h (L4YAML.Proofs.TabIndentBridge.preprocess_input hp)
    (by rw [preprocess_preserves_simpleKeyStack _ _ _ hp])


lemma park_new_seq {s : ScannerState} {key : SurfPos} (h : Active s key) :
    Parked (scanFlowSequenceStart s) s.simpleKeyStack.size key := by
  exact ⟨s.simpleKey,by rw [scanFlowSequenceStart_stack_pushed]; simp,
    by rw [show (scanFlowSequenceStart s).input=s.input by simp [scanFlowSequenceStart,advance_input,ScannerState.emit]]; exact h⟩

lemma park_new_map {s : ScannerState} {key : SurfPos} (h : Active s key) :
    Parked (scanFlowMappingStart s) s.simpleKeyStack.size key := by
  exact ⟨s.simpleKey,by rw [scanFlowMappingStart_stack_pushed]; simp,
    by rw [show (scanFlowMappingStart s).input=s.input by simp [scanFlowMappingStart,advance_input,ScannerState.emit]]; exact h⟩





lemma park_restore_seq {s : ScannerState} {key : SurfPos}
    (h : Parked s (s.simpleKeyStack.size-1) key) :
    Held (scanFlowSequenceEnd s) key := by
  obtain ⟨k,hk,ho⟩ := h
  have he : (scanFlowSequenceEnd s).simpleKey=k := by
    rw [scanFlowSequenceEnd_simpleKey_restored,Array.back?_eq_getElem?,hk]; rfl
  exact ⟨by unfold Active; rw [he,show (scanFlowSequenceEnd s).input=s.input by simp [scanFlowSequenceEnd,advance_input,ScannerState.emit]]; exact ho,rfl⟩

lemma park_restore_map {s : ScannerState} {key : SurfPos}
    (h : Parked s (s.simpleKeyStack.size-1) key) :
    Held (scanFlowMappingEnd s) key := by
  obtain ⟨k,hk,ho⟩ := h
  have he : (scanFlowMappingEnd s).simpleKey=k := by
    rw [scanFlowMappingEnd_simpleKey_restored,Array.back?_eq_getElem?,hk]; rfl
  exact ⟨by unfold Active; rw [he,show (scanFlowMappingEnd s).input=s.input by simp [scanFlowMappingEnd,advance_input,ScannerState.emit]]; exact ho,rfl⟩

end L4YAML.Tests.Guards.GrammarBlockKeyOrigin
