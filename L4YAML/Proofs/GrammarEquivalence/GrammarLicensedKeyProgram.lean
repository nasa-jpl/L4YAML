module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockKeyParkedStep

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.GrammarAtomicBoundary
namespace L4YAML.Tests.Guards.GrammarLicensedKeyProgram

def Property (q : SurfPos) := q.chars.head?=some '&' ∨ q.chars.head?=some '!'

lemma tag_property {q r : SurfPos} (h : SCNsTagProperty q r) : Property q := by
  obtain ⟨_,_,rfl⟩ := tag_head h
  exact .inr rfl
lemma anchor_property {q r : SurfPos} (h : SCNsAnchorProperty q r) : Property q := by
  obtain ⟨_,_,rfl⟩ := anchor_head h
  exact .inl rfl

/-- The actual original implicit-key subprogram can contain only inline
    trivia, original key plain, properties/aliases/quotes or a genuine
    original flow collection. No block node/indicator or license grant can
    occur while the enclosing implicit key is open. -/
inductive KeyAtom : SurfPos → SurfPos → Prop where
  | trivia {q r} : LineSpan q r → q=r ∨ SepHead q → skipSep q=skipSep r → KeyAtom q r
  | ordinary {q r} : Ordinary q r → LineSpan q r → (Property q ∨ KeyFollow r) → KeyAtom q r
  | plain {q r} : SNsPlainOneLine .blockKey q r → KeyFollow r → KeyAtom q r

abbrev KeyProgram := GStar KeyAtom
lemma key_single {q r : SurfPos} (h : KeyAtom q r) : KeyProgram q r := .cons _ _ _ h (.nil _)
lemma key_join {q r f : SurfPos} (h : KeyProgram q r) (h' : KeyProgram r f) : KeyProgram q f :=
  L4YAML.Proofs.Serialization.TraceOf.gstar_append h h'
lemma key_sep {q r : SurfPos} (h : SSeparate 0 .blockKey q r) : KeyProgram q r :=
  key_single (.trivia (sep (.inl rfl) h) (sepInLine_shape h) (sepInLine_skip h))
lemma key_inline {q r : SurfPos} (h : GOpt SSeparateInLine q r) : KeyProgram q r := by
  cases h with
  | none => exact .nil _
  | some _ hs => exact key_sep hs

lemma key_properties {q r : SurfPos} {ev : List Event}
    (h : TCNsProperties 0 .blockKey q r ev) (he : SafeEnd r) : KeyProgram q r := by
  cases h with
  | tagFirst _ _ _ _ _ ht hh =>
    cases hh with
    | none => exact key_single (.ordinary (.tag ht.1 (safeTag ht.1 he)) (tag ht.1) (.inl (tag_property ht.1)))
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ha =>
        exact key_join (key_single (.ordinary (.tag ht.1 (safeTag ht.1 (safeSep hs.1))) (tag ht.1) (.inl (tag_property ht.1))))
          (key_join (key_sep hs.1) (key_single (.ordinary (.anchor ha.1) (anchor ha.1) (.inl (anchor_property ha.1)))))
  | anchorFirst _ _ _ _ _ ha hh =>
    cases hh with
    | none => exact key_single (.ordinary (.anchor ha.1) (anchor ha.1) (.inl (anchor_property ha.1)))
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ht =>
        exact key_join (key_single (.ordinary (.anchor ha.1) (anchor ha.1) (.inl (anchor_property ha.1))))
          (key_join (key_sep hs.1) (key_single (.ordinary (.tag ht.1 (safeTag ht.1 he)) (tag ht.1) (.inl (tag_property ht.1)))))

lemma key_content_program {q r : SurfPos} {ev : List Event}
    (h : TFlowContent 0 .blockKey q r ev) (hf : KeyFollow r) : KeyProgram q r := by
  have hs : SafeEnd r := by
    obtain ⟨land,hh,hc⟩ := hf
    obtain ⟨xs,col,rfl,_⟩ := colonAt_shape hc
    exact safeOptInline hh (safeColon (.mk xs col))
  cases h with
  | plain _ _ _ _ h => exact key_single (.plain h hf)
  | flowSeq _ _ _ _ _ h =>
    exact key_single (.ordinary (.flowSeq h rfl hs (keyfollow_trailing hf)) (flowSequence_line h (.inl rfl)) (.inr hf))
  | flowMap _ _ _ _ _ h =>
    exact key_single (.ordinary (.flowMap h rfl hs (keyfollow_trailing hf)) (flowMapping_line h (.inl rfl)) (.inr hf))
  | singleQ _ _ _ _ h =>
    exact key_single (.ordinary (.singleQuote h (safeSingle h hs) (keyfollow_trailing hf)) (single (.inl rfl) h) (.inr hf))
  | doubleQ _ _ _ _ h =>
    exact key_single (.ordinary (.doubleQuote h (keyfollow_trailing hf)) (double (.inl rfl) h) (.inr hf))

lemma key_flow_program {q r : SurfPos} {ev : List Event}
    (h : TFlowNode 0 .blockKey q r ev) (hf : KeyFollow r) : KeyProgram q r := by
  cases h with
  | alias _ _ _ _ _ h =>
    exact key_single (.ordinary (.alias h.1 (keyfollow_trailing hf)) (alias h.1) (.inr hf))
  | content _ _ _ _ _ h => exact key_content_program h hf
  | propsContent _ _ _ _ _ _ _ _ hp hs _ h =>
    exact key_join (key_properties hp (safeSep hs)) (key_join (key_sep hs) (key_content_program h hf))
  | propsEmpty _ _ _ _ _ hp =>
    obtain ⟨land,hh,hc⟩ := hf
    obtain ⟨xs,col,rfl,_⟩ := colonAt_shape hc
    exact key_properties hp (safeOptInline hh (safeColon (.mk xs col)))

lemma original_key_program {q r : SurfPos} {ev : List Event}
    (h : TImplicitKey q r ev) (hc : colonAt r=true) : KeyProgram q r := by
  cases h with
  | yamlKey _ _ _ hp hs => exact key_join (key_single (.plain hp ⟨_,hs,hc⟩)) (key_inline hs)
  | jsonKey _ _ _ _ hp hs => exact key_join (key_flow_program hp ⟨_,hs,hc⟩) (key_inline hs)

lemma key_atom_line {q r : SurfPos} (h : KeyAtom q r) : LineSpan q r := by
  cases h with
  | trivia hs _ _ => exact hs
  | ordinary _ hs _ => exact hs
  | plain h _ => exact plain_one h

lemma key_program_line {q r : SurfPos} (h : KeyProgram q r) : LineSpan q r :=
  star h (fun _ _ h => key_atom_line h)

inductive KeyProductive : SurfPos → SurfPos → Prop where
  | ordinary {q r} : Ordinary q r → LineSpan q r → (Property q ∨ KeyFollow r) → KeyProductive q r
  | plain {q r} : SNsPlainOneLine .blockKey q r → KeyFollow r → KeyProductive q r

lemma KeyProductive.line {q r : SurfPos} (h : KeyProductive q r) : LineSpan q r := by
  cases h with | ordinary _ h _ => exact h | plain h _ => exact plain_one h

/-- A key's original line span and source-specific native license stay
    aligned while inline zero-token trivia is removed. -/
lemma key_next {i : String} {s : ScannerState} {A : Warrant} {key q f : SurfPos}
    (h : KeyProgram q f) (hb : AtBoundary i s A q) (hl : LineSpan key q) :
    (AtBoundary i s A f ∧ LineSpan key f) ∨
      ∃ a b, AtBoundary i s A a ∧ LineSpan key a ∧ KeyProductive a b ∧ KeyProgram b f := by
  induction h with
  | nil => exact .inl ⟨hb,hl⟩
  | cons q r f h1 ht ih =>
    cases h1 with
    | trivia hs _ he => exact ih (hb.trivia he) (hl.trans hs)
    | ordinary ho hs hlast => exact .inr ⟨q,r,hb,hl,.ordinary ho hs hlast,ht⟩
    | plain hg hf => exact .inr ⟨q,r,hb,hl,.plain hg hf,ht⟩

/-- Held key state is tied to the actual scanner line, allowing the next
    source-derived atom to transport the native saved position. -/
def HeldLine (s : ScannerState) (key : SurfPos) : Prop :=
  Held s key ∧ s.simpleKey.pos.line=s.line

lemma reservation_line_of_oneLine {s : ScannerState} {k : SimpleKeyState} {keyStart landing : SurfPos}
    (hk : KeyAt s.input k keyStart)
    (hc : ScannerSurfCorr s landing)
    (hord : landing.chars.length ≤ keyStart.chars.length)
    (hline : KeyOneLine keyStart landing) : k.pos.line = s.line := by
  obtain ⟨pre,hpre,hkl,_⟩ := hk
  obtain ⟨pre_c,hpc,_⟩ := hc.input_prefix
  have hcl := (hc.line_col pre_c hpc).2.2.2.1
  rw [hpre] at hpc
  rcases List.append_eq_append_iff.mp hpc with ⟨mid,hm1,hm2⟩ | ⟨mid,hm1,hm2⟩
  · have ht : keyStart.chars.take (keyStart.chars.length-landing.chars.length) = mid := by
      rw [hm2]; simp
    unfold KeyOneLine at hline
    rw [ht] at hline
    have he := lineBreaks_append_noBreak pre mid hline
    rw [←hm1] at he
    omega
  · have hm : mid = [] := by
      have hlen := congrArg List.length hm2
      simp at hlen
      apply List.length_eq_zero_iff.mp
      omega
    subst mid
    simp at hm1
    rw [hm1] at hkl
    omega

lemma prepare_held_line {s p : ScannerState} {key q : SurfPos} {c : Char}
    (h : HeldLine s key) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hl : LineSpan key q) : Active p key := by
  have hat : L4YAML.Proofs.StreamAccum.KeyAt p.input s.simpleKey key := by
    rw [L4YAML.Proofs.TabIndentBridge.preprocess_input hp]
    exact h.1.1.line
  have hline : s.simpleKey.pos.line=p.line :=
    reservation_line_of_oneLine hat hc hl.suffix.length_le hl.keyLine
  exact held_block_prepare h.1 hp (hline.symm.trans h.2)

end L4YAML.Tests.Guards.GrammarLicensedKeyProgram
