module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockOwnerNative

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.GrammarSuccessAnchorUntil L4YAML.Tests.Guards.GrammarSuccessPropertyUntil
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarBlockCustody

/-- Only original separators and exact properties can intervene between a
block value's producer and that value's actual lexical start. -/
inductive PrepAtom (n : Nat) : SurfPos → SurfPos → Prop where
  | trivia {q r} : r.chars <:+ q.chars → skipSep q=skipSep r → PrepAtom n q r
  | anchor {q r} : n≤q.col → SCNsAnchorProperty q r → PrepAtom n q r
  | tag {q r} : n≤q.col → SCNsTagProperty q r → TagStop r → PrepAtom n q r

abbrev PrepPlan (n : Nat) := GStar (PrepAtom n)
lemma prep_single {n : Nat} {q r : SurfPos} (h : PrepAtom n q r) : PrepPlan n q r := .cons _ _ _ h (.nil _)
lemma prep_join {n : Nat} {q r f : SurfPos} (h : PrepPlan n q r) (h' : PrepPlan n r f) : PrepPlan n q f :=
  L4YAML.Proofs.Serialization.TraceOf.gstar_append h h'
lemma prep_sep {n : Nat} {c : YamlContext} {q r : SurfPos} (h : SSeparate n c q r) : PrepPlan n q r :=
  prep_single (.trivia (sSeparate_suffix h) (sep_skip h))
lemma prep_props {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TCNsProperties n c q r ev) (hg : n≤q.col) (he : SafeEnd r) : PrepPlan n q r := by
  cases h with
  | tagFirst _ _ _ _ _ ht hh =>
    cases hh with
    | none => exact prep_single (.tag hg ht.1 (safeTag ht.1 he))
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ha =>
        have hg' : n≤_ := sep_ge hs.1 (by have := tag_col ht.1; omega)
        exact prep_join (prep_single (.tag hg ht.1 (safeTag ht.1 (safeSep hs.1))))
          (prep_join (prep_sep hs.1) (prep_single (.anchor hg' ha.1)))
  | anchorFirst _ _ _ _ _ ha hh =>
    cases hh with
    | none => exact prep_single (.anchor hg ha.1)
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ht =>
        have hg' : n≤_ := sep_ge hs.1 (by have := anchor_col ha.1; omega)
        exact prep_join (prep_single (.anchor hg ha.1))
          (prep_join (prep_sep hs.1) (prep_single (.tag hg' ht.1 (safeTag ht.1 he))))

lemma flatten_preparation {n : Nat} {q r : SurfPos}
    (h : GStar (PrepStep n) q r) (hg : n≤q.col) : PrepPlan n q r := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ h1 _ ih =>
    cases h1 with
    | sep hs => exact prep_join (prep_sep hs) (ih (sep_ge hs hg))
    | propertiesSep hp hs =>
      exact prep_join (prep_props hp hg (safeSep hs))
        (prep_join (prep_sep hs) (ih (sep_ge hs (props_ge hg hp))))

lemma custody_plan {o : Owner} {q : SurfPos} (h : Custody o q) :
    ∃ s, OwnerStart o s ∧ PrepPlan o.floor s q := by
  obtain ⟨s,ho,hp⟩ := h
  exact ⟨s,ho,flatten_preparation hp (owner_start_ge ho)⟩


lemma prep_plan_suffix {n : Nat} {q r : SurfPos} (h : PrepPlan n q r) :
    (skipSep r).chars <:+ (skipSep q).chars := by
  induction h with
  | nil => exact List.suffix_refl _
  | cons a b d h _ ih =>
    have hstep : (skipSep b).chars <:+ (skipSep a).chars := by
      cases h with
      | trivia _ hs => rw [hs]; exact List.suffix_refl _
      | anchor _ h =>
        obtain ⟨_,_,rfl⟩ := anchor_head h
        exact (skip_suffix false _ _).trans (scNsAnchorProperty_suffix h)
      | tag _ h _ =>
        obtain ⟨_,_,rfl⟩ := tag_head h
        exact (skip_suffix false _ _).trans (scNsTagProperty_suffix h)
    exact ih.trans hstep

lemma anchor_source_progress {q r : SurfPos} (h : SCNsAnchorProperty q r) :
    (skipSep r).chars.length<(skipSep q).chars.length := by
  have hl : r.chars.length<q.chars.length := by
    cases h with
    | mk _ _ _ hp _ =>
      have h₁ := (gplus_suffix (fun _ _ h => gchar_suffix h) hp).length_le
      simp_all; omega
  obtain ⟨_,_,rfl⟩ := anchor_head h
  exact Nat.lt_of_le_of_lt (skip_suffix false _ _).length_le hl

lemma tag_source_progress {q r : SurfPos} (h : SCNsTagProperty q r) (ht : TagStop r) :
    (skipSep r).chars.length<(skipSep q).chars.length := by
  have hl := L4YAML.Tests.Guards.GrammarDocumentEndCut.read_flow_progress (u:=.mid)
    (L4YAML.Tests.Guards.GrammarRoleTape.Read.tag h ht)
    (by simp [L4YAML.Tests.Guards.GrammarRoleTape.Need,L4YAML.Tests.Guards.GrammarRoleTape.Can])
    (by intro h; cases h)
  obtain ⟨_,_,rfl⟩ := tag_head h
  exact Nat.lt_of_le_of_lt (skip_suffix false _ _).length_le hl

/-- Successful prepared anchor/tag at the true original source position
ends at its native lexical endpoint without changing the owner's floor. -/
lemma anchor_step {i : String} {s t : ScannerState} {q r : SurfPos} {n : Nat}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t)) (hz : s.flowLevel=0)
    (hstart : skipSep q=skipSep (surf i s)) (hg : NativeFloor s=n)
    (hfloor : n≤q.col) (h : SCNsAnchorProperty q r) :
    skipSep (surf i t)=skipSep r ∧ NativeFloor t=n ∧ t.flowLevel=0 := by
  obtain ⟨xs,col,rfl⟩ := anchor_head h
  obtain ⟨p,c,hp,hcorr,hhead⟩ := prepared_boundary path hs hstart rfl
  simp at hhead; subst c
  have hd := L4YAML.Tests.Guards.GrammarTapeAnchor.native_anchor_dispatch hp hs
  have hc := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hcorr
  have hpk : (adOf p).peek?=some '&' := by rw [adOf_peek]; exact preprocess_peek_eq s p '&' hp
  have ⟨hct,_,_⟩ := native_anchor_span hc hpk h hd
  have hcol : s.currentIndent≤(p.col:Int) := by
    rw [←hcorr.col_eq]
    unfold NativeFloor at hg
    simp at hfloor ⊢
    omega
  have hzt : t.flowLevel=0 := by
    rw [dispatchContent_preserves_flowLevel _ _ _ hd,adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp]; exact hz
  exact ⟨by rw [surf_of_corr (prefix_input (.step path hs)) hct],
    (property_keeps_owner hp hcol (.inl rfl) hd).trans hg,hzt⟩

lemma tag_step {i : String} {s t : ScannerState} {q r : SurfPos} {n : Nat}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t)) (hz : s.flowLevel=0)
    (hstart : skipSep q=skipSep (surf i s)) (hg : NativeFloor s=n)
    (hfloor : n≤q.col) (h : SCNsTagProperty q r) (ht : TagStop r) :
    skipSep (surf i t)=skipSep r ∧ NativeFloor t=n ∧ t.flowLevel=0 := by
  obtain ⟨xs,col,rfl⟩ := tag_head h
  obtain ⟨p,c,hp,hcorr,hhead⟩ := prepared_boundary path hs hstart rfl
  simp at hhead; subst c
  have hd := L4YAML.Tests.Guards.GrammarTapeTag.native_tag_dispatch hp hs
  have hc := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hcorr
  have hpk : (adOf p).peek?=some '!' := by rw [adOf_peek]; exact preprocess_peek_eq s p '!' hp
  have ⟨hct,_,_⟩ := native_tag_span hc hpk h ht hd
  have hcol : s.currentIndent≤(p.col:Int) := by
    rw [←hcorr.col_eq]
    unfold NativeFloor at hg
    simp at hfloor ⊢
    omega
  have hzt : t.flowLevel=0 := by
    rw [dispatchContent_preserves_flowLevel _ _ _ hd,adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp]; exact hz
  exact ⟨by rw [surf_of_corr (prefix_input (.step path hs)) hct],
    (property_keeps_owner hp hcol (.inr rfl) hd).trans hg,hzt⟩

/-- A native history fragment is distinct from a grammar tape: each edge is
an actual successful scanner transition. -/
inductive Segment : ScannerState → ScannerState → Prop where
  | nil (s) : Segment s s
  | cons {s u t} : scanNextToken s=.ok (some u) → Segment u t → Segment s t

lemma segment_suffix {i : String} {s t : ScannerState} (path : ScanPrefix i s) (h : Segment s t) :
    (skipSep (surf i t)).chars <:+ (skipSep (surf i s)).chars := by
  induction h with
  | nil => exact List.suffix_refl _
  | cons hs htail ih => exact (ih (.step path hs)).trans (native_success_advance path hs).1

lemma prep_plan_transports {i : String} {s t : ScannerState} {q r : SurfPos} {n : Nat}
    (h : PrepPlan n q r) (path : ScanPrefix i s) (hs : Segment s t)
    (hz : s.flowLevel=0) (hg : NativeFloor s=n)
    (hstart : skipSep q=skipSep (surf i s)) (hend : skipSep r=skipSep (surf i t)) :
    NativeFloor t=n ∧ t.flowLevel=0 := by
  induction h generalizing s t with
  | nil =>
    cases hs with
    | nil => exact ⟨hg,hz⟩
    | cons hs ht =>
      have hlt := (native_success_advance path hs).2
      have hle := (segment_suffix (.step path hs) ht).length_le
      have he := congrArg (fun v : SurfPos => v.chars.length) (hstart.symm.trans hend)
      omega
  | cons q mid r h1 ht ih =>
    cases h1 with
    | trivia _ hsep => exact ih path hs hz hg (hsep.symm.trans hstart) hend
    | anchor hfloor h =>
      cases hs with
      | nil =>
        have hlt := anchor_source_progress h
        have hle := (prep_plan_suffix ht).length_le
        have he := congrArg (fun v : SurfPos => v.chars.length) (hstart.trans hend.symm)
        omega
      | cons hstep htail =>
        obtain ⟨he,hf,hz'⟩ := anchor_step path hstep hz hstart hg hfloor h
        exact ih (.step path hstep) htail hz' hf he.symm hend
    | tag hfloor h hstop =>
      cases hs with
      | nil =>
        have hlt := tag_source_progress h hstop
        have hle := (prep_plan_suffix ht).length_le
        have he := congrArg (fun v : SurfPos => v.chars.length) (hstart.trans hend.symm)
        omega
      | cons hstep htail =>
        obtain ⟨he,hf,hz'⟩ := tag_step path hstep hz hstart hg hfloor h hstop
        exact ih (.step path hstep) htail hz' hf he.symm hend

lemma custody_transports_native_floor {i : String} {s t : ScannerState} {q : SurfPos} {o : Owner}
    (h : Custody o q) (path : ScanPrefix i s)
    (hs : Segment s t) (hz : s.flowLevel=0) (hg : NativeFloor s=o.floor)
    (hstart : ∀ a, OwnerStart o a → skipSep a=skipSep (surf i s))
    (hend : skipSep q=skipSep (surf i t)) :
    NativeFloor t=o.floor ∧ t.flowLevel=0 := by
  obtain ⟨a,ho,hp⟩ := custody_plan h
  exact prep_plan_transports hp path hs hz hg (hstart a ho) hend

end L4YAML.Tests.Guards.GrammarBlockCustody
