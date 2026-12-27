module

public import Tests.AdversarialInstantiation.AheadRestCheck
import all Tests.AdversarialInstantiation.AheadRestCheck
public meta import Tests.AdversarialInstantiation.AheadRestCheck

/-!
# Item 968: probes of the direct witness of `TKeyStay0 false` behind item 961's two keys

Three measurements, no payment.  (1) the decidable conjuncts of the witness at `s7`, pinned.  (2) one
of the four refutations the frames' fold needs in front of the key, `¬ ContentOwed` at the step that
reads the value's second property across a break (input 1, `s3 → s4`), as a measured sample.
-/

namespace Tests.AdversarialInstantiation.P968
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.IndentStackCover
open Tests.AdversarialInstantiation.P961

/-- (1) The decidable conjuncts of `TKeyStay0 false` at `s7`: one mapping level at the key's column,
a key possible, saved at column 0, directives closed. -/
lemma pins7 : ∀ i ∈ [in1, in2], levelsOf (stateAt i 7) = [FrameLevel.map (stateAt i 7).simpleKey.pos.col] ∧
    (stateAt i 7).simpleKey.possible = true ∧ (stateAt i 7).simpleKey.pos.col = 0 ∧
    (stateAt i 7).allowDirectives = false := by native_decide

/-- The last token is an anchor. -/
def anchorLastB (s : ScannerState) : Bool :=
  match s.tokens.back? with | some t => (match t.val with | .anchor _ => true | _ => false) | none => false

/-- The decidable facts of input 1's step `s3 → s4`. -/
structure Facts3 : Prop where
  pk : preOk in1 3 = true
  ok : ∀ k, k < 3 → stepOk in1 k = true
  right : ¬ (((pre in1 3).1.col : Int) ≤ (pre in1 3).1.currentIndent)
  floor : L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf (stateAt in1 3) = 1
  col : (pre in1 3).1.col = 2
  last : anchorLastB (stateAt in1 3) = true
  dang : danglingNodePos? (stateAt in1 3) = none
  noProp : (stateAt in1 3).tokens.toList.dropLast.all (fun t => !t.val.isNodeProperty) = true
  inp : (stateAt in1 3).input = in1 ∧ ((pre in1 3).1).input = in1
  off : (stateAt in1 3).offset = 5 ∧ ((pre in1 3).1).offset = 8
  heads : ∀ d, d ≤ 3 → (in1.toList.drop (5 + d)).head? ≠ some '\t'

lemma facts3 : Facts3 := by constructor <;> native_decide

/-- No landing of the step under-runs a floor of `s3`: the floor is 1, so the run opens with no
space, and the landing's line starts with a space, not a tab. -/
lemma noUnderRun (F : Facts3) {n : Nat} {sp_scan sp_prep sp_mid : SurfPos}
    (hf : L4YAML.Proofs.PreprocessIndentStable.IndentFloor (stateAt in1 3) n)
    (hc : ScannerSurfCorr (stateAt in1 3) sp_scan) (hc' : ScannerSurfCorr (pre in1 3).1 sp_prep)
    (hssl : SSLComments sp_scan sp_mid) (hcol : sp_mid.col = 0)
    (hu : L4YAML.Proofs.FlowIndexLift.WhiteRunUnderRun n sp_mid sp_prep) : False := by
  obtain ⟨j, sx, hj, hind, hw, hor⟩ := hu
  have hn := hf.2; rw [F.floor] at hn
  obtain rfl : j = 0 := by omega
  cases hind
  rcases hor with rfl | ht
  · have := hc'.col_eq; rw [F.col] at this; omega
  · obtain ⟨pr, he, hb⟩ := hc.input_prefix
    obtain ⟨pr', he', hb'⟩ := hc'.input_prefix
    rw [F.inp.1] at he; rw [F.inp.2] at he'
    have h1 := drop_of_prefix (by native_decide) he hb
    have h2 := drop_of_prefix (by native_decide) he' hb'
    rw [F.off.1] at h1; rw [F.off.2] at h2
    have s1 := L4YAML.Proofs.SurfaceSpan.sslComments_suffix hssl
    have s2 := gstar_suffix hw
    rw [h1] at s1; rw [h2] at s2
    obtain ⟨d, hd, hm⟩ : ∃ d, d ≤ 3 ∧ sp_mid.chars = in1.toList.drop (5 + d) := by
      have l1 := s1.length_le; have l2 := s2.length_le
      rw [List.suffix_iff_eq_drop] at s1
      simp only [List.length_drop, List.drop_drop] at s1 l1 l2
      exact ⟨in1.toList.length - 5 - sp_mid.chars.length, by omega, s1⟩
    rw [hm] at ht; exact F.heads d hd ht

/-- (2) The sample: the step that reads `!t` across the break owes the frames nothing. -/
lemma notContentOwed3 (F : Facts3) :
    ¬ ContentOwed ⟨in1.toList, 0⟩ (stateAt in1 3) (pre in1 3).1 '!' := by
  have hlast : ∀ t, (stateAt in1 3).tokens.back? = some t → ∃ a, t.val = .anchor a := fun t ht => by
    have h := F.last; unfold anchorLastB at h; rw [ht] at h
    cases hv : t.val <;> simp [hv] at h ⊢
  rintro (⟨-, hres, -⟩ | ⟨hle, -⟩)
  · rcases hres with ⟨_, _, _, _, _, _, ⟨t, ht, hb⟩ | ⟨-, hd, -⟩⟩ |
        ⟨m, sp_scan, sp_prep, sp_mid, _, _, _, hf, _, hc, hc', hssl, hcol, hu⟩ | ⟨-, -, h⟩
    · obtain ⟨a, ha⟩ := hlast t ht; rw [ha] at hb; simp [YamlToken.isNodeBody] at hb
    · exact hd F.dang
    · exact noUnderRun F hf hc hc' hssl hcol hu
    · rcases h with h | ⟨ts, t₁, mid, t₂, he, h₁, -⟩ | ⟨h, -⟩ | ⟨-, t, ht, hb⟩ | h |
          ⟨n, sp_scan, sp_prep, sp_mid, hf, hc, hc', hssl, hcol, hu⟩
      · cases h
      · have h := F.noProp; rw [he] at h
        rw [show ts ++ t₁ :: (mid ++ [t₂]) = (ts ++ t₁ :: mid) ++ [t₂] by simp, List.dropLast_concat] at h
        simp only [List.all_append, List.all_cons, Bool.and_eq_true] at h
        simp [h₁] at h
      · cases h
      · obtain ⟨a, ha⟩ := hlast t ht; rw [ha] at hb; simp [YamlToken.isTagProperty] at hb
      · exact F.right h
      · exact noUnderRun F hf hc hc' hssl hcol hu
  · exact F.right hle

lemma in1_notContentOwed3 : ¬ ContentOwed ⟨in1.toList, 0⟩ (stateAt in1 3) (pre in1 3).1 '!' :=
  notContentOwed3 facts3

#print axioms pins7
#print axioms notContentOwed3
#print axioms in1_notContentOwed3

end Tests.AdversarialInstantiation.P968
