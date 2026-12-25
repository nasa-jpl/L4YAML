/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import L4YAML.Proofs.Foundation.SurfaceSpanSupply
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-!
# A source mismatch in the frame obligations

The trace route to `scan_trace_of_gap` needs a `FramesColonGap` for the input.
Without the source premise, each frame producer implies False independently
of the other fields. Use the tokens and saved key of a scalar with the
cursor of a dash on the next line. The saved key is stale, so the
same-line follower constraint cannot fire. The last token is a node
as required by item 669. The park cannot close before the next node,
but after the scalar or flow close a newline makes closure observable.

These are deliberately mismatched states. Only the transitions out of
them are scanner steps. Two different final characters force incompatible
suffixes of the claimed input.
-/

namespace L4YAML.Tests.Guards.FrameSource
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.DocBridge L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private lemma optSep_suffix {n : Nat} {c : YamlContext} {a b : SurfPos}
    (h : GOpt (SSeparate n c) a b) : b.chars <:+ a.chars :=
  gopt_suffix (fun _ _ => sSeparate_suffix) h

private lemma optSil_suffix {a b : SurfPos}
    (h : GOpt SSeparateInLine a b) : b.chars <:+ a.chars :=
  gopt_suffix (fun _ _ => sSeparateInLine_suffix) h

lemma propSpan {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event}
    (h : TCNsProperties n c a b ev) : b.chars <:+ a.chars := by
  cases h with
  | tagFirst _ _ _ _ _ ht ho =>
    cases ho with
    | none => exact scNsTagProperty_suffix ht.1
    | some _ _ _ hs =>
      cases hs with
      | mk _ _ _ _ _ sep ha =>
        exact (scNsAnchorProperty_suffix ha.1).trans ((sSeparate_suffix sep.1).trans (scNsTagProperty_suffix ht.1))
  | anchorFirst _ _ _ _ _ ha ho =>
    cases ho with
    | none => exact scNsAnchorProperty_suffix ha.1
    | some _ _ _ hs =>
      cases hs with
      | mk _ _ _ _ _ sep ht =>
        exact (scNsTagProperty_suffix ht.1).trans ((sSeparate_suffix sep.1).trans (scNsAnchorProperty_suffix ha.1))

lemma optPropsSep_suffix {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) a b ev) : b.chars <:+ a.chars := by
  cases h with
  | none => exact List.suffix_refl _
  | some _ _ _ hs =>
    cases hs with
    | mk _ _ _ _ _ hp sep => exact (sSeparate_suffix sep.1).trans (propSpan hp)

lemma optSepProps_suffix {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) a b ev) : b.chars <:+ a.chars := by
  cases h with
  | none => exact List.suffix_refl _
  | some _ _ _ hs =>
    cases hs with
    | mk _ _ _ _ _ sep hp => exact (propSpan hp).trans (sSeparate_suffix sep.1)


/-! ## The event-annotated counterpart of SurfaceSpan's node recursion -/

mutual

lemma tBlockNode_suffix {n : Nat} {c : YamlContext} {a b : SurfPos}
    {ev : List Event} (h : TBlockNode n c a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .blockLiteral _ _ _ _ _ _ _ hsep hopt _ hlit _ =>
    exact (sclLiteral_suffix hlit).trans ((optPropsSep_suffix hopt).trans
      (sSeparate_suffix hsep))
  | .blockFolded _ _ _ _ _ _ _ hsep hopt _ hfold _ =>
    exact (sclFolded_suffix hfold).trans ((optPropsSep_suffix hopt).trans
      (sSeparate_suffix hsep))
  | .blockSeq _ _ _ _ _ _ _ _ _ hopt hcm hent =>
    exact (tBlockSeqEntries_suffix hent).trans ((sslComments_suffix hcm).trans
      (optSepProps_suffix hopt))
  | .blockMap _ _ _ _ _ _ _ _ _ hopt hcm hent =>
    exact (tBlockMapEntries_suffix hent).trans ((sslComments_suffix hcm).trans
      (optSepProps_suffix hopt))
  | .flowInBlock _ _ _ _ _ _ _ hsep _ hn hcm =>
    exact (sslComments_suffix hcm).trans ((tFlowNode_suffix hn).trans (sSeparate_suffix
      hsep))
  | .emptyNode _ _ _ _ hcm =>
    exact (sslComments_suffix hcm)

lemma tBlockIndented_suffix {n : Nat} {c : YamlContext} {a b : SurfPos}
    {ev : List Event} (h : TBlockIndented n c a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .compactSeq _ _ _ _ _ _ _ hi hs =>
    exact (tCompactSeq_suffix hs).trans (sIndent_suffix hi)
  | .compactMap _ _ _ _ _ _ _ hi hm =>
    exact (tCompactMap_suffix hm).trans (sIndent_suffix hi)
  | .node _ _ _ _ _ hn =>
    exact (tBlockNode_suffix hn)
  | .empty _ _ _ _ hcm =>
    exact (sslComments_suffix hcm)

lemma tBlockSeqEntries_suffix {n : Nat} {a b : SurfPos}
    {ev : List Event} (h : TBlockSeqEntries n a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .single _ _ _ _ _ _ _ hi hl _ hb =>
    exact (tBlockIndented_suffix hb).trans ((glit_suffix hl).trans (sIndent_suffix hi))
  | .cons _ _ _ _ _ _ _ _ hi hl _ hb hr =>
    exact (tBlockSeqEntries_suffix hr).trans ((tBlockIndented_suffix hb).trans
      ((glit_suffix hl).trans (sIndent_suffix hi)))

lemma tBlockMapEntry_suffix {n : Nat} {a b : SurfPos}
    {ev : List Event} (h : TBlockMapEntry n a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .explicit _ _ _ _ _ _ _ _ _ hq _ hk hi hc _ hv =>
    exact (tBlockIndented_suffix hv).trans ((glit_suffix hc).trans ((sIndent_suffix
      hi).trans ((tBlockIndented_suffix hk).trans (glit_suffix hq))))
  | .explicitEmpty _ _ _ _ _ hq _ hk =>
    exact (tBlockIndented_suffix hk).trans (glit_suffix hq)
  | .implicitKeyNode _ _ _ _ _ _ _ hk hc hv =>
    exact (tBlockNode_suffix hv).trans ((glit_suffix hc).trans (tImplicitKey_suffix hk))
  | .implicitKeyEmpty _ _ _ _ _ _ hk hc hcm =>
    exact (sslComments_suffix hcm).trans ((glit_suffix hc).trans (tImplicitKey_suffix
      hk))
  | .emptyKeyNode _ _ _ _ _ hc hv =>
    exact (tBlockNode_suffix hv).trans (glit_suffix hc)
  | .emptyKeyEmpty _ _ _ _ hc hcm =>
    exact (sslComments_suffix hcm).trans (glit_suffix hc)

lemma tBlockMapEntries_suffix {n : Nat} {a b : SurfPos}
    {ev : List Event} (h : TBlockMapEntries n a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .single _ _ _ _ _ hi he =>
    exact (tBlockMapEntry_suffix he).trans (sIndent_suffix hi)
  | .cons _ _ _ _ _ _ _ hi he _ hr =>
    exact (tBlockMapEntries_suffix hr).trans ((tBlockMapEntry_suffix he).trans
      (sIndent_suffix hi))

lemma tCompactSeq_suffix {n : Nat} {a b : SurfPos}
    {ev : List Event} (h : TCompactSeq n a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .mk _ _ _ _ _ _ _ hl _ hb ht =>
    exact (tCompactSeqTail_suffix ht).trans ((tBlockIndented_suffix hb).trans
      (glit_suffix hl))

lemma tCompactSeqTail_suffix {n : Nat} {a b : SurfPos}
    {ev : List Event} (h : TCompactSeqTail n a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .nil _ _ =>
    exact List.suffix_refl _
  | .cons _ _ _ _ _ _ _ _ hi hl _ hb ht =>
    exact (tCompactSeqTail_suffix ht).trans ((tBlockIndented_suffix hb).trans
      ((glit_suffix hl).trans (sIndent_suffix hi)))

lemma tCompactMap_suffix {n : Nat} {a b : SurfPos}
    {ev : List Event} (h : TCompactMap n a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .mk _ _ _ _ _ _ he ht =>
    exact (tCompactMapTail_suffix ht).trans (tBlockMapEntry_suffix he)

lemma tCompactMapTail_suffix {n : Nat} {a b : SurfPos}
    {ev : List Event} (h : TCompactMapTail n a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .nil _ _ =>
    exact List.suffix_refl _
  | .cons _ _ _ _ _ _ _ hi _ he ht =>
    exact (tCompactMapTail_suffix ht).trans ((tBlockMapEntry_suffix he).trans
      (sIndent_suffix hi))

lemma tImplicitKey_suffix {a b : SurfPos}
    {ev : List Event} (h : TImplicitKey a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .jsonKey _ _ _ _ hn ho =>
    exact (optSil_suffix ho).trans (tFlowNode_suffix hn)
  | .yamlKey _ _ _ hp ho =>
    exact (optSil_suffix ho).trans (snsPlain_suffix hp)

lemma tFlowNode_suffix {n : Nat} {c : YamlContext} {a b : SurfPos}
    {ev : List Event} (h : TFlowNode n c a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .alias _ _ _ _ _ ha =>
    exact (scNsAliasNode_suffix ha.1)
  | .content _ _ _ _ _ hc =>
    exact (tFlowContent_suffix hc)
  | .propsContent _ _ _ _ _ _ _ _ hp hs _ hc =>
    exact (tFlowContent_suffix hc).trans ((sSeparate_suffix hs).trans
      (propSpan hp))
  | .propsEmpty _ _ _ _ _ hp =>
    exact (propSpan hp)

lemma tFlowContent_suffix {n : Nat} {c : YamlContext} {a b : SurfPos}
    {ev : List Event} (h : TFlowContent n c a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .plain _ _ _ _ hp =>
    exact (snsPlain_suffix hp)
  | .flowSeq _ _ _ _ _ hx =>
    exact (tFlowSequence_suffix hx)
  | .flowMap _ _ _ _ _ hx =>
    exact (tFlowMapping_suffix hx)
  | .singleQ _ _ _ _ hx =>
    exact (scSingleQuoted_suffix hx)
  | .doubleQ _ _ _ _ hx =>
    exact (scDoubleQuoted_suffix hx)

lemma tcFlowJsonContent_suffix {n : Nat} {c : YamlContext} {a b : SurfPos}
    {ev : List Event} (h : TCFlowJsonContent n c a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .flowSeq _ _ _ _ _ hx =>
    exact (tFlowSequence_suffix hx)
  | .flowMap _ _ _ _ _ hx =>
    exact (tFlowMapping_suffix hx)
  | .singleQ _ _ _ _ hx =>
    exact (scSingleQuoted_suffix hx)
  | .doubleQ _ _ _ _ hx =>
    exact (scDoubleQuoted_suffix hx)

lemma tcFlowJsonNode_suffix {n : Nat} {c : YamlContext} {a b : SurfPos}
    {ev : List Event} (h : TCFlowJsonNode n c a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .content _ _ _ _ _ hc =>
    exact (tcFlowJsonContent_suffix hc)
  | .propsContent _ _ _ _ _ _ _ _ hp hs hc =>
    exact (tcFlowJsonContent_suffix hc).trans ((sSeparate_suffix hs).trans
      (propSpan hp))

lemma tFlowSequence_suffix {n : Nat} {c : YamlContext} {a b : SurfPos}
    {ev : List Event} (h : TFlowSequence n c a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .empty _ _ _ _ _ _ hl ho hr =>
    exact (glit_suffix hr).trans ((optSep_suffix ho).trans (glit_suffix hl))
  | .nonempty _ _ _ _ _ _ _ _ hl ho he hr =>
    exact (glit_suffix hr).trans ((tFlowSeqEntries_suffix he).trans ((optSep_suffix
      ho).trans (glit_suffix hl)))

lemma tFlowSeqEntries_suffix {n : Nat} {c : YamlContext} {a b : SurfPos}
    {ev : List Event} (h : TFlowSeqEntries n c a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .single _ _ _ _ _ _ he ho =>
    exact (optSep_suffix ho).trans (tFlowSeqEntry_suffix he)
  | .consMore _ _ _ _ _ _ _ _ _ _ he ho hc ho2 hr =>
    exact (tFlowSeqEntries_suffix hr).trans ((optSep_suffix ho2).trans ((glit_suffix
      hc).trans ((optSep_suffix ho).trans (tFlowSeqEntry_suffix he))))
  | .consEnd _ _ _ _ _ _ _ _ he ho hc ho2 =>
    exact (optSep_suffix ho2).trans ((glit_suffix hc).trans ((optSep_suffix ho).trans
      (tFlowSeqEntry_suffix he)))

lemma tFlowSeqEntry_suffix {n : Nat} {c : YamlContext} {a b : SurfPos}
    {ev : List Event} (h : TFlowSeqEntry n c a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .node _ _ _ _ _ hn =>
    exact (tFlowNode_suffix hn)
  | .pairValue _ _ _ _ _ _ _ _ _ _ hk ho _ hc hs hv =>
    exact (tFlowNode_suffix hv).trans ((sSeparate_suffix hs).trans ((glit_suffix
      hc).trans ((optSep_suffix ho).trans (tFlowNode_suffix hk))))
  | .pairEmpty _ _ _ _ _ _ _ hk ho _ hc =>
    exact (glit_suffix hc).trans ((optSep_suffix ho).trans (tFlowNode_suffix hk))
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ hk ho _ hc ho2 hv =>
    exact (tFlowNode_suffix hv).trans ((optSep_suffix ho2).trans ((glit_suffix
      hc).trans ((optSep_suffix ho).trans (tcFlowJsonNode_suffix hk))))
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ hq hs1 hk ho hc ho2 hv =>
    exact (tFlowNode_suffix hv).trans ((optSep_suffix ho2).trans ((glit_suffix
      hc).trans ((optSep_suffix ho).trans ((tcFlowJsonNode_suffix hk).trans
      ((sSeparate_suffix hs1).trans (glit_suffix hq))))))
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ hq hs1 hk ho hc hs2 hv =>
    exact (tFlowNode_suffix hv).trans ((sSeparate_suffix hs2).trans ((glit_suffix
      hc).trans ((optSep_suffix ho).trans ((tFlowNode_suffix hk).trans
      ((sSeparate_suffix hs1).trans (glit_suffix hq))))))
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ hq hs1 hk ho hc =>
    exact (glit_suffix hc).trans ((optSep_suffix ho).trans ((tFlowNode_suffix hk).trans
      ((sSeparate_suffix hs1).trans (glit_suffix hq))))
  | .explicitPairKeyOnly _ _ _ _ _ _ _ hq hs1 hk =>
    exact (tFlowNode_suffix hk).trans ((sSeparate_suffix hs1).trans (glit_suffix hq))
  | .explicitPairEmptyNodes _ _ _ _ _ hq hs1 =>
    exact (sSeparate_suffix hs1).trans (glit_suffix hq)
  | .emptyKeyValue _ _ _ _ _ _ _ hc hs hv =>
    exact (tFlowNode_suffix hv).trans ((sSeparate_suffix hs).trans (glit_suffix hc))
  | .emptyKeyEmpty _ _ _ _ hc =>
    exact (glit_suffix hc)
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ hq hs1 hc hs2 hv =>
    exact (tFlowNode_suffix hv).trans ((sSeparate_suffix hs2).trans ((glit_suffix
      hc).trans ((sSeparate_suffix hs1).trans (glit_suffix hq))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ hq hs1 hc =>
    exact (glit_suffix hc).trans ((sSeparate_suffix hs1).trans (glit_suffix hq))

lemma tFlowMapping_suffix {n : Nat} {c : YamlContext} {a b : SurfPos}
    {ev : List Event} (h : TFlowMapping n c a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .empty _ _ _ _ _ _ hl ho hr =>
    exact (glit_suffix hr).trans ((optSep_suffix ho).trans (glit_suffix hl))
  | .nonempty _ _ _ _ _ _ _ _ hl ho he hr =>
    exact (glit_suffix hr).trans ((tFlowMapEntries_suffix he).trans ((optSep_suffix
      ho).trans (glit_suffix hl)))

lemma tFlowMapEntries_suffix {n : Nat} {c : YamlContext} {a b : SurfPos}
    {ev : List Event} (h : TFlowMapEntries n c a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .single _ _ _ _ _ _ he ho =>
    exact (optSep_suffix ho).trans (tFlowMapEntry_suffix he)
  | .consMore _ _ _ _ _ _ _ _ _ _ he ho hc ho2 hr =>
    exact (tFlowMapEntries_suffix hr).trans ((optSep_suffix ho2).trans ((glit_suffix
      hc).trans ((optSep_suffix ho).trans (tFlowMapEntry_suffix he))))
  | .consEnd _ _ _ _ _ _ _ _ he ho hc ho2 =>
    exact (optSep_suffix ho2).trans ((glit_suffix hc).trans ((optSep_suffix ho).trans
      (tFlowMapEntry_suffix he)))

lemma tFlowMapEntry_suffix {n : Nat} {c : YamlContext} {a b : SurfPos}
    {ev : List Event} (h : TFlowMapEntry n c a b ev) :
    b.chars <:+ a.chars := by
  match h with
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ hq hs1 hk ho hc hs2 hv =>
    exact (tFlowNode_suffix hv).trans ((sSeparate_suffix hs2).trans ((glit_suffix
      hc).trans ((optSep_suffix ho).trans ((tFlowNode_suffix hk).trans
      ((sSeparate_suffix hs1).trans (glit_suffix hq))))))
  | .explicitEmpty _ _ _ _ _ _ _ _ _ hq hs1 hk ho hc =>
    exact (glit_suffix hc).trans ((optSep_suffix ho).trans ((tFlowNode_suffix hk).trans
      ((sSeparate_suffix hs1).trans (glit_suffix hq))))
  | .explicitKeyOnly _ _ _ _ _ _ _ hq hs1 hk =>
    exact (tFlowNode_suffix hk).trans ((sSeparate_suffix hs1).trans (glit_suffix hq))
  | .implicitValue _ _ _ _ _ _ _ _ _ _ hk ho hc hs2 hv =>
    exact (tFlowNode_suffix hv).trans ((sSeparate_suffix hs2).trans ((glit_suffix
      hc).trans ((optSep_suffix ho).trans (tFlowNode_suffix hk))))
  | .implicitEmpty _ _ _ _ _ _ _ hk ho hc =>
    exact (glit_suffix hc).trans ((optSep_suffix ho).trans (tFlowNode_suffix hk))
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ hk ho hc ho2 hv =>
    exact (tFlowNode_suffix hv).trans ((optSep_suffix ho2).trans ((glit_suffix
      hc).trans ((optSep_suffix ho).trans (tcFlowJsonNode_suffix hk))))
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ hq hs1 hk ho hc ho2 hv =>
    exact (tFlowNode_suffix hv).trans ((optSep_suffix ho2).trans ((glit_suffix
      hc).trans ((optSep_suffix ho).trans ((tcFlowJsonNode_suffix hk).trans
      ((sSeparate_suffix hs1).trans (glit_suffix hq))))))
  | .bareKey _ _ _ _ _ hk =>
    exact (tFlowNode_suffix hk)
  | .emptyKeyValue _ _ _ _ _ _ _ hc hs hv =>
    exact (tFlowNode_suffix hv).trans ((sSeparate_suffix hs).trans (glit_suffix hc))
  | .emptyKeyEmpty _ _ _ _ hc =>
    exact (glit_suffix hc)
  | .explicitEmptyNodes _ _ _ _ _ hq hs1 =>
    exact (sSeparate_suffix hs1).trans (glit_suffix hq)
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ hq hs1 hc hs2 hv =>
    exact (tFlowNode_suffix hv).trans ((sSeparate_suffix hs2).trans ((glit_suffix
      hc).trans ((sSeparate_suffix hs1).trans (glit_suffix hq))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ hq hs1 hc =>
    exact (glit_suffix hc).trans ((sSeparate_suffix hs1).trans (glit_suffix hq))
end
lemma starSpan {P : TRel} {a b : SurfPos} {ev : List Event}
    (hp : ∀ {x y e}, P x y e → y.chars <:+ x.chars) (h : TStar P a b ev) :
    b.chars <:+ a.chars := by
  induction h with
  | nil => exact List.suffix_refl _
  | cons _ _ _ _ _ p _ ih => exact ih.trans (hp p)

lemma plusSpan {P : TRel} {a b : SurfPos} {ev : List Event}
    (hp : ∀ {x y e}, P x y e → y.chars <:+ x.chars) (h : TPlus P a b ev) :
    b.chars <:+ a.chars := by
  cases h with
  | mk _ _ _ _ _ p hs => exact (starSpan hp hs).trans (hp p)

lemma bodySpan {a b : SurfPos} {ev : List Event} (h : TLExplicitBody a b ev) :
    b.chars <:+ a.chars := by
  cases h with
  | left _ _ _ hb => cases hb with | mk _ _ _ n _ => exact tBlockNode_suffix n
  | right _ _ _ hs =>
    cases hs with
    | mk _ _ _ _ _ hn hc =>
      have h := hn.1
      cases h
      exact sslComments_suffix hc.1

lemma docSpan {a b : SurfPos} {ev : List Event} (h : TOpt TLAnyDocument a b ev) :
    b.chars <:+ a.chars := by
  cases h with
  | none => exact List.suffix_refl _
  | some _ _ _ hd =>
    cases hd with
    | bare _ _ _ hb => cases hb with | mk _ _ _ n _ => exact tBlockNode_suffix n
    | explicit _ _ _ he =>
      cases he with
      | withContent _ _ _ _ m hb => exact (bodySpan hb).trans (scDirectivesEnd_suffix m)
    | directive _ _ _ hd =>
      cases hd with
      | mk _ _ _ _ _ _ ds m hb =>
        apply (bodySpan hb).trans
        apply (scDirectivesEnd_suffix m).trans
        have other : ∀ {x y e}, TLOtherDirective x y e → y.chars <:+ x.chars :=
          fun h => slDirective_suffix h.1.1
        cases ds with
        | plain _ _ _ h => exact plusSpan other h
        | yaml _ _ _ _ _ _ _ pre hy post =>
          exact (starSpan other post).trans ((slDirective_suffix hy.1.1).trans (starSpan other pre))

lemma endSpan {a b : SurfPos} {ev : List Event} (h : TLDocumentSuffix a b ev) :
    b.chars <:+ a.chars := by
  cases h with
  | mk _ _ _ m hc => exact (sslComments_suffix hc).trans (scDocumentEnd_suffix m)

lemma streamSpan {a b : SurfPos} {ev : List Event} (h : TLYamlStream a b ev) :
    b.chars <:+ a.chars := by
  induction h with
  | single _ _ _ _ _ _ p d s =>
    exact (starSpan endSpan s).trans ((docSpan d).trans (slDocumentPrefix_suffix p))
  | implicitContinue _ _ _ _ _ _ _ _ _ p d s ih =>
    have hd : ∀ {x y ev}, TOpt TLExplicitDocument x y ev → TOpt TLAnyDocument x y ev := by
      intro x y ev h
      cases h with
      | none => exact .none _
      | some _ _ _ he => exact .some _ _ _ (.explicit _ _ _ he)
    exact (starSpan endSpan s).trans ((docSpan (hd d)).trans ((gstar_suffix (fun _ _ => slComment_suffix) p).trans ih))
  | suffixContinue _ _ _ _ _ _ _ _ _ _ _ e p d s ih =>
    exact (starSpan endSpan s).trans ((docSpan d).trans ((gstar_suffix (fun _ _ => slComment_suffix) p).trans
      ((plusSpan endSpan e).trans ih)))
/-! ## Two mismatched parks and their successful steps -/

def firstState (src : String) := (scanNextToken (scanSeed src)).toOption.join.getD (scanSeed src)

lemma firstStep (src : String)
    (h : (scanNextToken (scanSeed src)).toOption.join.isSome = true) :
    scanNextToken (scanSeed src) = .ok (some (firstState src)) := by
  unfold firstState
  cases he : scanNextToken (scanSeed src) with
  | error => rw [he] at h; cases h
  | ok opt => cases opt with
    | none => rw [he] at h; cases h
    | some => rfl

def scalar := firstState "x"

def park (src : String) : ScannerState :=
  { scalar with input := src, inputEnd := src.utf8ByteSize, line := 1, offset := 4 }

lemma bundle (src : String) : ScanBundle (park src) := by
  have h : ScanBundle scalar := ScanBundle.step (firstStep "x" (by decide +kernel)) (scanSeed_depth0 "x").2.2.2
  have e : (park src).simpleKeyStack = #[] := Array.eq_empty_of_size_eq_zero (by decide +kernel : scalar.simpleKeyStack.size = 0)
  have sz : (park src).simpleKeyStack.size = 0 := by rw [e]; rfl
  refine ⟨⟨fun _ => ?_, by intro j hj; omega⟩, fun _ _ _ => ?_, h.base, h.mono,
    h.sound.of_eq rfl rfl rfl rfl rfl rfl, ⟨h.cf.floor, fun _ => .inl ?_, ?_⟩,
    ⟨fun _ he => ?_, by intro k hk; simp [e] at hk, h.lkt.2.2⟩, h.akpi, h.fpsv, h.fni, h.saved,
    fun hm => absurd hm (by rw [sz]; decide)⟩
  · exact (by decide +kernel : scalar.simpleKey.pos.offset < 4)
  · exact (by decide +kernel : scalar.currentIndent < (scalar.col : Int))
  · exact (by decide +kernel : scalar.simpleKey.pos.line < 1)
  · intro j hj
    omega
  · exact absurd he (by decide +kernel : scalar.simpleKey.pos.line ≠ 1)

def run (src : String) : Nat → ScannerState
  | 0 => park src
  | n+1 => let sc := run src n; (scanNextToken sc).toOption.join.getD sc
def blockSrc (b : Bool) := if b then "  \n- \"\"\nz" else "  \n- \"\"\nw"
def flowSrc (b : Bool) := if b then "  \n- []\nz" else "  \n- []\nw"
def last (b : Bool) : Char := if b then 'z' else 'w'
lemma moved (src : String) (n : Nat)
    (h : (scanNextToken (run src n)).toOption.join.isSome = true) :
    scanNextToken (run src n) = .ok (some (run src (n+1))) := by
  rw [run]
  cases hs : scanNextToken (run src n) with
  | error => rw [hs] at h; cases h
  | ok opt => cases opt with
    | none => rw [hs] at h; cases h
    | some => dsimp only; rw [hs]; rfl

lemma blocked {cs : List Char} {mid : SurfPos}
    (h : SSLComments ⟨' ' :: '"' :: cs,1⟩ mid) : False := by
  rcases h with ⟨_, _, _, h, _⟩
  cases h with
  | noSep _ hb => rcases hb with ⟨_, _, b⟩; cases b
  | withSep _ _ _ hs ho hb =>
    cases hs
    rename_i hplus
    cases hplus
    rename_i hw hw'
    cases hw
    cases hw' with
    | cons => rename_i x _; cases x
    | nil =>
      cases ho with
      | some => rename_i c; cases c
      | none => rcases hb with ⟨_, _, b⟩; cases b

lemma blockedFlow {cs : List Char} {mid : SurfPos}
    (h : SSLComments ⟨' ' :: '[' :: cs,1⟩ mid) : False := by
  rcases h with ⟨_, _, _, h, _⟩
  cases h with
  | noSep _ hb => rcases hb with ⟨_, _, b⟩; cases b
  | withSep _ _ _ hs ho hb =>
    cases hs
    rename_i hplus
    cases hplus
    rename_i hw hw'
    cases hw
    cases hw' with
    | cons => rename_i x _; cases x
    | nil =>
      cases ho with
      | some => rename_i c; cases c
      | none => rcases hb with ⟨_, _, b⟩; cases b

/-- The pre-step obligations can all be filled for an arbitrary stream start. -/
lemma badStart (sp : SurfPos) {src : String} {dash : ScannerState}
    (step : scanNextToken (scanSeed src) = .ok (some dash))
    (dz : dash.flowLevel = 0) (di : dash.input = src)
    (doff : dash.offset = 4) (dl : dash.line = 1) (dc : dash.col = 1)
    (peek : (park src).peek? = some ' ')
    (next : (park src).peekAt? 1 = some '"' ∨ (park src).peekAt? 1 = some '[')
    (noColon : ∀ p, scanNextToken_preprocess (park src) ≠ .ok (some (p, ':'))) :
    Depth0 sp (park src) ∧ TFrames0 sp (park src) ∧ ColonKey sp (park src) ∧ OpenFinished sp (park src) := by
  let sc := park src
  have zero : sc.flowLevel = 0 := by exact (by decide +kernel : scalar.flowLevel = 0)
  have stack : sc.flowStack = #[] := by exact (by decide +kernel : scalar.flowStack = #[])
  have col : sc.col = 1 := by exact (by decide +kernel : scalar.col = 1)
  have pos : 0 < sc.offset := by exact Nat.zero_lt_succ _
  have live : sc.simpleKey.possible = true := by exact (by decide +kernel : scalar.simpleKey.possible = true)
  have nd : sc.allowDirectives = false := by exact (by decide +kernel : scalar.allowDirectives = false)
  have ev : goOut sc.tokens.toList [] = ([],[]) := by
    have e : (goOut scalar.tokens.toList []).1.length = 0 ∧ (goOut scalar.tokens.toList []).2.length = 0 :=
      by decide +kernel
    exact Prod.ext (List.eq_nil_of_length_eq_zero e.1) (List.eq_nil_of_length_eq_zero e.2)
  have nl : NodeLast sc := by
    have e : (scalar.tokens.back?.map (·.val.isNodeBody)) = some true := by decide +kernel
    change NodeLast scalar
    cases he : scalar.tokens.back? with
    | none => rw [he] at e; cases e
    | some t => rw [he] at e; exact ⟨t, he, .inl (Option.some.inj e)⟩
  obtain ⟨z,d⟩ := scanSeed_depth0 src
  have b := bundle src
  obtain ⟨_,_,_,_,sn,_,_,_,_,hd,_⟩ := SDepth0.step step z dz d.2.2 d.2.1
  have corr : ScannerSurfCorr sc sn := by
    have ei : sc.input = dash.input := di.symm
    have eo : sc.offset = dash.offset := doff.symm
    have ec : sc.col = dash.col := col.trans dc.symm
    have el : sc.line = dash.line := dl.symm
    refine ⟨?_, hd.col_eq.trans ec.symm, rfl, ?_, ?_, ?_⟩
    · rw [ei, eo]; exact hd.chars_from
    · rw [ei, eo]; exact hd.input_prefix
    · intro i hi
      have he : sc.indents.size = 1 := by exact (by decide +kernel : scalar.indents.size = 1)
      omega
    · rw [ei, ec, el]; exact hd.line_col
  change sc.peek? = _ at peek
  change sc.peekAt? 1 = _ ∨ sc.peekAt? 1 = _ at next
  have gate : sn = sn → sc.col ≠ 0 → ¬ (ScannerCoupling.CommentOk sc ∧ sc.peek? = some '#') := by
    rintro _ _ ⟨_, hp⟩
    rw [peek] at hp
    contradiction
  have cn := corr.col_eq.trans col
  have impossible : ∀ mid, SSLComments sn mid → False := by
    rw [peek_eq_head_of_corr corr] at peek
    rw [peekAt_of_corr corr] at next
    rcases sn with ⟨_ | ⟨x, _ | ⟨y,cs⟩⟩, m⟩
    · cases peek
    · rcases next with h|h <;> cases h
    · change some x = _ at peek
      change some y = _ ∨ some y = _ at next
      change m = 1 at cn
      subst m
      cases peek
      rcases next with h|h <;> cases h
      · exact fun _ => blocked
      · exact fun _ => blockedFlow
  have t : TFrames0 sp sc :=
    ⟨false, sp, sn, [], [], [], ⟨.single _ _ _ _ [] [] (.comments _ _ (.nil _)) (.none _) (.nil _),ev⟩,
     .pendingContent _ _ _ _ _ (fun _ m h => (impossible m h).elim) (.nil _) gate pos nd (.inl nl),
     corr, nofun, (fun h => by rw [nd] at h; cases h), b.base,b.mono,by intro h; omega⟩
  have s : SLYamlStream sp sp := .single _ _ _ _ (.nil _) (.none _) (.nil _)
  have fl : FlowStackK sp sc sc.flowLevel sc.flowStack (tailOf sc.tokens) sp sp := by
    rw [zero,stack]
    exact ⟨0,0,#[],none,sc,by intro h; omega,.nil _ _,rfl,by intro h; omega,
      by intro h; omega,Nat.zero_le _,by intro h; omega⟩
  exact ⟨⟨t.depth0,⟨false,sp,sp,sp,sn,s,fl,
    .pendingFlow _ _ _ s (.inr (by omega)) nd (by intro h; omega) (.inr live) ⟨sn,.nil _,gate⟩,
    nofun,corr,.nil _⟩,b⟩,t,(fun p _ hp => (noColon p hp).elim),
    sn,sn,corr,fun _ m h => (impossible m h).elim,.nil _,pos,.inl nl⟩

/-- A landing with a single character left identifies the last character of the stream. -/
lemma landing {sp : SurfPos} {sc p : ScannerState} {c : Char}
    (nd : sc.directivesPresent = false)
    (h_pre : scanNextToken_preprocess sc = .ok (some (p,c))) (hz : p.col = 0)
    (single : p.peekAt? 1 = none) (h_dn : ParkClear sc)
    (frames : TFrames0 sp sc) : sp.chars.getLast? = some c := by
  obtain ⟨b, bl, sn, ec, eo, handles, hs, hp, corr, hb⟩ := frames.depth0
  cases b with
  | true => have h := hb rfl; rw [nd] at h; cases h
  | false =>
    have hpeek := preprocess_some_peek h_pre
    obtain ⟨sp_p, h_corr_p⟩ := ScanStrictCoupling.scanNextToken_preprocess_corr sc sn corr p c h_pre
    have hcol := h_corr_p.col_eq.trans hz
    have h_land : ∀ sp_g, GStar SSWhite sp_g sn →
        (sp_g = sn → sc.col ≠ 0 → ¬ (ScannerCoupling.CommentOk sc ∧ sc.peek? = some '#')) → SSLComments sp_g sp_p := by
      intro sp_g h_run h_gate
      obtain ⟨sp_mid, sp_ws, sp_p', h_disj, h_ws, -, h_corr_p', h_pk, -⟩ :=
        preprocess_some_ssl_comments_landing sc sn p c corr h_pre h_run h_gate
      obtain rfl := ScannerSurfCorr_unique h_corr_p' h_corr_p
      obtain rfl : sp_p' = sp_ws := by
        cases h_pk with
        | inl h => exact h
        | inr h => rw [hpeek] at h; cases h
      obtain rfl := gstar_sswhite_nil_of_col0 h_ws hcol
      rcases h_disj with ⟨h_ssl, -, -⟩ | ⟨rfl, hne, -⟩
      · exact h_ssl
      · exact absurd hcol hne
    have h := streamSpan ((TPendingNode.close_landing hs hp corr h_dn h_land).2
      (ForbiddenFree.DocFree.of_preprocess corr h_pre h_corr_p (Nat.le_refl _)))
    rw [peek_eq_head_of_corr h_corr_p] at hpeek
    rw [peekAt_of_corr h_corr_p] at single
    obtain ⟨xs, hx⟩ := h
    rw [← hx, List.getLast?_append]
    generalize sp_p.chars = cs at hpeek single ⊢
    rcases cs with _ | ⟨x, _ | ⟨y,ys⟩⟩
    · cases hpeek
    · exact hpeek
    · cases single

def prep (sc : ScannerState) : ScannerState × Char :=
  (scanNextToken_preprocess sc).toOption.join.getD (sc,'?')

lemma prepared (sc : ScannerState)
    (h : (scanNextToken_preprocess sc).toOption.join.isSome = true) :
    scanNextToken_preprocess sc = .ok (some (prep sc)) := by
  unfold prep
  cases hs : scanNextToken_preprocess sc with
  | error => rw [hs] at h; cases h
  | ok opt => cases opt with
    | none => rw [hs] at h; cases h
    | some => rfl

def Starts (sp : SurfPos) (sc : ScannerState) :=
  Depth0 sp sc ∧ TFrames0 sp sc ∧ ColonKey sp sc ∧ OpenFinished sp sc

lemma startB (sp : SurfPos) (b : Bool) : Starts sp (park (blockSrc b)) := by
  apply badStart sp (firstStep (blockSrc b) (by cases b <;> decide +kernel))
  all_goals try (solve | cases b <;> first | decide +kernel | rfl)
  intro p hp
  have hc := prepared (park (blockSrc b)) (by cases b <;> decide +kernel)
  have he := (Prod.mk.inj (Option.some.inj (Except.ok.inj (hp.symm.trans hc)))).2
  exact absurd he (by cases b <;> decide +kernel)

lemma startF (sp : SurfPos) (b : Bool) : Starts sp (park (flowSrc b)) := by
  apply badStart sp (firstStep (flowSrc b) (by cases b <;> decide +kernel))
  all_goals try (solve | cases b <;> first | decide +kernel | rfl)
  intro p hp
  have hc := prepared (park (flowSrc b)) (by cases b <;> decide +kernel)
  have he := (Prod.mk.inj (Option.some.inj (Except.ok.inj (hp.symm.trans hc)))).2
  exact absurd he (by cases b <;> decide +kernel)

lemma endB {sp : SurfPos} (b : Bool) (ht : TFrames0 sp (run (blockSrc b) 1)) :
    sp.chars.getLast? = some (last b) := by
  have hp := prepared (run (blockSrc b) 1) (by cases b <;> decide +kernel)
  have ch : (prep (run (blockSrc b) 1)).2 = last b := by cases b <;> decide +kernel
  rw [← ch]
  exact landing (by cases b <;> decide +kernel) hp (by cases b <;> decide +kernel)
    (by cases b <;> decide +kernel) (by cases b <;> decide +kernel) ht

lemma endF {sp : SurfPos} (b : Bool) (h : FlowFramesInv sp (run (flowSrc b) 1)) :
    sp.chars.getLast? = some (last b) := by
  have ht := (flowFrames_fold_step (moved (flowSrc b) 1 (by cases b <;> decide +kernel))
    (by cases b <;> decide +kernel) h).2 (by cases b <;> decide +kernel)
  have ht := ht.resolve_right (fun h => (by cases b <;> decide +kernel : (run (flowSrc b) 2).col ≠ 0) h.1)
  have hp := prepared (run (flowSrc b) 2) (by cases b <;> decide +kernel)
  have ch : (prep (run (flowSrc b) 2)).2 = last b := by cases b <;> decide +kernel
  rw [← ch]
  exact landing (by cases b <;> decide +kernel) hp (by cases b <;> decide +kernel)
    (by cases b <;> decide +kernel) (by cases b <;> decide +kernel) ht

lemma incompatible (input : String) (h : ∀ b, input.toList.getLast? = some (last b)) : False :=
  (by decide : some (last true) ≠ some (last false)) ((h true).symm.trans (h false))

/-! ## Only the frame-producing conjuncts

The two examples typecheck these statements against the actual projections.
Replacing reachability by a predicate that accepts every state makes either
conjunct impossible, regardless of the choice of key predicates. -/

def FlowProducer (input : String) (R : ScannerState → Prop) : Prop :=
  ∀ sc next, scanNextToken sc = .ok (some next) → sc.flowLevel = 0 → 1 ≤ next.flowLevel →
    Depth0 ⟨input.toList, 0⟩ sc → TFrames0 ⟨input.toList, 0⟩ sc → ColonKey ⟨input.toList, 0⟩ sc →
    R sc → OpenFinished ⟨input.toList, 0⟩ sc →
    (∀ p c, scanNextToken_preprocess sc = .ok (some (p, c)) → ¬ SlotOpen p next) →
    FlowFramesInv ⟨input.toList, 0⟩ next

example {KR KS : ScannerState → Prop} {input : String} (g : FramesColonGap KR KS input) :
    FlowProducer input (ScanPrefix input) :=
  fun sc next h z pos d t k path f ns =>
    (g.flowOpen sc next h z pos d t (.inr k) path).2.1 (.inr ⟨.inl f, ns⟩)

lemma refuteFlow (input : String) : ¬ FlowProducer input (fun _ => True) := by
  intro claim
  apply incompatible input
  intro b
  obtain ⟨d,t,k,f⟩ := startF ⟨input.toList,0⟩ b
  exact endF b (claim _ _ (moved (flowSrc b) 0 (by cases b <;> decide +kernel))
    (by cases b <;> decide +kernel) (by cases b <;> decide +kernel) d t k trivial f
    (fun p c hp hs => by
      have hc := prepared (run (flowSrc b) 0) (by cases b <;> decide +kernel)
      have he := (Prod.mk.inj (Option.some.inj (Except.ok.inj (hp.symm.trans hc)))).1
      subst he
      exact hs.elim (fun hs => absurd hs.1 (by cases b <;> decide +kernel))
        (fun hs => by
          obtain ⟨k, hk, hp⟩ := hs.1
          have h2 : (match prevRealIdx? (prep (run (flowSrc b) 0)).1.tokens
              (prep (run (flowSrc b) 0)).1.tokens.size with
            | some k => (prep (run (flowSrc b) 0)).1.tokens[k]!.val.isNodeProperty
            | none => false) = false := by cases b <;> decide +kernel
          have hk' : prevRealIdx? (prep (run (flowSrc b) 0)).1.tokens
              (prep (run (flowSrc b) 0)).1.tokens.size = some k := hk
          rw [hk'] at h2
          exact absurd (hp.symm.trans h2) (by decide))))

/-- The last real token is a property, decided (item 769): what `StayRun` asks first. -/
def propPrevB (p : ScannerState) : Bool :=
  match prevRealIdx? p.tokens p.tokens.size with
  | some i => p.tokens[i]!.val.isNodeProperty
  | none => false

lemma not_stayRun_of {p : ScannerState} (h : propPrevB p = false) : ¬ StayRun p := by
  rintro ⟨i, _, _, hi, hp, -⟩
  simp only [propPrevB, hi, hp] at h
  cases h

lemma not_propDup_of {sc p : ScannerState} {c : Char} (h : propPrevB p = false) : ¬ PropDup sc p c := by
  rintro ⟨-, k, hk, hkind⟩
  have hp : p.tokens[k]!.val.isNodeProperty = true := by
    rcases hkind with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
      (cases hv : p.tokens[k]!.val <;> simp_all [YamlToken.isNodeProperty, YamlToken.isAnchorProperty,
        YamlToken.isTagProperty])
  simp only [propPrevB, hk, hp] at h
  cases h

def BlockProducer (input : String) (R : ScannerState → Prop) : Prop :=
  ∀ sc next, scanNextToken sc = .ok (some next) → sc.flowLevel = 0 → next.flowLevel = 0 →
    Depth0 ⟨input.toList, 0⟩ sc → TFrames0 ⟨input.toList, 0⟩ sc → ColonKey ⟨input.toList, 0⟩ sc →
    R sc → OpenFinished ⟨input.toList, 0⟩ sc →
    (∀ p c, scanNextToken_preprocess sc = .ok (some (p, c)) → ¬ MarkerStep p next) →
    (∀ p c, scanNextToken_preprocess sc = .ok (some (p, c)) → c = '"') →
    (∀ p c, scanNextToken_preprocess sc = .ok (some (p, c)) → p.currentIndent < (p.col : Int)) →
    (∀ p c, scanNextToken_preprocess sc = .ok (some (p, c)) → propPrevB p = false) →
    TFrames0 ⟨input.toList, 0⟩ next

example {KR KS : ScannerState → Prop} {input : String} (g : FramesColonGap KR KS input) :
    BlockProducer input (ScanPrefix input) := by
  intro sc next h z z' d t k path f nm quote right noProp
  refine (g.block sc next h z z' d t (.inr k) path).1
    (fun p hp _ _ => by cases quote p '%' hp) (fun p c hp => nm p c hp)
    (fun p c hp _ => .inl ⟨right p c hp, .inl f, fun hs => not_stayRun_of (noProp p c hp) hs.1,
      not_propDup_of (noProp p c hp), (fun hs => by
        obtain ⟨⟨k, hk, hkp⟩, -⟩ := hs.1
        have := noProp p c hp
        simp only [propPrevB, hk, hkp] at this
        cases this), (fun hs => by
        obtain ⟨-, -, k, j, hk, hkp, -⟩ := hs
        have := noProp p c hp
        simp only [propPrevB, hk, hkp] at this
        cases this), fun ha => absurd (ha.2.1.symm.trans (quote p c hp)) (by decide)⟩) ?_ ?_
  · intro p c hp _ hc
    rw [quote p c hp] at hc
    rcases hc with h|h <;> cases h
  · intro p hp
    cases quote p ':' hp

lemma refuteBlock (input : String) : ¬ BlockProducer input (fun _ => True) := by
  intro claim
  apply incompatible input
  intro b
  obtain ⟨d,t,k,f⟩ := startB ⟨input.toList,0⟩ b
  have hp := prepared (run (blockSrc b) 0) (by cases b <;> decide +kernel)
  have ch : (prep (run (blockSrc b) 0)).2 = '"' := by cases b <;> decide +kernel
  have notMark : atDocumentStart (prep (run (blockSrc b) 0)).1 = false ∧
      atDocumentEnd (prep (run (blockSrc b) 0)).1 = false := by cases b <;> decide +kernel
  apply endB (sp := ⟨input.toList,0⟩) b
  refine claim _ _ (moved (blockSrc b) 0 (by cases b <;> decide +kernel)) (by cases b <;> decide +kernel)
    (by cases b <;> decide +kernel) d t k trivial f ?_ ?_ ?_ ?_
  · intro p c he hm
    have eq := (Prod.mk.inj (Option.some.inj (Except.ok.inj (he.symm.trans hp)))).1
    rw [eq] at hm
    rcases hm with ⟨h,_⟩|⟨h,_⟩
    · exact Bool.noConfusion (notMark.1.symm.trans h)
    · exact Bool.noConfusion (notMark.2.symm.trans h)
  · intro p c he
    exact (Prod.mk.inj (Option.some.inj (Except.ok.inj (he.symm.trans hp)))).2.trans ch
  · intro p c he
    rw [(Prod.mk.inj (Option.some.inj (Except.ok.inj (he.symm.trans hp)))).1]
    cases b <;> decide +kernel
  · intro p c he
    rw [(Prod.mk.inj (Option.some.inj (Except.ok.inj (he.symm.trans hp)))).1]
    cases b <;> decide +kernel

end L4YAML.Tests.Guards.FrameSource
