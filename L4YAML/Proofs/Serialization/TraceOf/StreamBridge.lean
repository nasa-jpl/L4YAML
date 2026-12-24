/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.Production.StreamAccum
public import L4YAML.Proofs.Production.FlowKeyRight
public import L4YAML.Proofs.Serialization.TraceOf.DocBridge
public import L4YAML.Proofs.Serialization.TraceOf.BlockScalarStop
public import L4YAML.Proofs.Serialization.TraceOf.ContentBridge
public import L4YAML.Proofs.Serialization.TraceOf.FlowBridge
public import L4YAML.Proofs.Foundation.SurfaceSpan
public import L4YAML.Proofs.Scanner.DirectiveRuns

/-!
# The depth-0 pending node, T side (item 527, β PR 1)

`PendingNode` (`StreamAccum`) is what the accumulation invariant holds open at depth 0 beside
the closed stream; its stream-level constructors — `noPending`, `pendingDocEnd`,
`pendingDirective`, `pendingDocStart` — carry ROUTES into `SLYamlStream`.  `TPendingNode` is
their twin on the trace side: what the park holds open of the trace (`ev_o`, the open document's
events) and of `goOut`'s state (`p`, the pending `%TAG` handles), and the route that closes them
into `TLYamlStream` — `TSLYamlStream` (DocBridge §α) carries the closed stream and the coupling.
Priority 136: every depth-0 corpus prefix, by park class, against the `goOut` split.

The content parks (`pendingContent`, `pendingProps`, `pendingBlock`, `pendingMapValue`,
`pendingBlockContent`) are the next PR's; `pendingFlow` stays STARVED until Row 12 retires
`SLYamlStream.scannerDrop`.
-/

namespace L4YAML.Proofs.Serialization.TraceOf.StreamBridge

public section

open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.EventsOf (declaredHandle)
open L4YAML.Proofs.StreamAccum (scannedDirective_toSL white_prepend_SSLComments)
open L4YAML.Proofs.PreprocessProduction (SSLComments_to_GStar)
open L4YAML.Proofs.SurfaceSpan (sslComments_suffix)
open L4YAML.Proofs.StructureProduction L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.ContentBridge (HeldTrace FlowCoupled goOut_preprocess_inFlow
  trailingPropertyRun_push_real dispatchBlock_inFlow_cases)
open L4YAML.Proofs.StreamAccum (ContentArm dispatchContent_blockScalar_prod)
open L4YAML.Proofs.NodeProduction (SCDoubleQuoted_ctx_lift SCSingleQuoted_ctx_lift)
open L4YAML.Proofs.Serialization.TraceOf.ContentBridge (accum_step_content_trace_out)

/-- `[79]` at a line start extends the closed stream without an event (the twin of
`ssl_comments_extend_stream`): the comments are `[202]` prefixes. -/
lemma TLYamlStream.extendComments {s s₁ s' : SurfPos} {e : List Event}
    (h : TLYamlStream s s₁ e) (hcol : s₁.col = 0) (hc : SSLComments s₁ s') :
    TLYamlStream s s' e := by
  simpa using TLYamlStream.implicitContinue s s₁ s' s' s' e [] [] h
    (SSLComments_to_GStar s₁ s' hc hcol) (TOpt.none _) (TStar.nil _)

/-- `[96]` read at `.flowOut` re-reads at `.blockIn` (the twin of `props_linesLift`): the embedded
`s-separate` is `s-separate-lines` in both. -/
lemma TCNsProperties.blockIn_of_flowOut {n : Nat} {s s' : SurfPos} {ev : List Event}
    (h : TCNsProperties n .flowOut s s' ev) : TCNsProperties n .blockIn s s' ev := by
  cases h with
  | tagFirst _ s₁ _ e₁ e₂ ht ho =>
    refine .tagFirst _ s₁ _ e₁ e₂ ht ?_
    cases ho with
    | none => exact .none _
    | some _ _ _ hs =>
      obtain ⟨_, sm, _, ea, eb, hsep, ha⟩ := hs
      exact .some _ _ _ (.mk _ sm _ ea eb hsep ha)
  | anchorFirst _ s₁ _ e₁ e₂ ha ho =>
    refine .anchorFirst _ s₁ _ e₁ e₂ ha ?_
    cases ho with
    | none => exact .none _
    | some _ _ _ hs =>
      obtain ⟨_, sm, _, ea, eb, hsep, ht⟩ := hs
      exact .some _ _ _ (.mk _ sm _ ea eb hsep ht)

/-- The suffix route (the twin of `suffixNodeRoute`): after `...` and its `[79]`, a completed node
is the bare document in `suffixContinue`'s own slot. -/
lemma TLYamlStream.suffixRoute {s s₁ s₂ s₃ : SurfPos} {e : List Event}
    (h : TLYamlStream s s₁ e) (hm : SCDocumentEnd s₁ s₂) (hc : SSLComments s₂ s₃) :
    ∀ sp_m ev_n, TBlockNode 0 .blockIn s₃ sp_m ev_n → SForbiddenFree s₃ sp_m →
      TLYamlStream s sp_m (e ++ .endDocument :: ev_n) :=
  fun sp_m ev_n hb hff => by
    simpa using TLYamlStream.suffixContinue s s₁ s₃ s₃ sp_m sp_m e [.endDocument] ev_n [] h
      (TPlus.mk _ _ _ _ [] (TLDocumentSuffix.mk s₁ s₂ s₃ hm hc) (TStar.nil _))
      (GStar.nil _)
      (TOpt.some _ _ _ (TLAnyDocument.bare _ _ _ (TLBareDocument.mk _ _ _ hb hff))) (TStar.nil _)

/-- `[96]` read at `.blockIn` re-reads at `.blockOut` (the twin of `SCNsProperties_blockIn_to_blockOut`). -/
lemma TCNsProperties.blockOut_of_blockIn {n : Nat} {s s' : SurfPos} {ev : List Event}
    (h : TCNsProperties n .blockIn s s' ev) : TCNsProperties n .blockOut s s' ev := by
  cases h with
  | tagFirst _ s₁ _ e₁ e₂ ht ho =>
    refine .tagFirst _ s₁ _ e₁ e₂ ht ?_
    cases ho with
    | none => exact .none _
    | some _ _ _ hs =>
      obtain ⟨_, sm, _, ea, eb, hsep, ha⟩ := hs
      exact .some _ _ _ (.mk _ sm _ ea eb hsep ha)
  | anchorFirst _ s₁ _ e₁ e₂ ha ho =>
    refine .anchorFirst _ s₁ _ e₁ e₂ ha ?_
    cases ho with
    | none => exact .none _
    | some _ _ _ hs =>
      obtain ⟨_, sm, _, ea, eb, hsep, ht⟩ := hs
      exact .some _ _ _ (.mk _ sm _ ea eb hsep ht)

/-- `[196]` read at `.blockIn` re-reads at `.blockOut` (the twin of `SBlockNode_blockIn_to_blockOut`): a
`:`'s value slot takes the node the `.blockIn` routes build; `[183]`'s `m` absorbs `seq-spaces`' offset. -/
lemma TBlockNode.blockOut_of_blockIn {n : Nat} {s s' : SurfPos} {ev : List Event}
    (h : TBlockNode n .blockIn s s' ev) : TBlockNode n .blockOut s s' ev := by
  have h_ps : ∀ {a b : SurfPos} {e : List Event},
      TOpt (TSeq (TCNsProperties n .blockIn) (Lift (SSeparate n .blockIn))) a b e →
      TOpt (TSeq (TCNsProperties n .blockOut) (Lift (SSeparate n .blockOut))) a b e := fun ho => by
    cases ho with
    | none => exact .none _
    | some _ _ _ hs =>
      obtain ⟨_, sm, _, ea, eb, hp, hsep⟩ := hs
      exact .some _ _ _ (.mk _ sm _ ea eb (TCNsProperties.blockOut_of_blockIn hp) hsep)
  have h_sp : ∀ {a b : SurfPos} {e : List Event},
      TOpt (TSeq (Lift (SSeparate n .blockIn)) (TCNsProperties n .blockIn)) a b e →
      TOpt (TSeq (Lift (SSeparate n .blockOut)) (TCNsProperties n .blockOut)) a b e := fun ho => by
    cases ho with
    | none => exact .none _
    | some _ _ _ hs =>
      obtain ⟨_, sm, _, ea, eb, hsep, hp⟩ := hs
      exact .some _ _ _ (.mk _ sm _ ea eb hsep (TCNsProperties.blockOut_of_blockIn hp))
  cases h with
  | blockLiteral _ _ _ s₁ s₂ _ _ h_sep h_props h_tab h_lit h_end =>
    exact .blockLiteral n .blockOut s s₁ s₂ s' ev h_sep (h_ps h_props) h_tab h_lit h_end
  | blockFolded _ _ _ s₁ s₂ _ _ h_sep h_props h_tab h_fld h_end =>
    exact .blockFolded n .blockOut s s₁ s₂ s' ev h_sep (h_ps h_props) h_tab h_fld h_end
  | blockSeq _ _ m _ s₁ s₂ _ ev1 ev2 h_props h_ssl h_entries =>
    refine .blockSeq n .blockOut (if n = 0 then m else m + 1) s s₁ s₂ s' ev1 ev2 (h_sp h_props) h_ssl ?_
    have heq : seqSpaces n .blockOut + (if n = 0 then m else m + 1) = seqSpaces n .blockIn + m := by
      cases n <;> simp [seqSpaces] <;> omega
    rw [heq]; exact h_entries
  | blockMap _ _ m _ s₁ s₂ _ ev1 ev2 h_props h_ssl h_entries =>
    exact .blockMap n .blockOut m s s₁ s₂ s' ev1 ev2 (h_sp h_props) h_ssl h_entries
  | flowInBlock _ _ _ s₁ s₂ _ _ h_sep h_tab h_flow h_ssl =>
    exact .flowInBlock n .blockOut s s₁ s₂ s' ev h_sep h_tab h_flow h_ssl
  | emptyNode _ _ _ _ h_ssl => exact .emptyNode n .blockOut s s' h_ssl

/-- The last token is a node's last: a scalar, an alias, or a flow collection's close. -/
@[expose] def NodeLast (sc : ScannerState) : Prop :=
  ∃ t, sc.tokens.back? = some t ∧
    (t.val.isNodeBody = true ∨ t.val = .flowSequenceEnd ∨ t.val = .flowMappingEnd)

/-- The last token is a `-` or a `?`: the park of a compact entry (item 685). -/
@[expose] def EntryLast (sc : ScannerState) : Prop :=
  ∃ t, sc.tokens.back? = some t ∧ (t.val = .blockEntry ∨ t.val = .key ∨
    (t.val = .value ∧ sc.implicitValueLine ≠ some sc.line))

/-- `---` leaves its own token last. -/
lemma not_entryLast_docStart (s : ScannerState) : ¬ EntryLast (scanDocumentStart s) := by
  rintro ⟨t, ht, h⟩
  obtain ⟨ends, ds, htk, -, hds⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens s
  have : t = ds := by
    have h2 : (scanDocumentStart s).tokens.toList.getLast? = some ds := by rw [htk]; simp
    have h3 : (scanDocumentStart s).tokens.back? = (scanDocumentStart s).tokens.toList.getLast? := by
      simp [Array.back?, List.getLast?_eq_getElem?]
    rw [h3, h2] at ht; exact (Option.some.inj ht).symm
  subst this
  rw [hds] at h
  rcases h with h | h | ⟨h, -⟩ <;> cases h

/-- `---` leaves no node's last token (item 691). -/
lemma not_nodeLast_docStart (s : ScannerState) : ¬ NodeLast (scanDocumentStart s) := by
  rintro ⟨t, ht, h⟩
  obtain ⟨ends, ds, htk, -, hds⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens s
  have : t = ds := by
    have h2 : (scanDocumentStart s).tokens.toList.getLast? = some ds := by rw [htk]; simp
    have h3 : (scanDocumentStart s).tokens.back? = (scanDocumentStart s).tokens.toList.getLast? := by
      simp [Array.back?, List.getLast?_eq_getElem?]
    rw [h3, h2] at ht; exact (Option.some.inj ht).symm
  subst this
  rw [hds] at h
  rcases h with h | h | h <;> cases h

/-- A property's own token is no node's last (item 691). -/
lemma not_nodeLast_of_prop {s s' : ScannerState} {c : Char}
    (hok : scanNextToken_dispatchContent s c = .ok s') (hc : c = '&' ∨ c = '!') : ¬ NodeLast s' := by
  rintro ⟨t, ht, h⟩
  obtain ⟨t', ht', hpush⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_prop hok hc
  rw [hpush, Array.back?_push] at ht
  obtain rfl := Option.some.inj ht
  simp only at h
  cases t' <;> simp_all [YamlToken.isNodeProperty, YamlToken.isNodeBody]

/-- The last token is a property's: an anchor or a tag (item 698). -/
@[expose] def PropLast (sc : ScannerState) : Prop :=
  ∃ t, sc.tokens.back? = some t ∧ t.val.isNodeProperty = true

/-- The scanner's two checks on a finished run both read `none` (item 771): §9.2's dangling node
(`danglingNodePos?`) and §8.1's floor under an awaited flow node (`underIndentedFlowValuePos?`).  A
landing across a break, and the end of input, have passed both. -/
@[expose] def ParkClear (sc : ScannerState) : Prop :=
  danglingNodePos? sc = none ∧ underIndentedFlowValuePos? sc = none

instance (sc : ScannerState) : Decidable (ParkClear sc) := by unfold ParkClear; exact inferInstance

/-- The last token is a property the scanner reads as dangling, the cursor right behind it on its
line (items 769, 810; `a: b⏎&x`). -/
@[expose] def StayProp (sc : ScannerState) : Prop :=
  PropLast sc ∧ danglingNodePos? sc ≠ none ∧ sc.needIndentCheck = false ∧ sc.simpleKeyAllowed = false

/-- The park's last token ends a node, or is a property the scanner reads as dangling (item 769;
`a: b⏎&x`, the later entry's key under its property).  Reads the token array and the scanner's own
`danglingNodePos?`. -/
@[expose] def FinishedLast (sc : ScannerState) : Prop :=
  NodeLast sc ∨ StayProp sc

/-- A property's own token is last behind its step (item 698). -/
lemma propLast_of_prop {s s' : ScannerState} {c : Char}
    (hok : scanNextToken_dispatchContent s c = .ok s') (hc : c = '&' ∨ c = '!') : PropLast s' := by
  obtain ⟨t', ht', hpush⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_prop hok hc
  exact ⟨_, by rw [hpush, Array.back?_push], ht'⟩

/-- `---` leaves no property's token last (item 737). -/
lemma not_propLast_docStart (s : ScannerState) : ¬ PropLast (scanDocumentStart s) := by
  rintro ⟨t, ht, h⟩
  obtain ⟨ends, ds, htk, -, hds⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens s
  have : t = ds := by
    have h2 : (scanDocumentStart s).tokens.toList.getLast? = some ds := by rw [htk]; simp
    have h3 : (scanDocumentStart s).tokens.back? = (scanDocumentStart s).tokens.toList.getLast? := by
      simp [Array.back?, List.getLast?_eq_getElem?]
    rw [h3, h2] at ht; exact (Option.some.inj ht).symm
  subst this
  rw [hds] at h
  cases h

/-- The last token is an anchor (item 723). -/
@[expose] def AnchorLast (sc : ScannerState) : Prop :=
  ∃ t, sc.tokens.back? = some t ∧ t.val.isAnchorProperty = true

/-- The last token is a tag (item 723). -/
@[expose] def TagLast (sc : ScannerState) : Prop :=
  ∃ t, sc.tokens.back? = some t ∧ t.val.isTagProperty = true

/-- The last two real tokens are properties (item 723): only key reservations stand between them. -/
@[expose] def PropFull (sc : ScannerState) : Prop :=
  ∃ ts t₁ mid t₂, sc.tokens.toList = ts ++ t₁ :: (mid ++ [t₂]) ∧ t₁.val.isNodeProperty = true ∧
    t₂.val.isNodeProperty = true ∧ ∀ m ∈ mid, m.val = .placeholder

/-- What a parked property run says of the scanner's tokens (item 723): one property, its kind's
token last; or two. -/
@[expose] def PropsShape (sc : ScannerState) (sp_p sp_scan : SurfPos) (ev_p : List Event) : Prop :=
  (TCNsAnchorProperty sp_p sp_scan ev_p ∧ AnchorLast sc) ∨ (TCNsTagProperty sp_p sp_scan ev_p ∧ TagLast sc) ∨
    PropFull sc

lemma anchorLast_of_anchor {s s' : ScannerState}
    (hok : scanNextToken_dispatchContent s '&' = .ok s') : AnchorLast s' := by
  obtain ⟨name, h⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_anchor_tokens hok
  exact ⟨_, by rw [h, Array.back?_push], rfl⟩

lemma tagLast_of_tag {s s' : ScannerState}
    (hok : scanNextToken_dispatchContent s '!' = .ok s') : TagLast s' := by
  obtain ⟨handle, suffix, h⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tag_tokens hok
  exact ⟨_, by rw [h, Array.back?_push], rfl⟩

/-- A property pushed behind a property, the stack kept: the run is full. -/
lemma propFull_of_prop {sc s_prep s_ad s' : ScannerState} {c c' : Char} (h_pl : PropLast sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c')))
    (h_ind : s_prep.indents = sc.indents) (h_tok : s_ad.tokens = s_prep.tokens)
    (hok : scanNextToken_dispatchContent s_ad c = .ok s') (hc : c = '&' ∨ c = '!') : PropFull s' := by
  obtain ⟨t₁, hb, h1⟩ := h_pl
  obtain ⟨ts, p, hts⟩ := Array.eq_push_of_size_ne_zero (xs := sc.tokens) (by
    intro h; rw [Array.eq_empty_of_size_eq_zero h] at hb; cases hb)
  rw [hts, Array.back?_push] at hb
  obtain rfl := Option.some.inj hb
  obtain ⟨t₂, h2, hpush⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_prop hok hc
  rcases L4YAML.Proofs.StreamAccum.preprocess_tokens_of_indents_eq h_pre h_ind with h | ⟨q, hq, h⟩
  · exact ⟨ts.toList, p, [], { pos := s_ad.currentPos, val := t₂ }, by rw [hpush, h_tok, h, hts]; simp, h1, h2, by simp⟩
  · exact ⟨ts.toList, p, [q, q], { pos := s_ad.currentPos, val := t₂ }, by rw [hpush, h_tok, h, hts]; simp, h1, h2, by simp [hq]⟩

/-- `-` leaves no node's last token (item 691). -/
lemma not_nodeLast_scanBlockEntry {s s' : ScannerState} (h : scanBlockEntry s = .ok s') : ¬ NodeLast s' := by
  rintro ⟨t, ht, hv⟩
  rw [L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens s s' h] at ht
  simp only [ScannerState.emit, Array.back?_push] at ht
  obtain rfl := Option.some.inj ht
  rcases hv with hv | hv | hv <;> cases hv

/-- `?` leaves no node's last token (item 691). -/
lemma not_nodeLast_scanKey {s s' : ScannerState} (h : scanKey s = .ok s') : ¬ NodeLast s' := by
  rintro ⟨t, ht, hv⟩
  rw [L4YAML.Proofs.DirectiveRuns.scanKey_tokens s s' h] at ht
  simp only [ScannerState.emit, Array.back?_push] at ht
  obtain rfl := Option.some.inj ht
  rcases hv with hv | hv | hv <;> cases hv

/-- A node's own token is not a `-` or a `?`. -/
lemma not_entryLast_of_content {s s' : ScannerState} {c : Char}
    (hok : scanNextToken_dispatchContent s c = .ok s') : ¬ EntryLast s' := by
  rintro ⟨t, ht, h⟩
  obtain ⟨t', ht', hpush⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_node hok
  rw [hpush, Array.back?_push] at ht
  obtain rfl := Option.some.inj ht
  rcases h with h | h | ⟨h, -⟩ <;> (simp only at h; subst h; rcases ht' with h' | h' <;> cases h')

/-- Off the two property characters the content dispatch leaves a node's last token. -/
lemma nodeLast_of_content {s s' : ScannerState} {c : Char}
    (hok : scanNextToken_dispatchContent s c = .ok s') (h_amp : c ≠ '&') (h_bang : c ≠ '!') : NodeLast s' := by
  obtain ⟨t, ht, h⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push hok h_amp h_bang
  exact ⟨_, by rw [h, Array.back?_push], .inl ht⟩

/-- A flow indicator that leaves depth 0 from inside a collection is its close. -/
lemma nodeLast_of_flowClose {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s'))
    (h_in : 0 < s.flowLevel) (h0 : s'.flowLevel = 0) : NodeLast s' := by
  replace h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · have hs := Option.some.inj (Except.ok.inj h); subst hs
    rw [L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel] at h0; omega
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · have hs := Option.some.inj (Except.ok.inj h); subst hs
            exact ⟨_, by rw [L4YAML.Proofs.StreamAccum.scanFlowSequenceEnd_tokens, Array.back?_push], .inr (.inl rfl)⟩
    · split at h
      · have hs := Option.some.inj (Except.ok.inj h); subst hs
        rw [L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel] at h0; omega
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · have hs := Option.some.inj (Except.ok.inj h); subst hs
                exact ⟨_, by rw [L4YAML.Proofs.StreamAccum.scanFlowMappingEnd_tokens, Array.back?_push], .inr (.inr rfl)⟩
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i s_fe hfe
                have hs := Option.some.inj (Except.ok.inj h); subst hs
                rw [L4YAML.Proofs.ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ hfe] at h0; omega
          · simp at h

/-- The scanner sits behind a `---` it has just scanned: the marker's token is the last one, the
marker is on the cursor's line, the indent stack is unwound to its base, and the cursor is past the marker
(off column 0: item 606, 115 of 115). -/
@[expose] def MarkerLine (sc : ScannerState) : Prop :=
  L4YAML.Proofs.FlowAdjacency.LastTokenReal sc.tokens ∧ sc.docStartLine = some sc.line ∧
    (sc.currentIndent ≤ -1 ∨ sc.indents.size ≤ 1) ∧ sc.col ≠ 0

/-- `scanDocumentStart` leaves the scanner behind its marker. -/
lemma MarkerLine.of_docStart {s_prep : ScannerState} {sp : SurfPos} {rest : List Char}
    (hcorr : ScannerSurfCorr s_prep sp) (hchars : sp.chars = '-' :: '-' :: '-' :: rest)
    (hcol : sp.col = 0) (h_nic : s_prep.needIndentCheck = false) :
    MarkerLine (scanDocumentStart s_prep) := by
  refine ⟨(L4YAML.Proofs.StreamAccum.scanDocumentStart_park_facts s_prep sp hcorr rest hchars hcol h_nic).2.1,
    L4YAML.Proofs.StreamAccum.scanDocumentStart_docStartLine s_prep, ?_, ?_⟩
  rotate_left
  · obtain ⟨sp', hde, hc'⟩ := L4YAML.Proofs.StructureProduction.scanDocumentStart_prod s_prep sp hcorr rest hchars hcol
    rw [← hc'.col_eq]
    cases hde
    simp
  have hi := L4YAML.Proofs.DocStartLiveInv.scanDocumentStart_indents s_prep
  unfold ScannerState.currentIndent
  rw [hi]
  exact L4YAML.Proofs.PreprocessIndentStable.unwindIndents_terminal s_prep (-1)

/-- A stream owed under the `[206]` premise of its end, read off the scanner state (the twin of
`DocStream (DocFree sc)`): a bare document's route pays `SForbiddenFree` from it. -/
abbrev TDocStream (sp_start : SurfPos) (sc : ScannerState) : SurfPos → List Event → Prop :=
  fun e ev => ForbiddenFree.DocFree sc e → TLYamlStream sp_start e ev

/-- A stream owed under the `[206]` premise read from a surface position `a` (what a route frozen
across steps holds: `a` is a position its state already has). -/
abbrev TFreeStream (sp_start a : SurfPos) : SurfPos → List Event → Prop :=
  fun e ev => SForbiddenFree a e → TLYamlStream sp_start e ev

/-- A separator's head is no `[206]`. -/
lemma sepHead_not_forbidden {a : SurfPos} (h : SepHead a) : ¬ SCForbidden ⟨a.chars, 0⟩ := by
  intro hf
  generalize hq : a.chars = l at hf
  unfold SepHead at h
  cases hf with
  | directivesEnd rest _ => rw [hq] at h; simp at h
  | documentEnd rest _ => rw [hq] at h; simp at h

/-- A cursor at neither `-` nor `.` is at no document marker. -/
lemma not_boundary_of_peek {s : ScannerState} {c : Char} (h_pk : s.peek? = some c)
    (h1 : c ≠ '-') (h2 : c ≠ '.') : atDocumentBoundary s = false := by
  cases hb : atDocumentBoundary s with
  | false => rfl
  | true =>
    exfalso
    have h0 : s.peekAt? 0 = s.peek? := rfl
    unfold atDocumentBoundary atDocumentStart atDocumentEnd at hb
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
    rcases hb with ⟨⟨⟨⟨-, ha⟩, -⟩, -⟩, -⟩ | ⟨⟨⟨⟨-, ha⟩, -⟩, -⟩, -⟩ <;>
      · rw [h0, h_pk] at ha
        first | exact h1 (Option.some.inj ha) | exact h2 (Option.some.inj ha)

/-- A cursor at a bracket is at no document marker. -/
lemma not_boundary_of_bracket {s : ScannerState} {c : Char} (h_pk : s.peek? = some c)
    (hc : c = '[' ∨ c = '{') : atDocumentBoundary s = false := by
  cases hb : atDocumentBoundary s with
  | false => rfl
  | true =>
    exfalso
    have h0 : s.peekAt? 0 = s.peek? := rfl
    unfold atDocumentBoundary atDocumentStart atDocumentEnd at hb
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
    rcases hb with ⟨⟨⟨⟨-, ha⟩, -⟩, -⟩, -⟩ | ⟨⟨⟨⟨-, ha⟩, -⟩, -⟩, -⟩ <;>
      (rw [h0, h_pk] at ha; rcases hc with rfl | rfl <;> cases ha)

/-- A white run is empty or opens on a separator. -/
lemma whites_shape {a b : SurfPos} (h : GStar SSWhite a b) : a = b ∨ SepHead a := by
  cases h with
  | nil => exact .inl rfl
  | cons _ _ _ hw _ => exact .inr (sswhite_head hw)

/-- **The premise at a preprocess landing pays it at the state before**: the walk to the landing is
`[206]`-free. -/
lemma docFree_of_landing {sc s_prep : ScannerState} {c : Char} {sp sp_prep e : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hpre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hc : ScannerSurfCorr s_prep sp_prep) (hf : SForbiddenFree sp_prep e) :
    ForbiddenFree.DocFree sc e := by
  obtain ⟨sp₁, hc₁, h⟩ := ForbiddenFree.scanNextToken_preprocess_forbiddenFree hcorr hpre
  obtain rfl := ScannerSurfCorr_unique hc₁ hc
  exact ForbiddenFree.DocFree.of_span hcorr (h _ hf)

/-- **A route reads the premise at its document's start** `a`, between the cursor and the landing:
`a` is the landing, which is no marker, or heads a separator. -/
lemma docFree_read {sc s_prep : ScannerState} {sp sp_prep a e : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hc : ScannerSurfCorr s_prep sp_prep)
    (hnb : s_prep.col = 0 → atDocumentBoundary s_prep = false)
    (ha : a.chars <:+ sp.chars) (hs : a = sp_prep ∨ SepHead a)
    (h : ForbiddenFree.DocFree sc e) : SForbiddenFree a e := by
  obtain ⟨p, hp⟩ := ha
  refine h.restrict hcorr hp.symm fun h0 => ?_
  rcases hs with rfl | hs
  · exact ForbiddenFree.not_sCForbidden_of_boundary_false hc
      (by have := hnb (hc.col_eq ▸ h0); unfold atDocumentBoundary at this; simp [this]) h0
  · exact sepHead_not_forbidden hs

/-- The same reading off the landing's own premise. -/
lemma free_of_landing {sc s_prep : ScannerState} {c : Char} {sp sp_prep a e : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hpre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hc : ScannerSurfCorr s_prep sp_prep)
    (ha : a.chars <:+ sp.chars) (hs : a = sp_prep ∨ SepHead a)
    (hf : SForbiddenFree sp_prep e) : SForbiddenFree a e := by
  rcases hs with rfl | hs
  · exact hf
  · obtain ⟨p, hp⟩ := ha
    exact (docFree_of_landing hcorr hpre hc hf).restrict hcorr hp.symm fun _ => sepHead_not_forbidden hs

/-- What follows a `---`, its node not yet read as `[207]` (the twin of `pendingDocStart`'s slot on
the S side): the bare document's `[206]` premise is paid where the route is born. -/
@[expose] def TLExplicitOpen : TRel :=
  TAlt (TBlockNode 0 .blockIn) (TSeq (Lift SENode) (Lift SSLComments))

/-- A `---`'s content slot, its node read as `[207]` over a `[206]`-free span (the twin of
`docContent_of_free`). -/
lemma TLExplicitOpen.body {s e : SurfPos} {ev : List Event} (hf : SForbiddenFree s e) :
    TLExplicitOpen s e ev → TLExplicitBody s e ev
  | .left _ _ _ h => .left _ _ _ (.mk _ _ _ h hf)
  | .right _ _ _ h => .right _ _ _ h

/-- The twin of `PendingNode` at the four stream-level parks.  Indices: the directive flag (S's
`b`), the closed stream's end `sp_block`, the scanner's `sp_scan`, the closed trace `ev_c`, the
open events `ev_o`, the pending handles `p` (newest first). -/
inductive TPendingNodeF (P : SurfPos → List Event → Prop) (sp_start : SurfPos) (sc : ScannerState) :
    Bool → SurfPos → SurfPos → List Event → List Event → List String → Prop where
  /-- Nothing open, at a block-context line start: no event, no handle.  The park is the stream's
  seed (the twin of `noPending.h_nodoc`): `[202]*` alone behind it, the closed trace empty. -/
  | noPending (sp : SurfPos) (ev_c : List Event) (h_col : sp.col = 0)
      (h_nodoc : SLDocumentPrefix sp_start sp) (h_nil : ev_c = [])
      (h_dir : sc.allowDirectives = true) (h_key : sc.simpleKeyAllowed = true)
      (h_top : sc.currentIndent < 0) (h_nic : sc.needIndentCheck = true) :
      TPendingNodeF P sp_start sc false sp sp ev_c [] []
  /-- `...` scanned: `endDocument` is open, awaiting `[79]`. -/
  | pendingDocEnd (sp_block sp_scan : SurfPos) (ev_c : List Event)
      (h_marker : SCDocumentEnd sp_block sp_scan)
      (h_line : L4YAML.Proofs.LineOpenGuard.LineTailSuffix sp_scan.chars)
      (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc)
      (h_dir : sc.allowDirectives = true) (h_key : sc.simpleKeyAllowed = true)
      (h_top : sc.currentIndent < 0) :
      TPendingNodeF P sp_start sc false sp_block sp_scan ev_c [.endDocument] []
  /-- A directive run since `sp_block`: no event yet; closed by `[79]` it is `[82]+` with the
  pending handles' declarations in textual order (`p` is newest first), at most one of them `%YAML`
  and none while the scanner's `seenYamlDirective` is down (`TDirAcc`, item 675); `h_ready` is where
  the run was allowed to start (the seed, or behind a `...`). -/
  | pendingDirective (sp_block sp_scan : SurfPos) (ev_c : List Event) (p : List String)
      (h_ready : TDirReady sp_start sp_block ev_c)
      (h_dir_acc : ∀ sp_mid, SSLComments sp_scan sp_mid →
        TDirAcc sc.seenYamlDirective sp_block sp_mid (p.reverse.map .declareTag))
      (h_top : sc.currentIndent < 0) :
      TPendingNodeF P sp_start sc true sp_block sp_scan ev_c [] p
  /-- `---` scanned: `beginDocument` and the declarations are open; the body closes the
  document into the stream (the twin of `h_doc_route`, a route not a document). -/
  | pendingDocStart (sp_block sp_scan : SurfPos) (ev_c ed : List Event)
      (h_doc_route : ∀ sp_end eb, TLExplicitOpen sp_scan sp_end eb →
        P sp_end (ev_c ++ .beginDocument :: ed ++ eb))
      (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc 0)
      (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc)
      (h_nodir : sc.allowDirectives = false)
      (h_mark : MarkerLine sc)
      (h_top : sc.currentIndent < 0)
      (h_ent : ¬ EntryLast sc)
      (h_nl : ¬ NodeLast sc)
      (h_npl : ¬ PropLast sc) :
      TPendingNodeF P sp_start sc false sp_block sp_scan ev_c (.beginDocument :: ed) []
  /-- A content node parked (the twin of `pendingContent.h_closable`, item 528): `ev_o` is the open
  document's events so far, the node's own included; `[79]` from `sp_gram` closes it into the stream. -/
  | pendingContent (sp_block sp_scan sp_gram : SurfPos) (ev_c ev_o : List Event)
      (h_closable : ParkClear sc → ∀ sp_mid, SSLComments sp_gram sp_mid →
        P sp_mid (ev_c ++ ev_o))
      (h_run : GStar SSWhite sp_gram sp_scan)
      (h_gate : sp_gram = sp_scan → sc.col ≠ 0 →
        ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk sc ∧ sc.peek? = some '#'))
      (h_off : 0 < sc.offset)
      (h_nodir : sc.allowDirectives = false)
      (h_last : FinishedLast sc) :
      TPendingNodeF P sp_start sc false sp_block sp_scan ev_c ev_o []
  /-- A property run parked before its node (the twin of `pendingProps.h_route`): the run's events
  `ev_p` are already in the open trace; the node they decorate carries them. -/
  | pendingProps (sp_block sp_scan sp_node sp_p : SurfPos) (n : Nat) (ev_c ev_o ev_p : List Event)
      (h_sep : SSeparate n .flowOut sp_node sp_p)
      (h_props : TCNsProperties n .flowOut sp_p sp_scan ev_p)
      (h_route : ∀ sp_m ev_n, TBlockNode n .blockIn sp_node sp_m ev_n →
        P sp_m (ev_c ++ ev_o ++ ev_n))
      (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc n)
      (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc)
      (h_nodir : sc.allowDirectives = false)
      (h_top : n = 0 → sc.currentIndent < 0)
      (h_ent : ¬ EntryLast sc)
      (h_tab : TopTabOk n sp_node sp_p)
      (h_nl : ¬ NodeLast sc)
      (h_pl : PropLast sc)
      (h_shape : PropsShape sc sp_p sp_scan ev_p)
      (h_ceil : L4YAML.Proofs.PreprocessIndentStable.IndentCeil sc n) :
      TPendingNodeF P sp_start sc false sp_block sp_scan ev_c (ev_o ++ ev_p) []
  /-- A `-` parked (the twin of `pendingBlock.h_close`): the entry's node, indented, closes it. -/
  | pendingBlock (sp_block sp_scan : SurfPos) (n : Nat) (ev_c ev_o : List Event)
      (h_close : ∀ sp_mid ev_n, TBlockIndented n .blockIn sp_scan sp_mid ev_n →
        P sp_mid (ev_c ++ ev_o ++ ev_n))
      (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc (n + 1))
      (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc)
      (h_nodir : sc.allowDirectives = false)
      (h_col : sp_scan.col = n + 1)
      (h_sk : sc.simpleKeyAllowed = true)
      (h_nl : ¬ NodeLast sc)
      (h_dash : ∃ t, sc.tokens.back? = some t ∧ t.val = .blockEntry ∧ t.pos.col = n)
      (h_ceil : L4YAML.Proofs.PreprocessIndentStable.IndentCeil sc (n + 1)) :
      TPendingNodeF P sp_start sc false sp_block sp_scan ev_c ev_o []
  /-- A `:` parked (the twin of `pendingMapValue.h_close`): the value node closes it. -/
  | pendingMapValue (sp_block sp_scan : SurfPos) (n : Nat) (ev_c ev_o : List Event)
      (h_close : ∀ sp_mid ev_n, TBlockNode (n + 1) .blockOut sp_scan sp_mid ev_n →
        P sp_mid (ev_c ++ ev_o ++ ev_n))
      (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc (n + 1))
      (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc)
      (h_nodir : sc.allowDirectives = false)
      (h_ent : ¬ EntryLast sc)
      (h_nl : ¬ NodeLast sc)
      (h_npl : ¬ PropLast sc)
      (h_ceil : L4YAML.Proofs.PreprocessIndentStable.IndentCeil sc (n + 1)) :
      TPendingNodeF P sp_start sc false sp_block sp_scan ev_c ev_o []
  /-- A `?` parked: the key's node, indented, closes it (`[191]`), so a compact collection does too;
  the park stands one column right of the `?` and takes a simple key. -/
  | pendingKey (sp_block sp_scan : SurfPos) (n : Nat) (ev_c ev_o : List Event)
      (h_close : ∀ sp_mid ev_n, TBlockIndented n .blockOut sp_scan sp_mid ev_n →
        P sp_mid (ev_c ++ ev_o ++ ev_n))
      (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc (n + 1))
      (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc)
      (h_nodir : sc.allowDirectives = false)
      (h_col : sp_scan.col = n + 1)
      (h_sk : sc.simpleKeyAllowed = true)
      (h_nl : ¬ NodeLast sc)
      (h_ceil : L4YAML.Proofs.PreprocessIndentStable.IndentCeil sc (n + 1)) :
      TPendingNodeF P sp_start sc false sp_block sp_scan ev_c ev_o []
  /-- Content inside a compact entry (the twin of `pendingBlockContent.h_closable`). -/
  | pendingBlockContent (sp_block sp_scan sp_gram : SurfPos) (n : Nat) (ev_c ev_o : List Event)
      (h_closable : ParkClear sc → ∀ sp_mid, SSLComments sp_gram sp_mid →
        P sp_mid (ev_c ++ ev_o))
      (h_closable_entry : ParkClear sc → ∀ sp_mid, SSLComments sp_gram sp_mid →
        ∀ sp_end ev_n, TCompactSeqTail n sp_mid sp_end ev_n →
          P sp_end (ev_c ++ ev_o ++ ev_n))
      (h_run : GStar SSWhite sp_gram sp_scan)
      (h_gate : sp_gram = sp_scan → sc.col ≠ 0 →
        ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk sc ∧ sc.peek? = some '#'))
      (h_off : 0 < sc.offset)
      (h_nodir : sc.allowDirectives = false)
      (h_last : NodeLast sc) :
      TPendingNodeF P sp_start sc false sp_block sp_scan ev_c ev_o []

/-- The parks whose bottom is the stream: every conclusion closes the stream. -/
abbrev TPendingNode (sp_start : SurfPos) (sc : ScannerState) :=
  TPendingNodeF (TDocStream sp_start sc) sp_start sc

/-- The park family is monotone in its bottom: every conclusion is mapped. -/
lemma TPendingNodeF.imp {P Q : SurfPos → List Event → Prop} {sp_start sp_block sp_scan : SurfPos}
    {sc : ScannerState} {b : Bool} {ev_c ev_o : List Event} {p : List String}
    (h : ∀ sp ev, P sp ev → Q sp ev)
    (hP : TPendingNodeF P sp_start sc b sp_block sp_scan ev_c ev_o p) :
    TPendingNodeF Q sp_start sc b sp_block sp_scan ev_c ev_o p := by
  cases hP with
  | noPending _ _ h1 h2 h3 h4 h5 h6 h7 => exact .noPending _ _ h1 h2 h3 h4 h5 h6 h7
  | pendingDocEnd _ _ _ h1 h2 h3 h4 h5 h6 => exact .pendingDocEnd _ _ _ h1 h2 h3 h4 h5 h6
  | pendingDirective _ _ _ _ h1 h2 h3 => exact .pendingDirective _ _ _ _ h1 h2 h3
  | pendingDocStart _ _ _ ed h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    exact .pendingDocStart _ _ _ ed (fun _ _ x => h _ _ (h1 _ _ x)) h2 h3 h4 h5 h6 h7 h8 h9
  | pendingContent _ _ sg _ _ h1 h2 h3 h4 h5 h6 =>
    exact .pendingContent _ _ sg _ _ (fun hn _ x => h _ _ (h1 hn _ x)) h2 h3 h4 h5 h6
  | pendingProps _ _ sn sq n _ eo ep h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact .pendingProps _ _ sn sq n _ eo ep h1 h2 (fun _ _ x => h _ _ (h3 _ _ x)) h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | pendingBlock _ _ n _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    exact .pendingBlock _ _ n _ _ (fun _ _ x => h _ _ (h1 _ _ x)) h2 h3 h4 h5 h6 h7 h8 h9
  | pendingMapValue _ _ n _ _ h1 h2 h3 h4 h5 h6 h7 h8 =>
    exact .pendingMapValue _ _ n _ _ (fun _ _ x => h _ _ (h1 _ _ x)) h2 h3 h4 h5 h6 h7 h8
  | pendingKey _ _ n _ _ h1 h2 h3 h4 h5 h6 h7 h8 =>
    exact .pendingKey _ _ n _ _ (fun _ _ x => h _ _ (h1 _ _ x)) h2 h3 h4 h5 h6 h7 h8
  | pendingBlockContent _ _ sg n _ _ h1 h2 h3 h4 h5 h6 h7 =>
    exact .pendingBlockContent _ _ sg n _ _ (fun hn _ x => h _ _ (h1 hn _ x))
      (fun hn _ x _ _ ht => h _ _ (h2 hn _ x _ _ ht)) h3 h4 h5 h6 h7

namespace TPendingNode

/-- The close (the twin of `PendingNode.close_with_ssl` at these parks) over any bottom a plain
stream reaches: `[79]` from the park closes the open events into the park's bottom.  A directive
run (`true`) does not close this way. -/
lemma closeF_guard {P : SurfPos → List Event → Prop} {sp_start sp_block sp_scan sp_mid : SurfPos}
    {sc : ScannerState} {ev_c ev_o : List Event} {p : List String}
    (h_plain : ∀ sp ev, TLYamlStream sp_start sp ev → P sp ev)
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev_o p)
    (hP : TPendingNodeF P sp_start sc false sp_block sp_scan ev_c ev_o p)
    (h_dn : FinishedLast sc → ParkClear sc)
    (h_ssl : SSLComments sp_scan sp_mid) :
    P sp_mid (ev_c ++ ev_o) := by
  cases hP with
  | noPending _ _ h_col => exact h_plain _ _ (by simpa using TLYamlStream.extendComments hS.stream h_col h_ssl)
  | pendingDocEnd _ _ _ h_marker _ _ => exact h_plain _ _ (TLYamlStream.closeSuffix hS.stream h_marker h_ssl)
  | pendingDocStart _ _ _ ed h_route =>
    simpa using h_route sp_mid [] (TAlt.right _ _ _ (TSeq.mk _ _ _ [] [] ⟨GEps.mk _, rfl⟩ ⟨h_ssl, rfl⟩))
  | pendingContent _ _ _ _ _ h_closable h_run _ _ _ h_last =>
    exact h_closable (h_dn h_last) sp_mid (white_prepend_SSLComments h_run h_ssl)
  | pendingProps _ _ _ _ n _ _ ev_p h_sep h_props h_route _ _ _ _ _ h_tab =>
    simpa using h_route sp_mid ev_p
      (TBlockNode.flowInBlock n .blockIn _ _ _ _ ev_p h_sep h_tab (TFlowNode.propsEmpty n .flowOut _ _ ev_p h_props) h_ssl)
  | pendingBlock _ _ n _ _ h_close =>
    simpa using h_close sp_mid [] (TBlockIndented.empty n .blockIn _ _ h_ssl)
  | pendingMapValue _ _ n _ _ h_close =>
    simpa using h_close sp_mid [] (TBlockNode.emptyNode (n + 1) .blockOut _ _ h_ssl)
  | pendingKey _ _ n _ _ h_close =>
    simpa using h_close sp_mid [] (TBlockIndented.empty n .blockOut _ _ h_ssl)
  | pendingBlockContent _ _ _ _ _ _ h_closable _ h_run _ _ _ h_last =>
    exact h_closable (h_dn (.inl h_last)) sp_mid (white_prepend_SSLComments h_run h_ssl)

/-- `closeF_guard` where §9.2's check passed at the park. -/
lemma closeF {P : SurfPos → List Event → Prop} {sp_start sp_block sp_scan sp_mid : SurfPos}
    {sc : ScannerState} {ev_c ev_o : List Event} {p : List String}
    (h_plain : ∀ sp ev, TLYamlStream sp_start sp ev → P sp ev)
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev_o p)
    (hP : TPendingNodeF P sp_start sc false sp_block sp_scan ev_c ev_o p)
    (h_dn : ParkClear sc)
    (h_ssl : SSLComments sp_scan sp_mid) :
    P sp_mid (ev_c ++ ev_o) := closeF_guard h_plain hS hP (fun _ => h_dn) h_ssl

/-- `closeF_guard` at a park whose last token is no node's: the guard is not asked. -/
lemma closeF_open {P : SurfPos → List Event → Prop} {sp_start sp_block sp_scan sp_mid : SurfPos}
    {sc : ScannerState} {ev_c ev_o : List Event} {p : List String}
    (h_plain : ∀ sp ev, TLYamlStream sp_start sp ev → P sp ev)
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev_o p)
    (hP : TPendingNodeF P sp_start sc false sp_block sp_scan ev_c ev_o p)
    (h_nl : ¬ FinishedLast sc)
    (h_ssl : SSLComments sp_scan sp_mid) :
    P sp_mid (ev_c ++ ev_o) := closeF_guard h_plain hS hP (fun h => absurd h h_nl) h_ssl

/-- `closeF` at the scanner's park: the stream, owed under the `[206]` premise of its end. -/
lemma close_with_ssl {sp_start sp_block sp_scan sp_mid : SurfPos} {sc : ScannerState}
    {ev_c ev_o : List Event} {p : List String}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev_o p)
    (hP : TPendingNode sp_start sc false sp_block sp_scan ev_c ev_o p)
    (h_dn : ParkClear sc)
    (h_ssl : SSLComments sp_scan sp_mid) :
    TDocStream sp_start sc sp_mid (ev_c ++ ev_o) :=
  closeF (fun _ _ h _ => h) hS hP h_dn h_ssl

/-- At the stream's end with nothing pending: the tokens' events ARE the stream's trace. -/
lemma total {sp_start sp_block sp_scan sp_mid : SurfPos} {sc : ScannerState}
    {ev_c ev_o : List Event}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev_o [])
    (hP : TPendingNode sp_start sc false sp_block sp_scan ev_c ev_o [])
    (h_dn : ParkClear sc)
    (h_ssl : SSLComments sp_scan sp_mid) (h_df : ForbiddenFree.DocFree sc sp_mid) :
    TLYamlStream sp_start sp_mid (tokenEvents sc.tokens) := by
  rw [hS.total]; exact close_with_ssl hS hP h_dn h_ssl h_df

/-- `Option.toList` is its own reverse. -/
lemma option_toList_reverse {α : Type} (o : Option α) : o.toList.reverse = o.toList := by
  cases o <;> rfl

/-- The seed's `[202]` grows by the park's `[79]` landing. -/
lemma prefix_extend {s sp sp' : SurfPos} (hp : SLDocumentPrefix s sp)
    (h_col : sp.col = 0) (h : SSLComments sp sp') : SLDocumentPrefix s sp' := by
  have hc := SSLComments_to_GStar sp sp' h h_col
  cases hp with
  | comments _ _ h₁ => exact .comments _ _ (GStar_trans h₁ hc)
  | bom _ _ _ h₁ => exact .bom _ _ _ (GStar_trans h₁ hc)

/-- **`%`** at the seed's park (the twin of `accum_structural_pending`'s directive arm from
`noPending`): the run opens at the landing `sp_prep`, the stream is extended over the landing, the
handle (if named) is pending, no event; the run is ready by `[202]*` alone (`h_nodoc`).  Stated at
the preprocessed state `s_prep`. -/
lemma directive_step_noPending {sp_start sp sp_prep : SurfPos} {s_prep s' : ScannerState}
    (hS : TSLYamlStream sp_start s_prep sp [] [] []) (h_col : sp.col = 0)
    (h_nodoc : SLDocumentPrefix sp_start sp)
    (h_pre : SSLComments sp sp_prep)
    (hcorr : ScannerSurfCorr s_prep sp_prep) (hpeek : s_prep.peek? = some '%')
    (hok : scanDirective s_prep = .ok s') (h_top : s_prep.currentIndent < 0) :
    ∃ sp', ScannerSurfCorr s' sp' ∧
      TSLYamlStream sp_start s' sp_prep [] [] (declaredHandle (span sp_prep sp')).toList ∧
      TPendingNode sp_start s' true sp_prep sp' [] [] (declaredHandle (span sp_prep sp')).toList := by
  obtain ⟨sp', hsd, hcorr', hbrk, new, htoks, hgo, hstable⟩ :=
    scanDirective_trace s_prep sp_prep hcorr hpeek s' hok
  have hS' : TSLYamlStream sp_start s' sp [] [] (declaredHandle (span sp_prep sp')).toList := by
    simpa using hS.push htoks (hgo [])
  refine ⟨sp', hcorr', ⟨TLYamlStream.extendComments hS'.stream h_col h_pre, hS'.events⟩, ?_⟩
  have h_top' : s'.currentIndent < 0 := by
    rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq
      (L4YAML.Proofs.StaleCursorFloor.scanDirective_line_ind hpeek hok).2]; exact h_top
  refine TPendingNodeF.pendingDirective _ _ _ _
    (.seed _ (prefix_extend h_nodoc h_col h_pre)) (fun sp_mid hssl => ?_) h_top'
  have := hstable sp_mid (List.IsSuffix.length_le (sslComments_suffix hssl))
  simpa [option_toList_reverse] using TDirAcc.one (⟨scannedDirective_toSL hsd hbrk hssl, by rw [this]⟩ :
    TLDirective sp_prep sp_mid ((declaredHandle (span sp_prep sp')).toList.map .declareTag))
    (fun h => ((scanDirective_yamlFlag s_prep sp_prep hcorr hpeek s' hok).1 h).2)

/-- **`%`** behind a `...` (the twin of `PendingNode.dirRoute`'s `pendingDocEnd` arm): the `[205]`
closes into the stream over the landing, the run opens there and is ready by that suffix. -/
lemma directive_step_docEnd {sp_start sp_block sp_scan sp_prep : SurfPos} {s_prep s' : ScannerState}
    {ev_c : List Event}
    (hS : TSLYamlStream sp_start s_prep sp_block ev_c [.endDocument] [])
    (h_marker : SCDocumentEnd sp_block sp_scan)
    (h_pre : SSLComments sp_scan sp_prep)
    (hcorr : ScannerSurfCorr s_prep sp_prep) (hpeek : s_prep.peek? = some '%')
    (hok : scanDirective s_prep = .ok s') (h_top : s_prep.currentIndent < 0) :
    ∃ sp', ScannerSurfCorr s' sp' ∧
      TSLYamlStream sp_start s' sp_prep (ev_c ++ [.endDocument]) []
        (declaredHandle (span sp_prep sp')).toList ∧
      TPendingNode sp_start s' true sp_prep sp' (ev_c ++ [.endDocument]) []
        (declaredHandle (span sp_prep sp')).toList := by
  obtain ⟨sp', hsd, hcorr', hbrk, new, htoks, hgo, hstable⟩ :=
    scanDirective_trace s_prep sp_prep hcorr hpeek s' hok
  have hS' : TSLYamlStream sp_start s' sp_block ev_c [.endDocument]
      (declaredHandle (span sp_prep sp')).toList := by
    simpa using hS.push htoks (hgo [])
  refine ⟨sp', hcorr', ⟨TLYamlStream.closeSuffix hS'.stream h_marker h_pre, by simpa using hS'.events⟩, ?_⟩
  have h_top' : s'.currentIndent < 0 := by
    rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq
      (L4YAML.Proofs.StaleCursorFloor.scanDirective_line_ind hpeek hok).2]; exact h_top
  refine TPendingNodeF.pendingDirective _ _ _ _
    (.suffix sp_block sp_prep _ ev_c _ hS.stream
      (TPlus.mk _ _ _ _ [] (TLDocumentSuffix.mk sp_block sp_scan sp_prep h_marker h_pre) (TStar.nil _))
      (GStar.nil _)) (fun sp_mid hssl => ?_) h_top'
  have := hstable sp_mid (List.IsSuffix.length_le (sslComments_suffix hssl))
  simpa [option_toList_reverse] using TDirAcc.one (⟨scannedDirective_toSL hsd hbrk hssl, by rw [this]⟩ :
    TLDirective sp_prep sp_mid ((declaredHandle (span sp_prep sp')).toList.map .declareTag))
    (fun h => ((scanDirective_yamlFlag s_prep sp_prep hcorr hpeek s' hok).1 h).2)

/-- **`%`** inside a run: the run grows at its end, the handle (if named) joins the pending list. -/
lemma directive_step_run {sp_start sp_block sp_scan sp_prep : SurfPos} {s_prep s' : ScannerState}
    {ev_c : List Event} {p : List String}
    (hS : TSLYamlStream sp_start s_prep sp_block ev_c [] p)
    (h_ready : TDirReady sp_start sp_block ev_c)
    (h_acc : ∀ sp_mid, SSLComments sp_scan sp_mid →
      TDirAcc s_prep.seenYamlDirective sp_block sp_mid (p.reverse.map .declareTag))
    (h_pre : SSLComments sp_scan sp_prep)
    (hcorr : ScannerSurfCorr s_prep sp_prep) (hpeek : s_prep.peek? = some '%')
    (hok : scanDirective s_prep = .ok s') (h_top : s_prep.currentIndent < 0) :
    ∃ sp', ScannerSurfCorr s' sp' ∧
      TSLYamlStream sp_start s' sp_block ev_c [] ((declaredHandle (span sp_prep sp')).toList ++ p) ∧
      TPendingNode sp_start s' true sp_block sp' ev_c [] ((declaredHandle (span sp_prep sp')).toList ++ p) := by
  obtain ⟨sp', hsd, hcorr', hbrk, new, htoks, hgo, hstable⟩ :=
    scanDirective_trace s_prep sp_prep hcorr hpeek s' hok
  refine ⟨sp', hcorr', by simpa using hS.push htoks (hgo p), ?_⟩
  have h_top' : s'.currentIndent < 0 := by
    rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq
      (L4YAML.Proofs.StaleCursorFloor.scanDirective_line_ind hpeek hok).2]; exact h_top
  refine TPendingNodeF.pendingDirective _ _ _ _ h_ready (fun sp_mid hssl => ?_) h_top'
  have := hstable sp_mid (List.IsSuffix.length_le (sslComments_suffix hssl))
  simpa [option_toList_reverse, List.reverse_append] using
    (h_acc sp_prep h_pre).snoc (⟨scannedDirective_toSL hsd hbrk hssl, by rw [this]⟩ :
      TLDirective sp_prep sp_mid ((declaredHandle (span sp_prep sp')).toList.map .declareTag))
      (scanDirective_yamlFlag s_prep sp_prep hcorr hpeek s' hok).1
      (scanDirective_yamlFlag s_prep sp_prep hcorr hpeek s' hok).2

/-- Where a `%` may be taken, by the park it lands behind: the seed, a `...`, or a run already open.
The indices are the run's start, the closed trace before it and the handles pending in it. -/
inductive DirectivePark (sp_start : SurfPos) (s_prep : ScannerState) (sp_prep : SurfPos) :
    SurfPos → List Event → List String → Prop where
  | seed (sp : SurfPos) (hS : TSLYamlStream sp_start s_prep sp [] [] []) (h_col : sp.col = 0)
      (h_nodoc : SLDocumentPrefix sp_start sp) (h_pre : SSLComments sp sp_prep) :
      DirectivePark sp_start s_prep sp_prep sp_prep [] []
  | docEnd (sp_block sp_scan : SurfPos) (ev_c : List Event)
      (hS : TSLYamlStream sp_start s_prep sp_block ev_c [.endDocument] [])
      (h_marker : SCDocumentEnd sp_block sp_scan) (h_pre : SSLComments sp_scan sp_prep) :
      DirectivePark sp_start s_prep sp_prep sp_prep (ev_c ++ [.endDocument]) []
  | run (sp_block sp_scan : SurfPos) (ev_c : List Event) (p : List String)
      (hS : TSLYamlStream sp_start s_prep sp_block ev_c [] p)
      (h_ready : TDirReady sp_start sp_block ev_c)
      (h_acc : ∀ sp_mid, SSLComments sp_scan sp_mid →
        TDirAcc s_prep.seenYamlDirective sp_block sp_mid (p.reverse.map .declareTag))
      (h_pre : SSLComments sp_scan sp_prep) :
      DirectivePark sp_start s_prep sp_prep sp_block ev_c p

/-- **The fold's one step at `%`**: from any of the three parks a directive may follow, the run is
parked ready at its start, the closed trace as the park left it, the handle (if named) pending. -/
lemma directive_step_park {sp_start sp_prep sp_run : SurfPos} {s_prep s' : ScannerState}
    {ev_c : List Event} {p : List String}
    (h_park : DirectivePark sp_start s_prep sp_prep sp_run ev_c p)
    (hcorr : ScannerSurfCorr s_prep sp_prep) (hpeek : s_prep.peek? = some '%')
    (hok : scanDirective s_prep = .ok s') (h_top : s_prep.currentIndent < 0) :
    ∃ sp', ScannerSurfCorr s' sp' ∧
      TSLYamlStream sp_start s' sp_run ev_c [] ((declaredHandle (span sp_prep sp')).toList ++ p) ∧
      TPendingNode sp_start s' true sp_run sp' ev_c [] ((declaredHandle (span sp_prep sp')).toList ++ p) := by
  cases h_park with
  | seed sp hS h_col h_nodoc h_pre =>
    simpa using directive_step_noPending hS h_col h_nodoc h_pre hcorr hpeek hok h_top
  | docEnd sp_block sp_scan ev_c hS h_marker h_pre =>
    simpa using directive_step_docEnd hS h_marker h_pre hcorr hpeek hok h_top
  | run sp_block sp_scan _ _ hS h_ready h_acc h_pre =>
    exact directive_step_run hS h_ready h_acc h_pre hcorr hpeek hok h_top

/-- **`---`** at a line-start park: `[beginDocument]` opens, the route is `explicitRoute`. -/
lemma docStart_step_noPending {sp_start sp sp_prep : SurfPos} {s_prep : ScannerState} {ev_c : List Event}
    (hS : TSLYamlStream sp_start s_prep sp ev_c [] []) (h_col : sp.col = 0)
    (h_pre : SSLComments sp sp_prep)
    (hcorr : ScannerSurfCorr s_prep sp_prep)
    (rest : List Char) (hchars : sp_prep.chars = '-' :: '-' :: '-' :: rest) (hcol : sp_prep.col = 0)
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor (scanDocumentStart s_prep) 0) (h_next : L4YAML.Proofs.StreamAccum.NextIsSep (scanDocumentStart s_prep))
    (h_nic : s_prep.needIndentCheck = false) (h_base : IndentStackBase.SentinelBase s_prep) :
    ∃ sp', ScannerSurfCorr (scanDocumentStart s_prep) sp' ∧
      TSLYamlStream sp_start (scanDocumentStart s_prep) sp ev_c [.beginDocument] [] ∧
      TPendingNode sp_start (scanDocumentStart s_prep) false sp sp' ev_c [.beginDocument] [] := by
  obtain ⟨sp', hde, hcorr', hS'⟩ := hS.docStart sp_prep hcorr rest hchars hcol
  refine ⟨sp', hcorr', by simpa using hS', ?_⟩
  exact TPendingNodeF.pendingDocStart _ _ _ [] (fun sp_end eb hb hdf => by
    simpa using TLYamlStream.explicitRoute hS.stream (SSLComments_to_GStar _ _ h_pre h_col) hde
      (hb.body (hdf sp' hcorr'))) h_floor h_next
    (L4YAML.Proofs.DirectiveRuns.scanDocumentStart_fields _).2.2.1 (MarkerLine.of_docStart hcorr hchars hcol h_nic)
    (ColFloor.scanDocumentStart_currentIndent_neg h_base)
    (not_entryLast_docStart _) (not_nodeLast_docStart _) (not_propLast_docStart _)

/-- **`---`** after a run: the handles flush after `beginDocument` in directive order, the route is
`directiveRoute` on the run, from where the run was allowed to start (`h_ready`). -/
lemma docStart_step_run {sp_start sp_block sp_scan sp_prep : SurfPos} {s_prep : ScannerState}
    {ev_c : List Event} {p : List String}
    (hS : TSLYamlStream sp_start s_prep sp_block ev_c [] p)
    (h_ready : TDirReady sp_start sp_block ev_c)
    (h_acc : ∀ sp_mid, SSLComments sp_scan sp_mid →
      TLDirectiveRun sp_block sp_mid (p.reverse.map .declareTag))
    (h_pre : SSLComments sp_scan sp_prep)
    (hcorr : ScannerSurfCorr s_prep sp_prep)
    (rest : List Char) (hchars : sp_prep.chars = '-' :: '-' :: '-' :: rest) (hcol : sp_prep.col = 0)
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor (scanDocumentStart s_prep) 0) (h_next : L4YAML.Proofs.StreamAccum.NextIsSep (scanDocumentStart s_prep))
    (h_nic : s_prep.needIndentCheck = false) (h_base : IndentStackBase.SentinelBase s_prep) :
    ∃ sp', ScannerSurfCorr (scanDocumentStart s_prep) sp' ∧
      TSLYamlStream sp_start (scanDocumentStart s_prep) sp_block ev_c
        (.beginDocument :: p.reverse.map .declareTag) [] ∧
      TPendingNode sp_start (scanDocumentStart s_prep) false sp_block sp' ev_c (.beginDocument :: p.reverse.map .declareTag) [] := by
  obtain ⟨sp', hde, hcorr', hS'⟩ := hS.docStart sp_prep hcorr rest hchars hcol
  refine ⟨sp', hcorr', by simpa using hS', ?_⟩
  exact TPendingNodeF.pendingDocStart _ _ _ _ (fun sp_end eb hb hdf => by
    simpa using TLYamlStream.directiveRoute h_ready (h_acc sp_prep h_pre) hde
      (hb.body (hdf sp' hcorr'))) h_floor h_next
    (L4YAML.Proofs.DirectiveRuns.scanDocumentStart_fields _).2.2.1 (MarkerLine.of_docStart hcorr hchars hcol h_nic)
    (ColFloor.scanDocumentStart_currentIndent_neg h_base)
    (not_entryLast_docStart _) (not_nodeLast_docStart _) (not_propLast_docStart _)

/-- **`...`** at a line-start park: `endDocument` opens, awaiting `[79]`; the closed stream is
extended over the park's landing first. -/
lemma docEnd_step {sp_start sp sp_prep : SurfPos} {s_prep s' : ScannerState} {ev_c : List Event}
    (hS : TSLYamlStream sp_start s_prep sp ev_c [] []) (h_col : sp.col = 0)
    (h_pre : SSLComments sp sp_prep)
    (hcorr : ScannerSurfCorr s_prep sp_prep)
    (rest : List Char) (hchars : sp_prep.chars = '.' :: '.' :: '.' :: rest) (hcol : sp_prep.col = 0)
    (h_fol : (match s_prep.peekAt? 3 with | none => true | some c => L4YAML.CharPredicates.isBlankBool c) = true)
    (hok : scanDocumentEnd s_prep = .ok s') (h_base : IndentStackBase.SentinelBase s_prep) :
    ∃ sp', ScannerSurfCorr s' sp' ∧
      TSLYamlStream sp_start s' sp_prep ev_c [.endDocument] [] ∧
      TPendingNode sp_start s' false sp_prep sp' ev_c [.endDocument] [] := by
  obtain ⟨sp', hm, hcorr', hS'⟩ := hS.docEnd sp_prep hcorr rest hchars hcol s' hok
  exact ⟨sp', hcorr', ⟨TLYamlStream.extendComments hS'.stream h_col h_pre, by simpa using hS'.events⟩,
    TPendingNodeF.pendingDocEnd _ _ _ hm
      ((L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_restTailSuffix hcorr'.end_eq hok).to_surface hcorr')
      (L4YAML.Proofs.StreamAccum.nextIsSep_after_marker3 hcorr hchars hcorr'
        (L4YAML.Proofs.StreamAccum.SCDocumentEnd_chars hm hchars) h_fol)
      (L4YAML.Proofs.DirectiveRuns.scanDocumentEnd_fields _ _ hok).2.2.1
      (L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_simpleKeyAllowed hok)
      (ColFloor.scanDocumentEnd_currentIndent_neg hok h_base)⟩

/-- The park's comment gate behind a quoted scalar, a block scalar or an alias: the cursor is at a
line start or no `#` reads as a comment there. -/
lemma content_end_gate {s s' : ScannerState} {sp : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr s sp) (hpeek : s.peek? = some c)
    (hc : c = '"' ∨ c = '\'' ∨ c = '|' ∨ c = '>' ∨ c = '*')
    (hok : scanNextToken_dispatchContent s c = .ok s') :
    s'.col ≠ 0 → ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk s' ∧ s'.peek? = some '#') := by
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, -, hb, -⟩ :=
      L4YAML.Proofs.StreamAccum.dispatchContent_doubleQuoted_prod_at 0 s sp hcorr hpeek hok (by omega)
    exact L4YAML.Proofs.StreamAccum.park_gate_of_peekBack hb (by decide)
  · obtain ⟨_, -, hb, -⟩ :=
      L4YAML.Proofs.StreamAccum.dispatchContent_singleQuoted_prod_at 0 s sp hcorr hpeek hok (by omega)
    exact L4YAML.Proofs.StreamAccum.park_gate_of_peekBack hb (by decide)
  · exact fun hcol hh => (L4YAML.Proofs.PreprocessProduction.scanBlockScalar_park
      (L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_scan _ (.inl rfl) hok)).elim (absurd · hcol) (· hh.2)
  · exact fun hcol hh => (L4YAML.Proofs.PreprocessProduction.scanBlockScalar_park
      (L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_scan _ (.inr rfl) hok)).elim (absurd · hcol) (· hh.2)
  · obtain ⟨_, -, ⟨ch, hb, hw⟩, -⟩ :=
      L4YAML.Proofs.StreamAccum.dispatchContent_alias_prod 0 s sp .flowOut hcorr hpeek hok
    exact L4YAML.Proofs.StreamAccum.park_gate_of_peekBack hb hw

/-- The park's comment gate behind a flow indicator: the indicator is the last consumed character. -/
lemma flow_dispatch_gate {s s' : ScannerState} {sp : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr s sp) (hpeek : s.peek? = some c)
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) :
    s'.col ≠ 0 → ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk s' ∧ s'.peek? = some '#') := by
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  by_cases h1 : c = '['
  · subst h1
    simp (config := { decide := true }) only [bind, pure, Pure.pure, Except.pure, Except.bind, beq_iff_eq,
      ite_false, ite_true] at h
    repeat (any_goals (split at h))
    all_goals (try contradiction)
    all_goals (try (simp at h; done))
    all_goals (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h)
    all_goals (exact L4YAML.Proofs.StreamAccum.park_gate_of_peekBack (L4YAML.Proofs.StreamAccum.scanFlowSequenceStart_peekBack hcorr hpeek) (by decide))
  by_cases h2 : c = ']'
  · subst h2
    simp (config := { decide := true }) only [bind, pure, Pure.pure, Except.pure, Except.bind, beq_iff_eq,
      ite_false, ite_true] at h
    repeat (any_goals (split at h))
    all_goals (try contradiction)
    all_goals (try (simp at h; done))
    all_goals (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h)
    all_goals (exact L4YAML.Proofs.StreamAccum.park_gate_of_peekBack (L4YAML.Proofs.StreamAccum.scanFlowSequenceEnd_peekBack hcorr hpeek) (by decide))
  by_cases h3 : c = '{'
  · subst h3
    simp (config := { decide := true }) only [bind, pure, Pure.pure, Except.pure, Except.bind, beq_iff_eq,
      ite_false, ite_true] at h
    repeat (any_goals (split at h))
    all_goals (try contradiction)
    all_goals (try (simp at h; done))
    all_goals (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h)
    all_goals (exact L4YAML.Proofs.StreamAccum.park_gate_of_peekBack (L4YAML.Proofs.StreamAccum.scanFlowMappingStart_peekBack hcorr hpeek) (by decide))
  by_cases h4 : c = '}'
  · subst h4
    simp (config := { decide := true }) only [bind, pure, Pure.pure, Except.pure, Except.bind, beq_iff_eq,
      ite_false, ite_true] at h
    repeat (any_goals (split at h))
    all_goals (try contradiction)
    all_goals (try (simp at h; done))
    all_goals (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h)
    all_goals (exact L4YAML.Proofs.StreamAccum.park_gate_of_peekBack (L4YAML.Proofs.StreamAccum.scanFlowMappingEnd_peekBack hcorr hpeek) (by decide))
  by_cases h5 : c = ','
  · subst h5
    simp (config := { decide := true }) only [bind, pure, Pure.pure, Except.pure, Except.bind, beq_iff_eq,
      ite_false, ite_true] at h
    repeat (any_goals (split at h))
    all_goals (try contradiction)
    all_goals (try (simp at h; done))
    all_goals (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h)
    all_goals (exact L4YAML.Proofs.StreamAccum.park_gate_of_peekBack (L4YAML.Proofs.StreamAccum.scanFlowEntry_peekBack hcorr hpeek (by assumption)) (by decide))
  simp [pure, Pure.pure, Except.pure, h1, h2, h3, h4, h5] at h

/-- A quoted scalar's content at `.flowOut`, read off the arm (the leaf's `.blockIn` reading does not
lift wholesale). -/
lemma quoted_flowOut {s_prep s' : ScannerState} {c : Char} {sp_prep sp_a : SurfPos}
    (arm : ContentArm s_prep s' c sp_prep sp_a) (hc : c = '"' ∨ c = '\'')
    (h_depth : s_prep.flowLevel = 0) : TFlowContent 0 .flowOut sp_prep sp_a [] := by
  cases arm with
  | doubleQuoted _ _ hq _ _ =>
    exact .doubleQ _ _ _ _ (SCDoubleQuoted_ctx_lift hq (by decide) (by decide))
  | singleQuoted _ _ hq _ _ =>
    exact .singleQ _ _ _ _ (SCSingleQuoted_ctx_lift hq (by decide) (by decide))
  | plainIn _ _ hd _ _ => omega
  | plain _ _ h_c _ _ _ _ _ => rcases hc with h | h <;> simp_all
  | blockScalar _ h_c _ _ => rcases hc with h | h <;> rcases h_c with h' | h' <;> simp_all
  | anchor _ h_c _ _ _ => rcases hc with h | h <;> simp_all
  | tag _ h_c _ _ _ => rcases hc with h | h <;> simp_all
  | alias _ h_c _ _ => rcases hc with h | h <;> simp_all

/-- A property scan keeps the park's floor: the indentation stack and `needIndentCheck` are untouched. -/
lemma props_floor {s s' : ScannerState} {c : Char} {n : Nat} (hc : c = '&' ∨ c = '!')
    (hpeek : s.peek? = some c) (hok : scanNextToken_dispatchContent s c = .ok s')
    (h_nic : s.needIndentCheck = false)
    (h_floor : n ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf s) :
    L4YAML.Proofs.PreprocessIndentStable.IndentFloor s' n := by
  refine ⟨?_, by
    rw [L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf_congr
      (L4YAML.Proofs.PreprocessIndentStable.dispatchContent_props_indents hc hok)]; exact h_floor⟩
  rcases hc with rfl | rfl
  · rw [(L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_anchor_line_nic hpeek hok).2]; exact h_nic
  · rw [(L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_tag_line_nic hpeek hok).2]; exact h_nic

/-- A content dispatch leaves the cursor past the input's start (the fact the seed refutes). -/
lemma content_offset_pos {s s' : ScannerState} {c : Char} (hpeek : s.peek? = some c)
    (h_not_doc : s.col = 0 → atDocumentBoundary s = false)
    (h_dispatch : scanNextToken_dispatchContent s c = .ok s') : 0 < s'.offset :=
  Nat.lt_of_le_of_lt (Nat.zero_le _)
    (L4YAML.Proofs.ScannerCorrectness.dispatchContent_offset_gt s s' c
      (L4YAML.Proofs.ScalarWalkColFloor.peek_some_lt hpeek) hpeek
      (by by_cases h : s.col = 0
          · simp [h_not_doc h]
          · simp [h]) h_dispatch)

/-- **The content step, routed** (items 529 / 531, the twin of `content_dispatch_routed`): the node
anchors at `sp_node` beside the open events `ev_o`, and parks as `pendingContent` (a scalar, an alias)
or `pendingProps` (`&` / `!`); `h_route` is how a completed node at the anchor re-enters the stream. -/
lemma content_step_routed {P : SurfPos → List Event → Prop} {sp_start sp_block sp_node sp_prep sp_a : SurfPos} {s_prep s' : ScannerState}
    {c : Char} {ev_c ev_o : List Event}
    (hS : TSLYamlStream sp_start s_prep sp_block ev_c ev_o [])
    (h_sep : SSeparateLines 0 sp_node sp_prep)
    (arm : ContentArm s_prep s' c sp_prep sp_a)
    (hcorr : ScannerSurfCorr s_prep sp_prep) (hcorr' : ScannerSurfCorr s' sp_a)
    (hpeek : s_prep.peek? = some c)
    (h_depth : s_prep.flowLevel = 0)
    (h_dispatch : scanNextToken_dispatchContent s_prep c = .ok s')
    (h_route : ∀ sp_m ev_n, TBlockNode 0 .blockIn sp_node sp_m ev_n →
      P sp_m (ev_c ++ ev_o ++ ev_n))
    (h_nic : s_prep.needIndentCheck = false)
    (h_not_doc : s_prep.col = 0 → atDocumentBoundary s_prep = false)
    (h_nd : s_prep.allowDirectives = false)
    (h_top : s_prep.currentIndent < 0)
    (h_tab : TopTabOk 0 sp_node sp_prep)
    (h_lo : -1 ≤ s_prep.currentIndent) :
    ∃ ev_n, TSLYamlStream sp_start s' sp_block ev_c (ev_o ++ ev_n) [] ∧
      TPendingNodeF P sp_start s' false sp_block sp_a ev_c (ev_o ++ ev_n) [] := by
  obtain ⟨ev_n, hpt, hdisj⟩ := accum_step_content_trace_out arm hcorr hpeek h_depth h_dispatch
  refine ⟨ev_n, ⟨hS.stream, by rw [hpt.goOut_at [], hS.events]; simp⟩, ?_⟩
  rcases hdisj with ⟨hev, sp_gram, hT, hws, hh, hv⟩ | ⟨hev, hc, -⟩ | ⟨hev, hc, -⟩ | ⟨hca, ha, hnx⟩ | ⟨hct, ht, hnx⟩ | ⟨hca, hal⟩
  · subst hev
    exact .pendingContent sp_block sp_a sp_gram ev_c (ev_o ++ [])
      (fun _ sp_mid h_ssl => by
        simpa using h_route sp_mid []
          (.flowInBlock 0 .blockIn sp_node sp_prep sp_gram sp_mid [] h_sep h_tab (.content _ _ _ _ _ hT) h_ssl))
      hws (fun h _ hh' => hh h hh'.2) (content_offset_pos hpeek h_not_doc h_dispatch) ((L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd) (.inl (nodeLast_of_content h_dispatch hv.1 hv.2.1))
  · subst hev
    exact .pendingContent sp_block sp_a sp_a ev_c (ev_o ++ [])
      (fun _ sp_mid h_ssl => by
        simpa using h_route sp_mid []
          (.flowInBlock 0 .blockIn sp_node sp_prep sp_a sp_mid [] h_sep h_tab
            (.content _ _ _ _ _ (quoted_flowOut arm hc h_depth)) h_ssl))
      (GStar.nil _) (fun _ => content_end_gate hcorr hpeek (by rcases hc with h | h <;> simp [h]) h_dispatch) (content_offset_pos hpeek h_not_doc h_dispatch) ((L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd) (.inl (nodeLast_of_content h_dispatch (by rcases hc with h | h <;> simp [h]) (by rcases hc with h | h <;> simp [h])))
  · subst hev
    obtain ⟨sp_bs, h_first, hcorr_bs, h_absorb⟩ := dispatchContent_blockScalar_prod s_prep sp_prep hcorr hpeek hc h_dispatch
    have heq := ScannerSurfCorr_unique hcorr_bs hcorr'
    rw [heq] at h_absorb h_first
    have h_stop : blockScalarStop (L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf s_prep) sp_prep = some sp_a :=
      dispatchContent_blockScalar_at hcorr hcorr' hpeek hc h_lo h_dispatch
    rw [← (L4YAML.Proofs.PreprocessIndentStable.IndentCeil.of_neg h_top).eq (Nat.zero_le _)] at h_stop
    exact .pendingContent sp_block sp_a sp_a ev_c (ev_o ++ [])
      (fun _ sp_mid h_ssl => by
        simpa using h_route sp_mid [] ((h_absorb sp_mid h_ssl).elim
          (fun hl => .blockLiteral 0 .blockIn sp_node sp_prep sp_prep sp_mid [] h_sep (TOpt.none _) h_tab hl
            (.literal h_first hl h_ssl h_stop))
          (fun hf => .blockFolded 0 .blockIn sp_node sp_prep sp_prep sp_mid [] h_sep (TOpt.none _) h_tab hf
            (.folded h_first hf h_ssl h_stop))))
      (GStar.nil _) (fun _ => content_end_gate hcorr hpeek (by rcases hc with h | h <;> simp [h]) h_dispatch) (content_offset_pos hpeek h_not_doc h_dispatch) ((L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd) (.inl (nodeLast_of_content h_dispatch (by rcases hc with h | h <;> simp [h]) (by rcases hc with h | h <;> simp [h])))
  · exact .pendingProps sp_block sp_a sp_node sp_prep 0 ev_c ev_o ev_n h_sep
      (by simpa using TCNsProperties.anchorFirst sp_prep sp_a sp_a ev_n [] ha (TOpt.none _))
      h_route (props_floor (.inl hca) hpeek h_dispatch h_nic (Nat.zero_le _)) hnx ((L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd)
      (fun _ => by rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq (IndentStackBase.dispatchContent_preserves_indents h_dispatch)]; exact h_top) (not_entryLast_of_content h_dispatch) h_tab (not_nodeLast_of_prop h_dispatch (.inl hca)) (propLast_of_prop h_dispatch (.inl hca))
      (.inl ⟨ha, anchorLast_of_anchor (hca ▸ h_dispatch)⟩)
      (L4YAML.Proofs.PreprocessIndentStable.IndentCeil.of_neg (by rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq (IndentStackBase.dispatchContent_preserves_indents h_dispatch)]; exact h_top))
  · exact .pendingProps sp_block sp_a sp_node sp_prep 0 ev_c ev_o ev_n h_sep
      (by simpa using TCNsProperties.tagFirst sp_prep sp_a sp_a ev_n [] ht (TOpt.none _))
      h_route (props_floor (.inr hct) hpeek h_dispatch h_nic (Nat.zero_le _)) hnx ((L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd)
      (fun _ => by rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq (IndentStackBase.dispatchContent_preserves_indents h_dispatch)]; exact h_top) (not_entryLast_of_content h_dispatch) h_tab (not_nodeLast_of_prop h_dispatch (.inr hct)) (propLast_of_prop h_dispatch (.inr hct))
      (.inr (.inl ⟨ht, tagLast_of_tag (hct ▸ h_dispatch)⟩))
      (L4YAML.Proofs.PreprocessIndentStable.IndentCeil.of_neg (by rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq (IndentStackBase.dispatchContent_preserves_indents h_dispatch)]; exact h_top))
  · exact .pendingContent sp_block sp_a sp_a ev_c (ev_o ++ ev_n)
      (fun _ sp_mid h_ssl => by
        simpa [List.append_assoc] using h_route sp_mid ev_n
          (.flowInBlock 0 .blockIn sp_node sp_prep sp_a sp_mid ev_n h_sep h_tab (.alias 0 .flowOut sp_prep sp_a ev_n hal) h_ssl))
      (GStar.nil _) (fun _ => content_end_gate hcorr hpeek (by simp [hca]) h_dispatch) (content_offset_pos hpeek h_not_doc h_dispatch) ((L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd) (.inl (nodeLast_of_content h_dispatch (by simp [hca]) (by simp [hca])))

/-- **The content step at a line-start park** (item 529, the twin of `content_dispatch_routed`'s two
sites): `content_step_routed` from `noPending` at `sp` — nothing open, the node anchors at the park;
`h_route` is `TLYamlStream.bareRoute` at the first document. -/
lemma content_step_noPending {P : SurfPos → List Event → Prop} {sp_start sp sp_prep sp_a : SurfPos} {s_prep s' : ScannerState} {c : Char}
    {ev_c : List Event}
    (hS : TSLYamlStream sp_start s_prep sp ev_c [] [])
    (h_sep : SSeparateLines 0 sp sp_prep)
    (arm : ContentArm s_prep s' c sp_prep sp_a)
    (hcorr : ScannerSurfCorr s_prep sp_prep) (hcorr' : ScannerSurfCorr s' sp_a)
    (hpeek : s_prep.peek? = some c)
    (h_depth : s_prep.flowLevel = 0)
    (h_dispatch : scanNextToken_dispatchContent s_prep c = .ok s')
    (h_route : ∀ sp_m ev_n, TBlockNode 0 .blockIn sp sp_m ev_n →
      P sp_m (ev_c ++ ev_n))
    (h_nic : s_prep.needIndentCheck = false)
    (h_not_doc : s_prep.col = 0 → atDocumentBoundary s_prep = false)
    (h_nd : s_prep.allowDirectives = false)
    (h_top : s_prep.currentIndent < 0)
    (h_tab : TopTabOk 0 sp sp_prep)
    (h_lo : -1 ≤ s_prep.currentIndent) :
    ∃ ev_n, TSLYamlStream sp_start s' sp ev_c ev_n [] ∧
      TPendingNodeF P sp_start s' false sp sp_a ev_c ev_n [] := by
  simpa using content_step_routed hS h_sep arm hcorr hcorr' hpeek h_depth h_dispatch
    (fun sp_m ev h => by simpa using h_route sp_m ev h) h_nic h_not_doc h_nd h_top h_tab h_lo

/-- **The content step behind `---`** (item 531, the twin of `accum_content_pending`'s `pendingDocStart`
arm): the node anchors just after the marker — on its line or across `h_sep`'s comment lines — and
re-enters through `h_doc_route`'s bare-document branch, inside the one explicit document. -/
lemma content_step_docStart {P : SurfPos → List Event → Prop} {sp_start sp_block sp_scan sp_prep sp_a : SurfPos} {s_prep s' : ScannerState}
    {c : Char} {ev_c ed : List Event}
    (hS : TSLYamlStream sp_start s_prep sp_block ev_c (.beginDocument :: ed) [])
    (h_doc_route : ∀ sp_end eb, TLExplicitOpen sp_scan sp_end eb →
      P sp_end (ev_c ++ .beginDocument :: ed ++ eb))
    (h_sep : SSeparateLines 0 sp_scan sp_prep)
    (arm : ContentArm s_prep s' c sp_prep sp_a)
    (hcorr : ScannerSurfCorr s_prep sp_prep) (hcorr' : ScannerSurfCorr s' sp_a)
    (hpeek : s_prep.peek? = some c)
    (h_depth : s_prep.flowLevel = 0)
    (h_dispatch : scanNextToken_dispatchContent s_prep c = .ok s')
    (h_nic : s_prep.needIndentCheck = false)
    (h_not_doc : s_prep.col = 0 → atDocumentBoundary s_prep = false)
    (h_nd : s_prep.allowDirectives = false)
    (h_top : s_prep.currentIndent < 0)
    (h_tab : TopTabOk 0 sp_scan sp_prep)
    (h_lo : -1 ≤ s_prep.currentIndent) :
    ∃ ev_n, TSLYamlStream sp_start s' sp_block ev_c (.beginDocument :: ed ++ ev_n) [] ∧
      TPendingNodeF P sp_start s' false sp_block sp_a ev_c (.beginDocument :: ed ++ ev_n) [] := by
  simpa using content_step_routed hS h_sep arm hcorr hcorr' hpeek h_depth h_dispatch
    (fun sp_m ev h => by
      simpa using h_doc_route sp_m ev (TAlt.left _ _ _ h)) h_nic h_not_doc h_nd h_top h_tab h_lo

/-- **The content step behind `...`** (item 531, the twin of `accum_content_pending`'s `pendingDocEnd`
arm): the marker's line ends in `[79]`, so the node anchors at the landing `sp_mid` and re-enters
through `TLYamlStream.suffixRoute` — `suffixContinue`'s own document slot. -/
lemma content_step_docEnd {P : SurfPos → List Event → Prop} {sp_start sp_block sp_scan sp_mid sp_prep sp_a : SurfPos}
    {s_prep s' : ScannerState} {c : Char} {ev_c : List Event}
    (hS : TSLYamlStream sp_start s_prep sp_block ev_c [.endDocument] [])
    (h_marker : SCDocumentEnd sp_block sp_scan) (h_ssl : SSLComments sp_scan sp_mid)
    (h_sep : SSeparateLines 0 sp_mid sp_prep)
    (arm : ContentArm s_prep s' c sp_prep sp_a)
    (hcorr : ScannerSurfCorr s_prep sp_prep) (hcorr' : ScannerSurfCorr s' sp_a)
    (hpeek : s_prep.peek? = some c)
    (h_depth : s_prep.flowLevel = 0)
    (h_dispatch : scanNextToken_dispatchContent s_prep c = .ok s')
    (h_nic : s_prep.needIndentCheck = false)
    (h_not_doc : s_prep.col = 0 → atDocumentBoundary s_prep = false)
    (h_nd : s_prep.allowDirectives = false)
    (h_lift : ∀ sp ev, (SForbiddenFree sp_mid sp → TLYamlStream sp_start sp ev) → P sp ev)
    (h_top : s_prep.currentIndent < 0)
    (h_tab : TopTabOk 0 sp_mid sp_prep)
    (h_lo : -1 ≤ s_prep.currentIndent) :
    ∃ ev_n, TSLYamlStream sp_start s' sp_block ev_c (.endDocument :: ev_n) [] ∧
      TPendingNodeF P sp_start s' false sp_block sp_a ev_c (.endDocument :: ev_n) [] := by
  simpa using content_step_routed hS h_sep arm hcorr hcorr' hpeek h_depth h_dispatch
    (fun sp_m ev h => h_lift _ _ (fun hff => by
      simpa using TLYamlStream.suffixRoute hS.stream h_marker h_ssl sp_m ev h hff)) h_nic h_not_doc h_nd h_top h_tab h_lo

/-- **The value behind a property run** (items 531 / 532, the twin of `accum_content_pending`'s five
content sites in its `pendingProps` arm): a scalar is silent and the run DECORATES it at the run's own
indentation `n` — `[161]`'s `propsContent` over `content_leaf_at`, or `[198]`'s props slot for a block
scalar — so the open events are unchanged and the park's own route takes the decorated node.
`h_floor` is the park's `IndentFloor`, read at the preprocessed state. -/
lemma content_step_props {P : SurfPos → List Event → Prop} {n : Nat} {sp_start sp_block sp_scan sp_node sp_p sp_prep sp_a : SurfPos}
    {s_prep s' : ScannerState} {c : Char} {ev_c ev_o ev_p : List Event}
    (hS : TSLYamlStream sp_start s_prep sp_block ev_c (ev_o ++ ev_p) [])
    (h_sepP : SSeparate n .flowOut sp_node sp_p)
    (h_props : TCNsProperties n .flowOut sp_p sp_scan ev_p)
    (h_route : ∀ sp_m ev_n, TBlockNode n .blockIn sp_node sp_m ev_n →
      P sp_m (ev_c ++ ev_o ++ ev_n))
    (h_sep : SSeparate n .flowOut sp_scan sp_prep)
    (arm : ContentArm s_prep s' c sp_prep sp_a)
    (hcorr : ScannerSurfCorr s_prep sp_prep) (hcorr' : ScannerSurfCorr s' sp_a)
    (hpeek : s_prep.peek? = some c)
    (h_depth : s_prep.flowLevel = 0)
    (h_dispatch : scanNextToken_dispatchContent s_prep c = .ok s')
    (h_not_doc : s_prep.col = 0 → atDocumentBoundary s_prep = false)
    (h_floor : n ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf s_prep)
    (h_ceil : L4YAML.Proofs.PreprocessIndentStable.IndentCeil s_prep n)
    (h_value : c ≠ '&' ∧ c ≠ '!' ∧ c ≠ '*')
    (h_nd : s_prep.allowDirectives = false)
    (h_tabP : TopTabOk n sp_node sp_p) (h_tab : TopTabOk n sp_scan sp_prep)
    (h_tabN : TopTabOk n sp_node sp_prep)
    (h_lo : -1 ≤ s_prep.currentIndent) :
    TSLYamlStream sp_start s' sp_block ev_c (ev_o ++ ev_p) [] ∧
      TPendingNodeF P sp_start s' false sp_block sp_a ev_c (ev_o ++ ev_p) [] := by
  obtain ⟨ev_n, hpt, hdisj⟩ := accum_step_content_trace_out arm hcorr hpeek h_depth h_dispatch
  have hev : ev_n = [] := by
    rcases hdisj with ⟨hev, -⟩ | ⟨hev, -⟩ | ⟨hev, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
    · exact hev
    · exact hev
    · exact hev
    · exact absurd hc h_value.1
    · exact absurd hc h_value.2.1
    · exact absurd hc h_value.2.2
  subst hev
  refine ⟨⟨hS.stream, by rw [hpt.goOut_at [], hS.events]; simp⟩, ?_⟩
  by_cases hbs : c = '|' ∨ c = '>'
  · obtain ⟨sp_bs, d, h_fl, h_first, hcorr_bs, h_absorb⟩ :=
      L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_prod_at s_prep sp_prep hcorr hpeek hbs h_dispatch
    have heq := ScannerSurfCorr_unique hcorr_bs hcorr'
    rw [heq] at h_absorb h_first
    have h_stop : blockScalarStop (L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf s_prep) sp_prep = some sp_a :=
      dispatchContent_blockScalar_at hcorr hcorr' hpeek hbs h_lo h_dispatch
    rw [← h_ceil.eq h_floor] at h_stop
    have hn : n ≤ d := by
      unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf at h_floor
      exact Nat.le_trans h_floor h_fl
    have h_slot : TOpt (TSeq (TCNsProperties n .blockIn) (Lift (SSeparate n .blockIn))) sp_p sp_prep (ev_p ++ []) :=
      TOpt.some _ _ _ (TSeq.mk sp_p sp_scan sp_prep ev_p [] (TCNsProperties.blockIn_of_flowOut h_props) ⟨h_sep, rfl⟩)
    exact .pendingContent sp_block sp_a sp_a ev_c (ev_o ++ ev_p)
      (fun _ sp_mid h_ssl => by
        simpa [List.append_assoc] using h_route sp_mid (ev_p ++ []) ((h_absorb sp_mid h_ssl).elim
          (fun hl => .blockLiteral n .blockIn sp_node sp_p sp_prep sp_mid (ev_p ++ []) h_sepP h_slot h_tabN (hl n hn)
            (.literal (h_first.imp (· n hn) (· n hn)) (hl n hn) h_ssl h_stop))
          (fun hf => .blockFolded n .blockIn sp_node sp_p sp_prep sp_mid (ev_p ++ []) h_sepP h_slot h_tabN (hf n hn)
            (.folded (h_first.imp (· n hn) (· n hn)) (hf n hn) h_ssl h_stop))))
      (GStar.nil _) (fun _ => content_end_gate hcorr hpeek (by rcases hbs with h | h <;> simp [h]) h_dispatch) (content_offset_pos hpeek h_not_doc h_dispatch) ((L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd) (.inl (nodeLast_of_content h_dispatch (by rcases hbs with h | h <;> simp [h]) (by rcases hbs with h | h <;> simp [h])))
  · obtain ⟨sp_gram, sp_res, hT, hws, hg, hcorr_res⟩ :=
      L4YAML.Proofs.Serialization.TraceOf.ContentBridge.content_leaf_at n hcorr hpeek
        (by unfold ScannerState.inFlow; rw [h_depth]; rfl) h_not_doc
        h_value.1 h_value.2.2 h_value.2.1 (fun h => hbs (Or.inl h)) (fun h => hbs (Or.inr h))
        h_dispatch h_floor
    obtain rfl : sp_res = sp_a := ScannerSurfCorr_unique hcorr_res hcorr'
    exact .pendingContent sp_block sp_res sp_gram ev_c (ev_o ++ ev_p)
      (fun _ sp_mid h_ssl => by
        simpa [List.append_assoc] using h_route sp_mid (ev_p ++ [])
          (.flowInBlock n .blockIn sp_node sp_p sp_gram sp_mid (ev_p ++ []) h_sepP h_tabP
            (.propsContent n .flowOut sp_p sp_scan sp_prep sp_gram ev_p [] h_props h_sep (fun _ => h_tab) hT) h_ssl))
      hws hg (content_offset_pos hpeek h_not_doc h_dispatch) ((L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd) (.inl (nodeLast_of_content h_dispatch h_value.1 h_value.2.1))

/-- **The content step at indentation `n`, routed** (item 534, the twin of
`indentedValue_reads_at_any_indent`'s readings): `content_step_routed` off a park whose node reads at
`n`, under the scanner's content floor.  A scalar or an alias parks as `pendingContent`, the leaf
re-read at `n` (`content_leaf_at`); `&` / `!` park as `pendingProps` at `n`. -/
lemma content_step_at {P : SurfPos → List Event → Prop} {n : Nat} {sp_start sp_block sp_node sp_prep sp_a : SurfPos} {s_prep s' : ScannerState}
    {c : Char} {ev_c ev_o : List Event}
    (hS : TSLYamlStream sp_start s_prep sp_block ev_c ev_o [])
    (h_sep : SSeparate n .flowOut sp_node sp_prep)
    (h_route : ∀ sp_m ev_n, TBlockNode n .blockIn sp_node sp_m ev_n →
      P sp_m (ev_c ++ ev_o ++ ev_n))
    (arm : ContentArm s_prep s' c sp_prep sp_a)
    (hcorr : ScannerSurfCorr s_prep sp_prep) (hcorr' : ScannerSurfCorr s' sp_a)
    (hpeek : s_prep.peek? = some c)
    (h_depth : s_prep.flowLevel = 0)
    (h_dispatch : scanNextToken_dispatchContent s_prep c = .ok s')
    (h_not_doc : s_prep.col = 0 → atDocumentBoundary s_prep = false)
    (h_floor : n ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf s_prep)
    (h_ceil : L4YAML.Proofs.PreprocessIndentStable.IndentCeil s_prep n)
    (h_nic : s_prep.needIndentCheck = false)
    (h_nd : s_prep.allowDirectives = false)
    (h_top : n = 0 → s_prep.currentIndent < 0)
    (h_tab : TopTabOk n sp_node sp_prep)
    (h_lo : -1 ≤ s_prep.currentIndent) :
    ∃ ev_n, TSLYamlStream sp_start s' sp_block ev_c (ev_o ++ ev_n) [] ∧
      TPendingNodeF P sp_start s' false sp_block sp_a ev_c (ev_o ++ ev_n) [] := by
  obtain ⟨ev_n, hpt, hdisj⟩ := accum_step_content_trace_out arm hcorr hpeek h_depth h_dispatch
  refine ⟨ev_n, ⟨hS.stream, by rw [hpt.goOut_at [], hS.events]; simp⟩, ?_⟩
  have h_scalar : ev_n = [] → (c ≠ '&' ∧ c ≠ '!' ∧ c ≠ '*') →
      TPendingNodeF P sp_start s' false sp_block sp_a ev_c (ev_o ++ ev_n) [] := fun hev h_value => by
    subst hev
    by_cases hbs : c = '|' ∨ c = '>'
    · obtain ⟨sp_bs, d, h_fl, h_first, hcorr_bs, h_absorb⟩ :=
        L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_prod_at s_prep sp_prep hcorr hpeek hbs h_dispatch
      have heq := ScannerSurfCorr_unique hcorr_bs hcorr'
      rw [heq] at h_absorb h_first
      have h_stop : blockScalarStop (L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf s_prep) sp_prep = some sp_a :=
      dispatchContent_blockScalar_at hcorr hcorr' hpeek hbs h_lo h_dispatch
      rw [← h_ceil.eq h_floor] at h_stop
      have hn : n ≤ d := by
        unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf at h_floor
        exact Nat.le_trans h_floor h_fl
      exact .pendingContent sp_block sp_a sp_a ev_c (ev_o ++ [])
        (fun _ sp_mid h_ssl => by
          simpa using h_route sp_mid [] ((h_absorb sp_mid h_ssl).elim
            (fun hl => .blockLiteral n .blockIn sp_node sp_prep sp_prep sp_mid [] h_sep (TOpt.none _) h_tab (hl n hn)
              (.literal (h_first.imp (· n hn) (· n hn)) (hl n hn) h_ssl h_stop))
            (fun hf => .blockFolded n .blockIn sp_node sp_prep sp_prep sp_mid [] h_sep (TOpt.none _) h_tab (hf n hn)
              (.folded (h_first.imp (· n hn) (· n hn)) (hf n hn) h_ssl h_stop))))
        (GStar.nil _) (fun _ => content_end_gate hcorr hpeek (by rcases hbs with h | h <;> simp [h]) h_dispatch) (content_offset_pos hpeek h_not_doc h_dispatch) ((L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd) (.inl (nodeLast_of_content h_dispatch (by rcases hbs with h | h <;> simp [h]) (by rcases hbs with h | h <;> simp [h])))
    · obtain ⟨sp_gram, sp_res, hT, hws, hg, hcorr_res⟩ :=
        L4YAML.Proofs.Serialization.TraceOf.ContentBridge.content_leaf_at n hcorr hpeek
          (by unfold ScannerState.inFlow; rw [h_depth]; rfl) h_not_doc
          h_value.1 h_value.2.2 h_value.2.1 (fun h => hbs (Or.inl h)) (fun h => hbs (Or.inr h))
          h_dispatch h_floor
      obtain rfl : sp_res = sp_a := ScannerSurfCorr_unique hcorr_res hcorr'
      exact .pendingContent sp_block sp_res sp_gram ev_c (ev_o ++ [])
        (fun _ sp_mid h_ssl => by
          simpa using h_route sp_mid []
            (.flowInBlock n .blockIn sp_node sp_prep sp_gram sp_mid [] h_sep h_tab (.content _ _ _ _ _ hT) h_ssl))
        hws hg (content_offset_pos hpeek h_not_doc h_dispatch) ((L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd) (.inl (nodeLast_of_content h_dispatch h_value.1 h_value.2.1))
  rcases hdisj with ⟨hev, -, -, -, -, hv⟩ | ⟨hev, hc, -⟩ | ⟨hev, hc, -⟩ | ⟨hca, ha, hnx⟩ | ⟨hct, ht, hnx⟩ | ⟨hca, hal⟩
  · exact h_scalar hev hv
  · exact h_scalar hev (by rcases hc with h | h <;> subst h <;> decide)
  · exact h_scalar hev (by rcases hc with h | h <;> subst h <;> decide)
  · exact .pendingProps sp_block sp_a sp_node sp_prep n ev_c ev_o ev_n h_sep
      (by simpa using TCNsProperties.anchorFirst sp_prep sp_a sp_a ev_n [] ha (TOpt.none _))
      h_route (props_floor (.inl hca) hpeek h_dispatch h_nic h_floor) hnx ((L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd)
      (fun hn => by rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq (IndentStackBase.dispatchContent_preserves_indents h_dispatch)]; exact h_top hn) (not_entryLast_of_content h_dispatch) h_tab (not_nodeLast_of_prop h_dispatch (.inl hca)) (propLast_of_prop h_dispatch (.inl hca))
      (.inl ⟨ha, anchorLast_of_anchor (hca ▸ h_dispatch)⟩)
      (h_ceil.congr (IndentStackBase.dispatchContent_preserves_indents h_dispatch))
  · exact .pendingProps sp_block sp_a sp_node sp_prep n ev_c ev_o ev_n h_sep
      (by simpa using TCNsProperties.tagFirst sp_prep sp_a sp_a ev_n [] ht (TOpt.none _))
      h_route (props_floor (.inr hct) hpeek h_dispatch h_nic h_floor) hnx ((L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd)
      (fun hn => by rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq (IndentStackBase.dispatchContent_preserves_indents h_dispatch)]; exact h_top hn) (not_entryLast_of_content h_dispatch) h_tab (not_nodeLast_of_prop h_dispatch (.inr hct)) (propLast_of_prop h_dispatch (.inr hct))
      (.inr (.inl ⟨ht, tagLast_of_tag (hct ▸ h_dispatch)⟩))
      (h_ceil.congr (IndentStackBase.dispatchContent_preserves_indents h_dispatch))
  · exact .pendingContent sp_block sp_a sp_a ev_c (ev_o ++ ev_n)
      (fun _ sp_mid h_ssl => by
        simpa [List.append_assoc] using h_route sp_mid ev_n
          (.flowInBlock n .blockIn sp_node sp_prep sp_a sp_mid ev_n h_sep h_tab (.alias n .flowOut sp_prep sp_a ev_n hal) h_ssl))
      (GStar.nil _) (fun _ => content_end_gate hcorr hpeek (by simp [hca]) h_dispatch) (content_offset_pos hpeek h_not_doc h_dispatch) ((L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd) (.inl (nodeLast_of_content h_dispatch (by simp [hca]) (by simp [hca])))

/-- **The content step behind `-`** (item 534, the twin of `accum_content_on_pendingBlock_indented`'s
content sites): the entry's node reads at `n + 1` and closes the park through `[185]`'s node branch. -/
lemma content_step_block {P : SurfPos → List Event → Prop} {n : Nat} {sp_start sp_block sp_scan sp_prep sp_a : SurfPos} {s_prep s' : ScannerState}
    {c : Char} {ev_c ev_o : List Event}
    (hS : TSLYamlStream sp_start s_prep sp_block ev_c ev_o [])
    (h_close : ∀ sp_mid ev_n, TBlockIndented n .blockIn sp_scan sp_mid ev_n →
      P sp_mid (ev_c ++ ev_o ++ ev_n))
    (h_sep : SSeparate (n + 1) .flowOut sp_scan sp_prep)
    (arm : ContentArm s_prep s' c sp_prep sp_a)
    (hcorr : ScannerSurfCorr s_prep sp_prep) (hcorr' : ScannerSurfCorr s' sp_a)
    (hpeek : s_prep.peek? = some c)
    (h_depth : s_prep.flowLevel = 0)
    (h_dispatch : scanNextToken_dispatchContent s_prep c = .ok s')
    (h_not_doc : s_prep.col = 0 → atDocumentBoundary s_prep = false)
    (h_floor : n + 1 ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf s_prep)
    (h_ceil : L4YAML.Proofs.PreprocessIndentStable.IndentCeil s_prep (n + 1))
    (h_nic : s_prep.needIndentCheck = false)
    (h_nd : s_prep.allowDirectives = false)
    (h_lo : -1 ≤ s_prep.currentIndent) :
    ∃ ev_n, TSLYamlStream sp_start s' sp_block ev_c (ev_o ++ ev_n) [] ∧
      TPendingNodeF P sp_start s' false sp_block sp_a ev_c (ev_o ++ ev_n) [] :=
  content_step_at hS h_sep (fun sp_m ev h => h_close sp_m ev (.node n .blockIn _ _ _ h))
    arm hcorr hcorr' hpeek h_depth h_dispatch h_not_doc h_floor h_ceil h_nic h_nd (fun h => absurd h (Nat.succ_ne_zero n))
    (fun h => absurd h (Nat.succ_ne_zero n)) h_lo

/-- **The content step behind `:`** (item 534, the twin of `accum_content_on_pendingMapValue_indented`'s
content sites): the value reads at `n + 1` and fills `[189]`'s `.blockOut` slot re-labelled. -/
lemma content_step_mapValue {P : SurfPos → List Event → Prop} {n : Nat} {sp_start sp_block sp_scan sp_prep sp_a : SurfPos}
    {s_prep s' : ScannerState} {c : Char} {ev_c ev_o : List Event}
    (hS : TSLYamlStream sp_start s_prep sp_block ev_c ev_o [])
    (h_close : ∀ sp_mid ev_n, TBlockNode (n + 1) .blockOut sp_scan sp_mid ev_n →
      P sp_mid (ev_c ++ ev_o ++ ev_n))
    (h_sep : SSeparate (n + 1) .flowOut sp_scan sp_prep)
    (arm : ContentArm s_prep s' c sp_prep sp_a)
    (hcorr : ScannerSurfCorr s_prep sp_prep) (hcorr' : ScannerSurfCorr s' sp_a)
    (hpeek : s_prep.peek? = some c)
    (h_depth : s_prep.flowLevel = 0)
    (h_dispatch : scanNextToken_dispatchContent s_prep c = .ok s')
    (h_not_doc : s_prep.col = 0 → atDocumentBoundary s_prep = false)
    (h_floor : n + 1 ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf s_prep)
    (h_ceil : L4YAML.Proofs.PreprocessIndentStable.IndentCeil s_prep (n + 1))
    (h_nic : s_prep.needIndentCheck = false)
    (h_nd : s_prep.allowDirectives = false)
    (h_lo : -1 ≤ s_prep.currentIndent) :
    ∃ ev_n, TSLYamlStream sp_start s' sp_block ev_c (ev_o ++ ev_n) [] ∧
      TPendingNodeF P sp_start s' false sp_block sp_a ev_c (ev_o ++ ev_n) [] :=
  content_step_at hS h_sep (fun sp_m ev h => h_close sp_m ev (TBlockNode.blockOut_of_blockIn h))
    arm hcorr hcorr' hpeek h_depth h_dispatch h_not_doc h_floor h_ceil h_nic h_nd (fun h => absurd h (Nat.succ_ne_zero n))
    (fun h => absurd h (Nat.succ_ne_zero n)) h_lo


/-- What the scanner takes behind a stream-level tab-led line is what the premise allows. -/
lemma tabNextOk_of_streamTab {s_prep : ScannerState} {c : Char} {ci : Int} {fl : Bool} {sp_mid sp_prep : SurfPos}
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep) (hpeek : s_prep.peek? = some c)
    (h : L4YAML.Proofs.LandingTab.StreamTabAt ci fl s_prep.peek? sp_mid) (h_top : ci < 0) (h_fl : fl = false) :
    ∀ j sx, SIndent j sp_mid sx → sx.chars.head? = some '\t' → tabNextOk sp_prep.chars = true := by
  intro j sx hi hx
  obtain ⟨rest, hr⟩ := L4YAML.Proofs.ScannerCoupling.peek_some_chars s_prep sp_prep c hcorr_prep hpeek
  rw [hr]
  rcases h h_top h_fl j sx hi hx with h | h | ⟨c', h, hc'⟩
  · rw [hpeek] at h; cases h
  · rw [hpeek] at h; cases h; rfl
  · rw [hpeek] at h; cases h
    unfold L4YAML.Proofs.LandingTab.streamTabNext at hc'
    simp only [tabNextOk, hc', Bool.or_true]

/-- **The stream-level tab premise, paid by preprocessing** (§6.1 at the stream level): with no block
open and outside flow, the landing behind a park is not a tab-led line before a plain or block scalar.
The armed indent check is read at the park's own state, at a line start only; `s` is the park or a
position whose span to the park ends in a non-white character. -/
lemma topTab_of_preprocess {sc s_prep : ScannerState} {c : Char} {s sp_scan sp_prep : SurfPos}
    (h_corr : ScannerSurfCorr sc sp_scan) (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_top : sc.currentIndent < 0) (h_fl : sc.inFlow = false)
    (h_nic : sp_scan.col = 0 → sc.needIndentCheck = true)
    (h_s : s = sp_scan ∨ (0 < sp_scan.col ∧ L4YAML.Proofs.Serialization.TraceOf.ContentBridge.LastNonWhite s sp_scan)) :
    TopTabOk 0 s sp_prep := by
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk, h_lt⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol sc sp_scan s_prep c h_corr h_pre
  obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
  have hpeek := L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre
  obtain rfl : sp_prep = sp_ws := by
    cases h_pk with
    | inl h => exact h
    | inr h => rw [hpeek] at h; cases h
  have h_sufs : sp_scan.chars <:+ s.chars := by
    rcases h_s with rfl | ⟨-, h⟩
    · exact List.suffix_refl _
    · exact L4YAML.Proofs.Serialization.TraceOf.ContentBridge.lastNonWhite_suffix h
  by_cases hc0 : sp_mid.col = 0
  · have hmid : sp_mid.chars <:+ sp_scan.chars := by
      rcases h_disj with ⟨h, -⟩ | ⟨rfl, -⟩
      · exact L4YAML.Proofs.StreamAccum.sslCommentsFrom_suffix h
      · exact List.suffix_refl _
    have hg : sc.needIndentCheck = true ∨ sp_mid ≠ sp_scan := by
      by_cases he : sp_mid = sp_scan
      · subst he; exact Or.inl (h_nic hc0)
      · exact Or.inr he
    exact L4YAML.Proofs.Serialization.TraceOf.ContentBridge.topTab_landed h_ws hc0 (hmid.trans h_sufs)
      (tabNextOk_of_streamTab hcorr_prep hpeek (h_lt hg).2 h_top h_fl)
  · rcases h_disj with ⟨-, h, -⟩ | ⟨rfl, -⟩
    · exact absurd h hc0
    · exact L4YAML.Proofs.Serialization.TraceOf.ContentBridge.topTab_inline h_ws (by omega) (h_s.imp id (·.2))

/-- **The separation a content step lands with, off preprocessing** (item 534, the fold's half of the
indicator parks): `indentedValue_reads_at_any_indent`'s five readings, folded to the two the trace side
spends — `s-separate(m)` from the park to the landing with the content floor at the dispatch state
(`preprocess_some_floor_at_landing`), or the DEDENT, where the value is not this park's. -/
lemma content_sep_of_preprocess {m : Nat} {sc s_prep s_ad s' : ScannerState} {c : Char}
    {sp_scan sp_prep sp_a : SurfPos}
    (h_ad : s_ad = if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep)
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m)
    (h_col : m ≤ sp_scan.col) (h_col0 : 0 < sp_scan.col)
    (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc)
    (h_corr : ScannerSurfCorr sc sp_scan)
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep) (hcorr' : ScannerSurfCorr s' sp_a)
    (h_preprocess : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_not_doc : s_ad.col = 0 → atDocumentBoundary s_ad = false)
    (h_flow : s_ad.inFlow = false)
    (h_dispatch : scanNextToken_dispatchContent s_ad c = .ok s')
    (h_src : L4YAML.Proofs.StreamAccum.SlotGateAt s_prep) :
    (SSeparate m .flowOut sp_scan sp_prep ∧
        m ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf s_ad) ∨
      L4YAML.Proofs.FlowIndexLift.DedentLanding m sp_scan sp_prep := by
  subst h_ad
  have h_fl : ∀ {cc : YamlContext}, SSeparate m cc sp_scan sp_prep →
      m ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) := by
    intro cc h
    have h1 := L4YAML.Proofs.StreamAccum.preprocess_some_floor_at_landing h_preprocess h_floor.2
      (by rw [← hcorr_prep.col_eq]; exact L4YAML.Proofs.StreamAccum.separate_col_ge h h_col)
    rw [L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf_congr
      (t := s_prep) (by split <;> rfl)]
    exact h1
  rcases L4YAML.Proofs.StreamAccum.indentedValue_reads_at_any_indent (h_src := h_src) sc sp_scan m
      s_prep s' c sp_prep sp_a h_floor h_col0 h_next hcorr_prep hcorr' h_corr h_preprocess h_not_doc
      h_flow h_dispatch with
    ⟨_, h_sep, -⟩ | ⟨_, _, h_sep, -⟩ | ⟨-, -, h_sep, -⟩ | ⟨_, -, -, -, h_sep, -⟩ | h_ded
  · exact Or.inl ⟨h_sep, h_fl h_sep⟩
  · have h : SSeparate m .flowOut sp_scan sp_prep := by unfold SSeparate; exact h_sep
    exact Or.inl ⟨h, h_fl h⟩
  · have h : SSeparate m .flowOut sp_scan sp_prep := by unfold SSeparate at h_sep ⊢; exact h_sep
    exact Or.inl ⟨h, h_fl h⟩
  · exact Or.inl ⟨h_sep, h_fl h_sep⟩
  · exact Or.inr (h_ded h_floor)

/-- **The parks a content step is routed off by its separation alone** (item 534): the park's route
and the indentation `m` its node reads at — `n + 1` behind `-` and `:`, the run's own `n` behind a
property run (a silent value only), `0` behind `---`.  `ev` is the open document's events. -/
inductive ContentPark (P : SurfPos → List Event → Prop) (sp_scan : SurfPos) (c : Char) (ev_c : List Event) :
    Nat → List Event → Prop where
  | block (n : Nat) (ev_o : List Event)
      (h_close : ∀ sp_mid ev_n, TBlockIndented n .blockIn sp_scan sp_mid ev_n →
        P sp_mid (ev_c ++ ev_o ++ ev_n)) :
      ContentPark P sp_scan c ev_c (n + 1) ev_o
  | mapValue (n : Nat) (ev_o : List Event)
      (h_close : ∀ sp_mid ev_n, TBlockNode (n + 1) .blockOut sp_scan sp_mid ev_n →
        P sp_mid (ev_c ++ ev_o ++ ev_n)) :
      ContentPark P sp_scan c ev_c (n + 1) ev_o
  | props (n : Nat) (sp_node sp_p : SurfPos) (ev_o ev_p : List Event)
      (h_sep : SSeparate n .flowOut sp_node sp_p)
      (h_props : TCNsProperties n .flowOut sp_p sp_scan ev_p)
      (h_route : ∀ sp_m ev_n, TBlockNode n .blockIn sp_node sp_m ev_n →
        P sp_m (ev_c ++ ev_o ++ ev_n))
      (h_value : c ≠ '&' ∧ c ≠ '!' ∧ c ≠ '*')
      (h_tab : TopTabOk n sp_node sp_p) :
      ContentPark P sp_scan c ev_c n (ev_o ++ ev_p)
  | docStart (ed : List Event)
      (h_doc_route : ∀ sp_end eb, TLExplicitOpen sp_scan sp_end eb →
        P sp_end (ev_c ++ .beginDocument :: ed ++ eb)) :
      ContentPark P sp_scan c ev_c 0 (.beginDocument :: ed)

/-- **The content step off a park, one fold step** (item 534, the twin of `accum_content_pending`'s
`pendingBlock` / `pendingMapValue` / `pendingProps` / `pendingDocStart` content arms): from the park's
own state `sc` — its floor at the park's reading index `m`, its column, the separator behind it —
preprocessing lands the content at `s-separate(m)` and the park's route takes the node
(`content_step_block`, `content_step_mapValue`, `content_step_props`, `content_step_docStart`); or the
landing is the DEDENT and the park is not this step's. -/
lemma content_step_park {P : SurfPos → List Event → Prop} {m : Nat} {sp_start sp_block sp_scan sp_prep sp_a : SurfPos}
    {sc s_prep s_ad s' : ScannerState} {c : Char} {ev_c ev : List Event}
    (hS : TSLYamlStream sp_start s_ad sp_block ev_c ev [])
    (park : ContentPark P sp_scan c ev_c m ev)
    (h_ad : s_ad = if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep)
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m)
    (h_ceil : L4YAML.Proofs.PreprocessIndentStable.IndentCeil s_ad m)
    (h_col : m ≤ sp_scan.col) (h_col0 : 0 < sp_scan.col)
    (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc)
    (h_corr : ScannerSurfCorr sc sp_scan)
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep) (hcorr' : ScannerSurfCorr s' sp_a)
    (h_preprocess : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (arm : ContentArm s_ad s' c sp_prep sp_a)
    (h_depth : s_ad.flowLevel = 0)
    (h_dispatch : scanNextToken_dispatchContent s_ad c = .ok s')
    (h_not_doc : s_ad.col = 0 → atDocumentBoundary s_ad = false)
    (h_src : L4YAML.Proofs.StreamAccum.SlotGateAt s_prep)
    (h_top : m = 0 → s_ad.currentIndent < 0)
    (h_top_sc : m = 0 → sc.currentIndent < 0)
    (h_lo : -1 ≤ s_ad.currentIndent) :
    (∃ ev_n, TSLYamlStream sp_start s' sp_block ev_c (ev ++ ev_n) [] ∧
        TPendingNodeF P sp_start s' false sp_block sp_a ev_c (ev ++ ev_n) []) ∨
      L4YAML.Proofs.FlowIndexLift.DedentLanding m sp_scan sp_prep := by
  have h_nic : s_ad.needIndentCheck = false := by
    have h_nf : s_prep.inFlow = false := by
      have : s_prep.flowLevel = 0 := by rw [h_ad] at h_depth; split at h_depth <;> exact h_depth
      unfold ScannerState.inFlow; rw [this]; rfl
    have := L4YAML.Proofs.StreamAccum.preprocess_nic_false_of_noflow sc s_prep c h_preprocess h_nf
    rw [h_ad]; split <;> exact this
  have h_tabs : ∀ s, (s = sp_scan ∨ L4YAML.Proofs.Serialization.TraceOf.ContentBridge.LastNonWhite s sp_scan) → TopTabOk m s sp_prep :=
    fun s hs hm => by
      subst hm
      have h_fl0 : sc.inFlow = false := by
        have h1 : s_prep.flowLevel = 0 := by rw [h_ad] at h_depth; split at h_depth <;> exact h_depth
        rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_preprocess] at h1
        unfold ScannerState.inFlow; rw [h1]; rfl
      exact topTab_of_preprocess h_corr hcorr_prep h_preprocess (h_top_sc rfl) h_fl0
        (fun h => absurd h (by have := h_col0; omega)) (hs.imp id (fun h => ⟨h_col0, h⟩)) rfl
  have hcorr_ad : ScannerSurfCorr s_ad sp_prep := by
    rw [h_ad]; exact L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hcorr_prep
  have hpeek : s_ad.peek? = some c := by
    rw [h_ad]
    have := L4YAML.Proofs.StreamAccum.preprocess_some_peek h_preprocess
    split <;> exact this
  have h_nd : s_ad.allowDirectives = false := by
    rw [h_ad]; exact L4YAML.Proofs.StreamAccum.allowDirectives_update_false _
  rcases content_sep_of_preprocess h_ad h_floor h_col h_col0 h_next h_corr hcorr_prep hcorr'
      h_preprocess h_not_doc (by unfold ScannerState.inFlow; rw [h_depth]; rfl) h_dispatch h_src with
    ⟨h_sep, h_fl⟩ | h_ded
  · refine Or.inl ?_
    cases park with
    | block n _ h_close =>
      exact content_step_block hS h_close h_sep arm hcorr_ad hcorr' hpeek h_depth h_dispatch
        h_not_doc h_fl h_ceil h_nic h_nd h_lo
    | mapValue n _ h_close =>
      exact content_step_mapValue hS h_close h_sep arm hcorr_ad hcorr' hpeek h_depth h_dispatch
        h_not_doc h_fl h_ceil h_nic h_nd h_lo
    | props _ sp_node sp_p ev_o ev_p h_sepP h_props h_route h_value h_tabP =>
      exact ⟨[], by
        simpa using content_step_props hS h_sepP h_props h_route h_sep arm hcorr_ad hcorr' hpeek
          h_depth h_dispatch h_not_doc h_fl h_ceil h_value h_nd h_tabP (h_tabs _ (.inl rfl))
            (h_tabs _ (.inr (L4YAML.Proofs.Serialization.TraceOf.ContentBridge.lastNonWhite_pre (L4YAML.Proofs.SurfaceSpan.sSeparate_suffix h_sepP)
              (L4YAML.Proofs.Serialization.TraceOf.ContentBridge.props_last h_props)))) h_lo⟩
    | docStart ed h_doc_route =>
      have h0 : SSeparateLines 0 sp_scan sp_prep := by unfold SSeparate at h_sep; exact h_sep
      simpa using content_step_docStart hS h_doc_route h0 arm hcorr_ad hcorr' hpeek h_depth h_dispatch h_nic
        h_not_doc h_nd (h_top rfl) (h_tabs _ (.inl rfl)) h_lo
  · exact Or.inr h_ded

/-- §6.1 behind the block `?`: the position `scanKey` leaves outside flow is not a tab. -/
lemma noTabAt_of_scanKey {s s' : ScannerState} {sp' : SurfPos} (h_nf : s.inFlow = false)
    (hk : scanKey s = .ok s') (hcorr' : ScannerSurfCorr s' sp') : NoTabAt sp' := fun h =>
  match sp', hcorr', h with
  | ⟨c :: r, _⟩, hc, h => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact L4YAML.Proofs.PreprocessIndentStable.scanKey_peek_ne_tab h_nf hk
      (L4YAML.Proofs.ScalarProduction.corr_peek_head hc)

/-- The block-key lookahead is paid by the dispatch that takes `?`. -/
lemma blockQuestionAt_of_dispatch {s s' : ScannerState} {sp sp' : SurfPos}
    (h_nf : s.inFlow = false) (h_dispatch : scanNextToken_dispatchBlockIndicators s '?' = .ok (some s'))
    (hcorr : ScannerSurfCorr s sp) (h_lit : GLit '?' sp sp')
    (hcorr' : ScannerSurfCorr s' sp') : BlockQuestionAt sp' := by
  have hk := L4YAML.Proofs.StreamAccum.dispatchBlock_question_scanKey h_dispatch
  refine ⟨noTabAt_of_scanKey h_nf hk hcorr', ?_⟩
  have hcand : isKeyCandidate s = true := by
    unfold scanNextToken_dispatchBlockIndicators at h_dispatch
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
      show (('?' : Char) == '-') = false from by decide, Bool.false_and,
      show (('?' : Char) == '?') = true from by decide, Bool.true_and,
      show (('?' : Char) == ':') = false from by decide,
      Bool.false_eq_true, ite_false] at h_dispatch
    split at h_dispatch
    · rename_i h
      simp only [Bool.and_eq_true] at h
      first | exact h.1 | exact h.1.1
    · cases h_dispatch
  cases h_lit with
  | mk rest col =>
    cases rest with
    | nil => rfl
    | cons c tail =>
      have hp : s.peekAt? 1 = some c := by
        unfold ScannerState.peekAt?
        have hlt : s.offset < s.inputEnd := by
          rw [hcorr.end_eq]
          exact match hcorr.chars_from with | .cons _ h _ _ _ _ => h
        rw [peekAtLoop_step hlt]
        have ht := chars_from_cons_tail hcorr.chars_from
        have hlt' : (String.Pos.Raw.next s.input ⟨s.offset⟩).byteIdx < s.inputEnd := by
          rw [hcorr.end_eq]
          exact match ht with | .cons _ h _ _ _ _ => h
        exact peekAtLoop_cons hlt' ht
      simpa [isKeyCandidate, hp, h_nf, Option.all] using hcand

/-- **`?`**, the first block-indicator step on this side.  The S side has no park of its own for the
explicit key: `question_open_map` parks it in `pendingMapValue k`, closed through `[191]`'s key slot
(`explicitEmpty` over `TBlockIndented.node`).  `scanKey` pushes `blockMappingStart` (when it opens the
mapping) and `key`, both silent, so the open trace does not move. -/
lemma question_step {P : SurfPos → List Event → Prop} {k : Nat} {sp_start sp_block sp_ind : SurfPos} {s_ad s' : ScannerState}
    {ev_c ev_o : List Event}
    (hS : TSLYamlStream sp_start s_ad sp_block ev_c ev_o [])
    (hcorr : ScannerSurfCorr s_ad sp_ind) (hpeek : s_ad.peek? = some '?')
    (h_dispatch : scanNextToken_dispatchBlockIndicators s_ad '?' = .ok (some s'))
    (h_nd : s_ad.allowDirectives = false) (h_nf : s_ad.inFlow = false)
    (h_route : ∀ sp₂ sp_k ev, GLit '?' sp_ind sp₂ → BlockQuestionAt sp₂ →
      TBlockIndented k .blockOut sp₂ sp_k ev → P sp_k (ev_c ++ ev_o ++ ev))
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentAt s' (k + 1)) (h_next : L4YAML.Proofs.StreamAccum.NextIsSep s')
    (h_col : sp_ind.col = k) :
    ∃ sp', GLit '?' sp_ind sp' ∧ ScannerSurfCorr s' sp' ∧
      TSLYamlStream sp_start s' sp_block ev_c ev_o [] ∧
      TPendingNodeF P sp_start s' false sp_block sp' ev_c ev_o [] := by
  obtain ⟨sp', h_lit, hcorr'⟩ :=
    L4YAML.Proofs.StreamAccum.dispatchBlockKey_full_prod _ sp_ind hcorr hpeek h_dispatch
  have hk := L4YAML.Proofs.StreamAccum.dispatchBlock_question_scanKey h_dispatch
  have h_q := blockQuestionAt_of_dispatch h_nf h_dispatch hcorr h_lit hcorr'
  have key : ∀ (t : ScannerState) (v : YamlToken), tokenEvent v = none → v ≠ .documentStart →
      (∀ h pfx, v ≠ .tagDirective h pfx) → ∀ e, goOut t.tokens.toList [] = (e, []) →
      goOut (t.emit v).tokens.toList [] = (e, []) := by
    intro t v hv hds hdir e he
    have htok : (t.emit v).tokens.toList = t.tokens.toList ++ [FlowBridge.indicatorTok t v] := by
      simp [ScannerState.emit, FlowBridge.indicatorTok]
    rw [htok, goOut_append, he, FlowBridge.goOut_indicator t v hv [] hds hdir]; simp
  have hpm : goOut (pushMappingIndent s_ad s_ad.col).tokens.toList [] = (ev_c ++ ev_o, []) := by
    unfold pushMappingIndent
    split
    · exact key s_ad .blockMappingStart rfl (by simp) (by simp) _ hS.events
    · exact hS.events
  have hev : goOut s'.tokens.toList [] = (ev_c ++ ev_o, []) := by
    rw [L4YAML.Proofs.DirectiveRuns.scanKey_tokens s_ad s' hk]
    split
    · exact key _ .key rfl (by simp) (by simp) _ hpm
    · exact key _ .key rfl (by simp) (by simp) _ hS.events
  exact ⟨sp', h_lit, hcorr', ⟨hS.stream, hev⟩,
    .pendingKey _ _ k _ _ (fun sp_mid ev_n h =>
      h_route _ _ _ h_lit h_q h) h_floor.1 h_next ((L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h_dispatch).trans h_nd)
      (by have := L4YAML.Proofs.StreamAccum.glit_col h_lit; omega)
      (L4YAML.Proofs.PreprocessIndentStable.scanKey_simpleKeyAllowed hk) (not_nodeLast_scanKey hk) h_floor.2⟩

/-- A silent token pushed on the stream leaves the events where they were. -/
lemma events_emit (t : ScannerState) (v : YamlToken) (hv : tokenEvent v = none)
    (hds : v ≠ .documentStart) (hdir : ∀ h pfx, v ≠ .tagDirective h pfx) (e : List Event)
    {p : List String}
    (he : goOut t.tokens.toList [] = (e, p)) : goOut (t.emit v).tokens.toList [] = (e, p) := by
  have htok : (t.emit v).tokens.toList = t.tokens.toList ++ [FlowBridge.indicatorTok t v] := by
    simp [ScannerState.emit, FlowBridge.indicatorTok]
  rw [htok, goOut_append, he, FlowBridge.goOut_indicator t v hv p hds hdir]; simp

/-- A silent token written over a `placeholder` leaves `goOut` where it was (the implicit key's
`blockMappingStart` / `key`, which `scanValuePrepare` writes into the saved key's two slots). -/
lemma goOut_set_silent (y : Positioned YamlToken) (hv : tokenEvent y.val = none)
    (hds : y.val ≠ .documentStart) (hdir : ∀ h pfx, y.val ≠ .tagDirective h pfx) :
    ∀ (L : List (Positioned YamlToken)) (j : Nat) (p : List String),
      (∀ t, L[j]? = some t → t.val = .placeholder) → goOut (L.set j y) p = goOut L p := by
  intro L
  induction L with
  | nil => intro j p _; simp
  | cons t ts ih =>
    intro j p hL
    cases j with
    | zero =>
      have ht : t.val = .placeholder := hL t (by simp)
      rw [List.set_cons_zero, goOut_silent y hv hds hdir,
        goOut_silent t (by rw [ht]; rfl) (by rw [ht]; simp) (by rw [ht]; simp)]
    | succ j =>
      have h1 : (t :: ts).set (j + 1) y = [t] ++ ts.set j y := by simp
      have h2 := goOut_append [t] ts p
      simp only [List.singleton_append] at h2
      rw [h1, goOut_append, ih j _ (fun u hu => hL u (by simpa using hu)), h2]

/-- `scanValue`'s tokens: the prepared state's, and `value`. -/
lemma scanValue_tokens (s s' : ScannerState) (h : scanValue s = .ok s') :
    s'.tokens = ((scanValuePrepare (scanValueClearKey s)).emit .value).tokens := by
  unfold scanValue at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals (first
    | contradiction
    | (injection h with h_eq; subst h_eq
       simp [L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens]))

/-- `:` leaves its own token last. -/
lemma not_entryLast_scanValue {s s' : ScannerState} (h : scanValue s = .ok s')
    (h_ivl : s'.implicitValueLine = some s'.line) : ¬ EntryLast s' := by
  rintro ⟨t, ht, hv⟩
  rw [scanValue_tokens s s' h] at ht
  simp only [ScannerState.emit, Array.back?_push] at ht
  obtain rfl := Option.some.inj ht
  rcases hv with hv | hv | ⟨-, hv⟩
  · cases hv
  · cases hv
  · exact hv h_ivl

/-- `:` leaves no property's token last (item 737). -/
lemma not_propLast_scanValue {s s' : ScannerState} (h : scanValue s = .ok s') : ¬ PropLast s' := by
  rintro ⟨t, ht, hv⟩
  rw [scanValue_tokens s s' h] at ht
  simp only [ScannerState.emit, Array.back?_push] at ht
  obtain rfl := Option.some.inj ht
  cases hv

/-- `:` leaves no node's last token (item 691). -/
lemma not_nodeLast_scanValue {s s' : ScannerState} (h : scanValue s = .ok s') : ¬ NodeLast s' := by
  rintro ⟨t, ht, hv⟩
  rw [scanValue_tokens s s' h] at ht
  simp only [ScannerState.emit, Array.back?_push] at ht
  obtain rfl := Option.some.inj ht
  rcases hv with hv | hv | hv <;> cases hv

/-- A `-` / `?` / `:` step's last token is its indicator's. -/
lemma not_nodeLast_dispatchBlock {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) : ¬ NodeLast s' := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · cases h
    · rename_i t hk
      obtain rfl : t = s' := by simpa using h
      exact not_nodeLast_scanBlockEntry hk
  · split at h
    · split at h
      · cases h
      · rename_i t hk
        obtain rfl : t = s' := by simpa using h
        exact not_nodeLast_scanKey hk
    · split at h
      · split at h
        · cases h
        · rename_i t hk
          obtain rfl : t = s' := by simpa using h
          exact not_nodeLast_scanValue hk
      · cases h

/-- A `-` / `?` / `:` step's last token is no property's (item 769). -/
lemma not_propLast_dispatchBlock {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) : ¬ PropLast s' := by
  have h_e : ∀ {a b : ScannerState}, scanBlockEntry a = .ok b → ¬ PropLast b := fun {a b} h => by
    rintro ⟨t, ht, hv⟩
    rw [L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens a b h] at ht
    simp only [ScannerState.emit, Array.back?_push] at ht
    obtain rfl := Option.some.inj ht
    cases hv
  have h_k : ∀ {a b : ScannerState}, scanKey a = .ok b → ¬ PropLast b := fun {a b} h => by
    rintro ⟨t, ht, hv⟩
    rw [L4YAML.Proofs.DirectiveRuns.scanKey_tokens a b h] at ht
    simp only [ScannerState.emit, Array.back?_push] at ht
    obtain rfl := Option.some.inj ht
    cases hv
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · cases h
    · rename_i t hk
      obtain rfl : t = s' := by simpa using h
      exact h_e hk
  · split at h
    · split at h
      · cases h
      · rename_i t hk
        obtain rfl : t = s' := by simpa using h
        exact h_k hk
    · split at h
      · split at h
        · cases h
        · rename_i t hk
          obtain rfl : t = s' := by simpa using h
          exact not_propLast_scanValue hk
      · cases h

/-- A `-` / `?` / `:` step leaves no finished park (item 769). -/
lemma not_finishedLast_dispatchBlock {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) : ¬ FinishedLast s' :=
  fun hf => hf.elim (not_nodeLast_dispatchBlock h) fun hp => not_propLast_dispatchBlock h hp.1

/-- `scanValuePrepare` leaves the events where they were, the saved key's two slots being
`placeholder`s: it writes `blockMappingStart` / `key` over them, or pushes `blockMappingStart`. -/
lemma scanValuePrepare_events (s : ScannerState) (e : List Event) {p : List String}
    (h_slots : s.simpleKey.possible = true → ∀ i t,
      i = s.simpleKey.tokenIndex ∨ i = s.simpleKey.tokenIndex + 1 →
      s.tokens.toList[i]? = some t → t.val = .placeholder)
    (he : goOut s.tokens.toList [] = (e, p)) :
    goOut (scanValuePrepare s).tokens.toList [] = (e, p) := by
  unfold scanValuePrepare
  split
  · rename_i hp
    have hs := h_slots hp
    have one : ∀ (y : Positioned YamlToken), y.val = .key →
        goOut (s.tokens.toList.set (s.simpleKey.tokenIndex + 1) y) [] = (e, p) := fun y hy => by
      rw [goOut_set_silent y (by rw [hy]; rfl) (by rw [hy]; simp) (by rw [hy]; simp) _ _ _
        (fun t ht => hs _ t (Or.inr rfl) ht)]
      exact he
    split
    · split
      · simp only [Array.toList_setIfInBounds]
        rw [goOut_set_silent _ rfl (by simp) (by simp) _ _ _ (fun t ht => hs _ t (Or.inr rfl)
            (by rwa [List.getElem?_set_ne (by omega)] at ht)),
          goOut_set_silent _ rfl (by simp) (by simp) _ _ _ (fun t ht => hs _ t (Or.inl rfl) ht)]
        exact he
      · simpa only [Array.toList_setIfInBounds] using one _ rfl
    · simpa only [Array.toList_setIfInBounds] using one _ rfl
  · split
    · exact he
    · split
      · unfold pushMappingIndent
        split
        · exact events_emit s .blockMappingStart rfl (by simp) (by simp) _ he
        · exact he
      · exact he

/-- **The `-` step, T side**: at a `-` the dispatcher takes, the stream's events are unchanged
(`blockSequenceStart` and `blockEntry` are silent) and the scanner parks in `pendingBlock` behind the
indicator, the entry's node closing the stream through the `-`'s route. -/
lemma dash_step {P : SurfPos → List Event → Prop} {n : Nat} {sp_start sp_block sp_ind : SurfPos} {s_ad s' : ScannerState}
    {ev_c ev_o : List Event}
    (hS : TSLYamlStream sp_start s_ad sp_block ev_c ev_o [])
    (hcorr : ScannerSurfCorr s_ad sp_ind) (hpeek : s_ad.peek? = some '-')
    (h_dispatch : scanNextToken_dispatchBlockIndicators s_ad '-' = .ok (some s'))
    (h_nd : s_ad.allowDirectives = false)
    (h_route : ∀ sp' sp_k ev, GLit '-' sp_ind sp' → GNot SNsChar sp' →
      TBlockIndented n .blockIn sp' sp_k ev → P sp_k (ev_c ++ ev_o ++ ev))
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentAt s' (n + 1)) (h_next : L4YAML.Proofs.StreamAccum.NextIsSep s')
    (h_col : sp_ind.col = n) :
    ∃ sp', GLit '-' sp_ind sp' ∧ GNot SNsChar sp' ∧ ScannerSurfCorr s' sp' ∧
      TSLYamlStream sp_start s' sp_block ev_c ev_o [] ∧
      TPendingNodeF P sp_start s' false sp_block sp' ev_c ev_o [] := by
  obtain ⟨sp', h_lit, h_not, hcorr'⟩ :=
    L4YAML.Proofs.StreamAccum.dispatchBlockEntry_full_prod _ sp_ind hcorr hpeek h_dispatch
  have hk := L4YAML.Proofs.StreamAccum.dispatchBlock_dash_scanBlockEntry h_dispatch
  have hps : goOut (pushSequenceIndent s_ad s_ad.col).tokens.toList [] = (ev_c ++ ev_o, []) := by
    unfold pushSequenceIndent
    split
    · exact events_emit s_ad .blockSequenceStart rfl (by simp) (by simp) _ hS.events
    · exact hS.events
  have hev : goOut s'.tokens.toList [] = (ev_c ++ ev_o, []) := by
    rw [L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens s_ad s' hk]
    split
    · exact events_emit _ .blockEntry rfl (by simp) (by simp) _ hps
    · exact events_emit _ .blockEntry rfl (by simp) (by simp) _ hS.events
  exact ⟨sp', h_lit, h_not, hcorr', ⟨hS.stream, hev⟩,
    .pendingBlock _ _ n _ _ (fun sp_mid ev_n h => h_route _ _ _ h_lit h_not h) h_floor.1 h_next ((L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h_dispatch).trans h_nd)
      (by rw [L4YAML.Proofs.StreamAccum.glit_col h_lit, h_col])
      (L4YAML.Proofs.PreprocessIndentStable.dispatchBlockEntry_simpleKeyAllowed h_dispatch) (not_nodeLast_scanBlockEntry hk)
      (by
        have hc : (if !s_ad.inFlow then pushSequenceIndent s_ad s_ad.col else s_ad).col = s_ad.col := by
          unfold pushSequenceIndent; repeat' split
          all_goals rfl
        have := hcorr.col_eq
        rw [L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens s_ad s' hk]
        simp only [ScannerState.emit, Array.back?_push]
        exact ⟨_, rfl, rfl, by show (if !s_ad.inFlow then pushSequenceIndent s_ad s_ad.col else s_ad).col = n; omega⟩) h_floor.2⟩

/-- The `:` step's stream half: the events stand, whatever the park behind the indicator. -/
lemma colon_step_stream {sp_start sp_block sp_ind : SurfPos} {s_ad s' : ScannerState}
    {ev_c ev_o : List Event}
    (hS : TSLYamlStream sp_start s_ad sp_block ev_c ev_o [])
    (hcorr : ScannerSurfCorr s_ad sp_ind) (hpeek : s_ad.peek? = some ':')
    (h_dispatch : scanNextToken_dispatchBlockIndicators s_ad ':' = .ok (some s'))
    (h_slots : s_ad.simpleKey.possible = true → ∀ i t,
      i = s_ad.simpleKey.tokenIndex ∨ i = s_ad.simpleKey.tokenIndex + 1 →
      s_ad.tokens.toList[i]? = some t → t.val = .placeholder) :
    ∃ sp', GLit ':' sp_ind sp' ∧ ScannerSurfCorr s' sp' ∧
      TSLYamlStream sp_start s' sp_block ev_c ev_o [] := by
  obtain ⟨sp', h_lit, hcorr'⟩ :=
    L4YAML.Proofs.StreamAccum.dispatchBlockValue_full_prod _ sp_ind hcorr hpeek h_dispatch
  have hk := L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h_dispatch
  have hkc : goOut (scanValuePrepare (scanValueClearKey s_ad)).tokens.toList [] =
      (ev_c ++ ev_o, []) := by
    rcases L4YAML.Proofs.ScannerCorrectness.scanValueClearKey_identity_or_clear s_ad with h | ⟨hp, ht⟩
    · rw [h]; exact scanValuePrepare_events s_ad _ h_slots hS.events
    · exact scanValuePrepare_events _ _ (fun h => by rw [hp] at h; cases h) (by rw [ht]; exact hS.events)
  have hev : goOut s'.tokens.toList [] = (ev_c ++ ev_o, []) := by
    rw [scanValue_tokens s_ad s' hk]
    exact events_emit _ .value rfl (by simp) (by simp) _ hkc
  exact ⟨sp', h_lit, hcorr', ⟨hS.stream, hev⟩⟩

/-- **The `:` step, T side**: at a `:` the dispatcher takes, the stream's events are unchanged — the
implicit key's `blockMappingStart` / `key` go over the saved key's `placeholder` slots (`h_slots`), and
`value` is silent — and the scanner parks in `pendingMapValue` behind the indicator. -/
lemma colon_step {P : SurfPos → List Event → Prop} {n : Nat} {sp_start sp_block sp_ind : SurfPos} {s_ad s' : ScannerState}
    {ev_c ev_o : List Event}
    (hS : TSLYamlStream sp_start s_ad sp_block ev_c ev_o [])
    (hcorr : ScannerSurfCorr s_ad sp_ind) (hpeek : s_ad.peek? = some ':')
    (h_dispatch : scanNextToken_dispatchBlockIndicators s_ad ':' = .ok (some s'))
    (h_nd : s_ad.allowDirectives = false)
    (h_slots : s_ad.simpleKey.possible = true → ∀ i t,
      i = s_ad.simpleKey.tokenIndex ∨ i = s_ad.simpleKey.tokenIndex + 1 →
      s_ad.tokens.toList[i]? = some t → t.val = .placeholder)
    (h_route : ∀ sp' sp_k ev, GLit ':' sp_ind sp' →
      TBlockNode (n + 1) .blockOut sp' sp_k ev → P sp_k (ev_c ++ ev_o ++ ev))
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentAt s' (n + 1)) (h_next : L4YAML.Proofs.StreamAccum.NextIsSep s')
    (h_ivl : s'.implicitValueLine = some s'.line) :
    ∃ sp', GLit ':' sp_ind sp' ∧ ScannerSurfCorr s' sp' ∧
      TSLYamlStream sp_start s' sp_block ev_c ev_o [] ∧
      TPendingNodeF P sp_start s' false sp_block sp' ev_c ev_o [] := by
  obtain ⟨sp', h_lit, hcorr', hS'⟩ := colon_step_stream hS hcorr hpeek h_dispatch h_slots
  have hk := L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h_dispatch
  exact ⟨sp', h_lit, hcorr', hS',
    .pendingMapValue _ _ n _ _ (fun sp_mid ev_n h => h_route _ _ _ h_lit h) h_floor.1 h_next ((L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h_dispatch).trans h_nd) (not_entryLast_scanValue hk h_ivl) (not_nodeLast_scanValue hk) (not_propLast_scanValue hk) h_floor.2⟩

/-- What the block indicator at `sp_ind` closes the stream through, by indicator: the entry behind `-`,
the explicit entry at `?`, the value's node behind `:`. -/
inductive IndicatorRoute (P : SurfPos → List Event → Prop) (s' : ScannerState) (sp_ind : SurfPos) (ev₀ : List Event) :
    Char → Prop where
  | dash (n : Nat)
      (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentAt s' (n + 1))
      (h : ∀ sp' sp_k ev, GLit '-' sp_ind sp' → GNot SNsChar sp' →
        TBlockIndented n .blockIn sp' sp_k ev → P sp_k (ev₀ ++ ev))
      (h_col : sp_ind.col = n) :
      IndicatorRoute P s' sp_ind ev₀ '-'
  | question (k : Nat)
      (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentAt s' (k + 1))
      (h : ∀ sp_k ev, TBlockMapEntry k sp_ind sp_k ev → P sp_k (ev₀ ++ ev))
      (h_col : sp_ind.col = k) :
      IndicatorRoute P s' sp_ind ev₀ '?'
  | colon (n : Nat)
      (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentAt s' (n + 1))
      (h_ivl : s'.implicitValueLine = some s'.line)
      (h : ∀ sp' sp_k ev, GLit ':' sp_ind sp' →
        TBlockNode (n + 1) .blockOut sp' sp_k ev → P sp_k (ev₀ ++ ev)) :
      IndicatorRoute P s' sp_ind ev₀ ':'

/-- **The fold's one step at a block indicator**: `-`, `?` or `:` taken by the dispatcher leaves the
events where they were and parks behind the indicator. -/
lemma indicator_step_park {P : SurfPos → List Event → Prop} {c : Char} {sp_start sp_block sp_ind : SurfPos} {s_ad s' : ScannerState}
    {ev_c ev_o : List Event}
    (hS : TSLYamlStream sp_start s_ad sp_block ev_c ev_o [])
    (hcorr : ScannerSurfCorr s_ad sp_ind) (hpeek : s_ad.peek? = some c)
    (h_dispatch : scanNextToken_dispatchBlockIndicators s_ad c = .ok (some s'))
    (h_nd : s_ad.allowDirectives = false) (h_nf : s_ad.inFlow = false)
    (h_slots : s_ad.simpleKey.possible = true → ∀ i t,
      i = s_ad.simpleKey.tokenIndex ∨ i = s_ad.simpleKey.tokenIndex + 1 →
      s_ad.tokens.toList[i]? = some t → t.val = .placeholder)
    (h_route : IndicatorRoute P s' sp_ind (ev_c ++ ev_o) c) (h_next : L4YAML.Proofs.StreamAccum.NextIsSep s') :
    ∃ sp', GLit c sp_ind sp' ∧ ScannerSurfCorr s' sp' ∧
      TSLYamlStream sp_start s' sp_block ev_c ev_o [] ∧
      TPendingNodeF P sp_start s' false sp_block sp' ev_c ev_o [] := by
  cases h_route with
  | dash n hf h hc =>
    obtain ⟨sp', h1, _, h2, h3, h4⟩ := dash_step (n := n) hS hcorr hpeek h_dispatch h_nd h hf h_next hc
    exact ⟨sp', h1, h2, h3, h4⟩
  | question k hf h hc => exact question_step (k := k) hS hcorr hpeek h_dispatch h_nd h_nf (fun _ _ _ hl hq hk => h _ _ (.explicitEmpty k _ _ _ _ hl hq hk)) hf h_next hc
  | colon n hf hi h => exact colon_step (n := n) hS hcorr hpeek h_dispatch h_nd h_slots h hf h_next hi

end TPendingNode

/-- **The in-flow `?` / `:` step's token side** (item 552): the step leaves the token events where they
were and holds no property run, so the coupling passes to the stack the step's T half returns (its
suffix `ev_g` being the held run's trace — `accum_step_key_pairK`'s last conjunct).  The saved key's
slots, which `:` writes `key` over, are `placeholder`s by the scanner's own `AllKeysPlaceholderInv`. -/
lemma key_step_coupled {sc s_prep s' : ScannerState} {c : Char} {sp_flow sp_scan : SurfPos}
    {ev_pre ev ev_g : List Event} {p : List String}
    (h_pos : 0 < sc.flowLevel)
    (h_akpi : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv sc)
    (h_preprocess : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_dispatch : scanNextToken_dispatchBlockIndicators
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) c = .ok (some s'))
    (h_held : ∀ ev_h, HeldTrace sc sp_flow sp_scan ev_h → ev_g = ev_h)
    (h_coupled : FlowCoupled sc sp_flow sp_scan ev_pre ev p) (sp_flow' sp_scan' : SurfPos) :
    FlowCoupled s' sp_flow' sp_scan' ev_pre (ev ++ ev_g) p := by
  obtain ⟨ev_h, hgo, hH⟩ := h_coupled
  obtain ⟨d, hd⟩ : ∃ d, sc.flowLevel = d + 1 := ⟨sc.flowLevel - 1, by omega⟩
  have hgo_prep : goOut s_prep.tokens.toList [] = (ev_pre ++ (ev ++ ev_g), p) := by
    rw [goOut_preprocess_inFlow (L4YAML.Proofs.StreamAccum.inFlow_of_flowLevel_eq hd) h_preprocess [], hgo, h_held ev_h hH]
    simp
  have h_slots : s_prep.simpleKey.possible = true → ∀ i t,
      i = s_prep.simpleKey.tokenIndex ∨ i = s_prep.simpleKey.tokenIndex + 1 →
      s_prep.tokens.toList[i]? = some t → t.val = .placeholder := by
    intro hp i t hi ht
    obtain ⟨h1, h2, h3, h4⟩ :=
      (L4YAML.Proofs.ScannerPlainScalarValid.preprocess_preserves_AllKeysPlaceholderInv
        sc s_prep c h_preprocess h_akpi).1 hp
    rw [Array.getElem?_toList] at ht
    rcases hi with rfl | rfl
    · rw [Array.getElem?_eq_getElem h1] at ht
      cases ht; exact h3 h1
    · rw [Array.getElem?_eq_getElem h2] at ht
      cases ht; exact h4 h2
  have hfl_ad : (if s_prep.allowDirectives = true then
      { s_prep with allowDirectives := false, documentEverStarted := true }
    else s_prep).flowLevel = sc.flowLevel := by
    rw [← L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel sc s_prep c h_preprocess]; split <;> rfl
  have htok_ad : (if s_prep.allowDirectives = true then
      { s_prep with allowDirectives := false, documentEverStarted := true }
    else s_prep).tokens = s_prep.tokens := by split <;> rfl
  have hsk_ad : (if s_prep.allowDirectives = true then
      { s_prep with allowDirectives := false, documentEverStarted := true }
    else s_prep).simpleKey = s_prep.simpleKey := by split <;> rfl
  generalize (if s_prep.allowDirectives = true then
      { s_prep with allowDirectives := false, documentEverStarted := true }
    else s_prep) = s_ad at h_dispatch hfl_ad htok_ad hsk_ad
  rw [← htok_ad] at hgo_prep
  rw [← htok_ad, ← hsk_ad] at h_slots
  have h_inflow : s_ad.inFlow = true := L4YAML.Proofs.StreamAccum.inFlow_of_flowLevel_eq (n := d) (by rw [hfl_ad]; omega)
  have fin : ∀ (t : ScannerState) (v : YamlToken), s'.tokens = (t.emit v).tokens →
      tokenEvent v = none → v ≠ .documentStart → (∀ h pfx, v ≠ .tagDirective h pfx) →
      v ≠ .placeholder → v.isNodeProperty = false →
      goOut t.tokens.toList [] = (ev_pre ++ (ev ++ ev_g), p) →
      FlowCoupled s' sp_flow' sp_scan' ev_pre (ev ++ ev_g) p := by
    intro t v hs' hv hds hdir hph hnp ht
    have hrun : trailingPropertyRun s'.tokens = [] := by
      rw [hs']
      exact trailingPropertyRun_push_real (p := FlowBridge.indicatorTok t v) hph hnp
    exact ⟨[], by rw [hs', TPendingNode.events_emit t v hv hds hdir _ ht]; simp,
      fun _ => rfl, fun h => absurd hrun h⟩
  rcases dispatchBlock_inFlow_cases h_inflow h_dispatch with ⟨_, hk⟩ | ⟨_, hv⟩
  · refine fin s_ad .key ?_ rfl (by simp) (by simp) (by simp) rfl hgo_prep
    rw [L4YAML.Proofs.DirectiveRuns.scanKey_tokens s_ad s' hk, h_inflow]; rfl
  · refine fin _ .value (TPendingNode.scanValue_tokens s_ad s' hv) rfl (by simp) (by simp) (by simp) rfl ?_
    rcases L4YAML.Proofs.ScannerCorrectness.scanValueClearKey_identity_or_clear s_ad with h | ⟨hp, ht⟩
    · rw [h]; exact TPendingNode.scanValuePrepare_events s_ad _ h_slots hgo_prep
    · exact TPendingNode.scanValuePrepare_events _ _ (fun h => by rw [hp] at h; cases h) (by rw [ht]; exact hgo_prep)


/-- The bare-document route at the first document's line start: a completed `TBlockNode` at the park is
the stream's `[210]` body (the twin of `nodocNodeRoute`). -/
lemma TLYamlStream.bareRoute {sp_start sp : SurfPos}
    (h_nodoc : SLDocumentPrefix sp_start sp) :
    ∀ sp_m ev_n, TBlockNode 0 .blockIn sp sp_m ev_n → SForbiddenFree sp sp_m → TLYamlStream sp_start sp_m ev_n :=
  fun sp_m ev_n h_bn hff => by
    simpa using TLYamlStream.single sp_start sp sp_m sp_m ev_n [] h_nodoc
      (TOpt.some _ _ _ (TLAnyDocument.bare _ _ _ (TLBareDocument.mk _ _ _ h_bn hff))) (TStar.nil _)

open L4YAML.Proofs.IndentStackCover (FrameLevel)

/-- At its mapping's column a block explicit value has both the separation
    lookahead and the direct-tab restriction. -/
lemma blockExplicitValueAt_of_dispatch {s s' : ScannerState} {sp sp' : SurfPos}
    (h_nf : s.inFlow = false) (h_lvl : (s.col : Int) ≤ s.currentIndent)
    (h_dispatch : scanNextToken_dispatchBlockIndicators s ':' = .ok (some s'))
    (hcorr : ScannerSurfCorr s sp) (h_lit : GLit ':' sp sp')
    (hcorr' : ScannerSurfCorr s' sp') : BlockExplicitValueAt sp' := by
  have hv := L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h_dispatch
  have hcand : isValueCandidate s = true := by
    unfold scanNextToken_dispatchBlockIndicators at h_dispatch
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
      show ((':' : Char) == '-') = false from by decide, Bool.false_and,
      show ((':' : Char) == '?') = false from by decide,
      show ((':' : Char) == ':') = true from by decide, Bool.true_and,
      Bool.false_eq_true, ite_false] at h_dispatch
    split at h_dispatch
    · assumption
    · cases h_dispatch
  cases h_lit with
  | mk rest col =>
    cases rest with
    | nil => exact ⟨by simp [NoTabAt], rfl⟩
    | cons c tail =>
      have hp : s.peekAt? 1 = some c := by
        unfold ScannerState.peekAt?
        have hlt : s.offset < s.inputEnd := by
          rw [hcorr.end_eq]
          exact match hcorr.chars_from with | .cons _ h _ _ _ _ => h
        rw [peekAtLoop_step hlt]
        have ht := chars_from_cons_tail hcorr.chars_from
        have hlt' : (String.Pos.Raw.next s.input ⟨s.offset⟩).byteIdx < s.inputEnd := by
          rw [hcorr.end_eq]
          exact match ht with | .cons _ h _ _ _ _ => h
        exact peekAtLoop_cons hlt' ht
      refine ⟨?_, ?_⟩
      · intro h
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact L4YAML.Proofs.PreprocessIndentStable.scanValue_peek_ne_tab h_nf h_lvl hv
          (L4YAML.Proofs.ScalarProduction.corr_peek_head hcorr')
      · simpa [isValueCandidate, hp, h_nf, Option.all] using hcand

/-- An entry and the level's compact tail are `[183]`'s entries (`single` at the empty tail). -/
lemma seqEntries_of_tail {n : Nat} : ∀ {s s₁ s₂ a b : SurfPos} {ev1 ev_t : List Event},
    SIndent n s s₁ → GLit '-' s₁ s₂ → GNot SNsChar s₂ → TBlockIndented n .blockIn s₂ a ev1 →
    TCompactSeqTail n a b ev_t → TBlockSeqEntries n s b (ev1 ++ ev_t)
  | s, s₁, s₂, a, _, ev1, _, hi, hl, hn, he, .nil _ _ => by
    simpa using TBlockSeqEntries.single n s s₁ s₂ a a ev1 hi hl hn he
  | s, s₁, s₂, a, b, ev1, _, hi, hl, hn, he, .cons _ _ _ _ _ _ e1 e2 hi' hl' hn' he' ht =>
    .cons n s s₁ s₂ a b ev1 (e1 ++ e2) hi hl hn he (seqEntries_of_tail hi' hl' hn' he' ht)

/-- `s-indent(n)` ends at one position. -/
lemma SIndent_unique {n : Nat} : ∀ {s a b : SurfPos}, SIndent n s a → SIndent n s b → a = b := by
  induction n with
  | zero => intro s a b ha hb; cases ha; cases hb; rfl
  | succ n ih => intro s a b ha hb; cases ha; cases hb; exact ih ‹_› ‹_›

/-- A cursor in front of a character other than `:` is not at a `:⇥`. -/
lemma LaterColonOk.of_peek {sc : ScannerState} {sp : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr sc sp) (h_pk : sc.peek? = some c) (hc : c ≠ ':') : LaterColonOk sp := by
  have := L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcorr
  rw [h_pk] at this
  unfold LaterColonOk
  intro h
  rcases sp with ⟨_ | ⟨a, r⟩, _⟩
  · simp at h
  · simp at this
    subst this
    cases r <;> simp at h <;> exact hc h.1

/-- The premise of a later entry on an empty key: at the open mapping's level the scanner's value
    step does not end in front of a tab. -/
lemma laterColonOk_of_scanValue {s s' : ScannerState} {sp : SurfPos} (h_nf : s.inFlow = false)
    (h_lvl : (s.col : Int) ≤ s.currentIndent) (hcorr : ScannerSurfCorr s sp) (hpeek : s.peek? = some ':')
    (h_dispatch : scanNextToken_dispatchBlockIndicators s ':' = .ok (some s')) : LaterColonOk sp := by
  obtain ⟨sp', h_lit, hcorr'⟩ :=
    L4YAML.Proofs.StreamAccum.dispatchBlockValue_full_prod _ sp hcorr hpeek h_dispatch
  have hv := L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h_dispatch
  cases h_lit with
  | mk rest col =>
    unfold LaterColonOk
    intro h
    cases rest with
    | nil => simp at h
    | cons a r =>
      simp at h
      subst h
      exact L4YAML.Proofs.PreprocessIndentStable.scanValue_peek_ne_tab h_nf h_lvl hv
        (L4YAML.Proofs.ScalarProduction.corr_peek_head hcorr')

/-- An entry and the level's compact tail are `[187]`'s entries. -/
lemma mapEntries_of_tail {n : Nat} : ∀ {s s₁ a b : SurfPos} {ev1 ev_t : List Event},
    SIndent n s s₁ → TBlockMapEntry n s₁ a ev1 →
    TCompactMapTail n a b ev_t → TBlockMapEntries n s b (ev1 ++ ev_t)
  | s, s₁, a, _, ev1, _, hi, he, .nil _ _ => by
    simpa using TBlockMapEntries.single n s s₁ a ev1 hi he
  | s, s₁, a, b, ev1, _, hi, he, .cons _ _ _ _ _ e1 e2 hi' hl he' ht =>
    .cons n s s₁ a b ev1 (e1 ++ e2) hi he (fun _ h => SIndent_unique hi' h ▸ hl)
      (mapEntries_of_tail hi' he' ht)

/-- The value of an explicit entry whose `?` key has closed (`[190]`): the `:` at the level's column
and its block-indented node. -/
@[expose] def ExplicitValue (w : Nat) (a b : SurfPos) (ev : List Event) : Prop :=
  ∃ a₁ a₂, SIndent w a a₁ ∧ GLit ':' a₁ a₂ ∧ BlockExplicitValueAt a₂ ∧ TBlockIndented w .blockOut a₂ b ev

/-- A mapping level whose `?` awaits its `:` (the scanner's `pendingKeys` slot is up). -/
abbrev FrameLevel.pending (k : Nat) : FrameLevel := { width := k, isSeq := false, pend := true }

/-- A level's remaining entries, with their events, by its kind (the twin of `FrameLevel.tail`). -/
@[expose] def frameTail (e : FrameLevel) (sp sp_end : SurfPos) (ev : List Event) : Prop :=
  if e.isSeq then TCompactSeqTail e.width sp sp_end ev
  else if e.pend then TCompactMapTail e.width sp sp_end ev ∨
    ∃ mid ev1 ev2, ExplicitValue e.width sp mid ev1 ∧ TCompactMapTail e.width mid sp_end ev2 ∧ ev = ev1 ++ ev2
  else TCompactMapTail e.width sp sp_end ev

/-- The open block collections at a park, innermost first (the twin of `ResumeFrames`): each level may
go on with its remaining entries, whose events append to the open trace `ev`; the bottom is what the
outermost level owes.  The levels are `FrameLevel`s, as on the S side: projections of `indents`. -/
inductive TResumeFrames (P : SurfPos → List Event → Prop) :
    List FrameLevel → SurfPos → List Event → Prop where
  | bottom (sp : SurfPos) (ev : List Event) (h_bot : P sp ev) : TResumeFrames P [] sp ev
  | level (e : FrameLevel) (ks : List FrameLevel) (sp : SurfPos) (ev : List Event)
      (h_cont : ∀ sp_end ev_t, frameTail e sp sp_end ev_t → TResumeFrames P ks sp_end (ev ++ ev_t)) :
      TResumeFrames P (e :: ks) sp ev

/-- `ks'` is `ks` with the pending `?` of some levels dropped. -/
inductive Unpend : List FrameLevel → List FrameLevel → Prop where
  | nil : Unpend [] []
  | cons {a b : FrameLevel} {ks ks' : List FrameLevel} (h : b = a ∨ b = { a with pend := false })
      (hr : Unpend ks ks') : Unpend (a :: ks) (b :: ks')

lemma Unpend.refl : ∀ ks : List FrameLevel, Unpend ks ks
  | [] => .nil
  | _ :: ks => .cons (.inl rfl) (Unpend.refl ks)

namespace TResumeFrames

variable {P : SurfPos → List Event → Prop}

/-- Close the innermost levels `ks₁` with their empty tails (the `blockEnd`s of a dedent landing). -/
lemma pop : ∀ (ks₁ : List FrameLevel) {ks : List FrameLevel} {sp : SurfPos} {ev : List Event},
    TResumeFrames P (ks₁ ++ ks) sp ev → TResumeFrames P ks sp ev
  | [], _, _, _, h => h
  | e :: ks₁, _, sp, ev, h => by
    cases h with
    | level _ _ _ _ h_cont =>
      have h_nil : frameTail e sp sp [] := by
        unfold frameTail; split
        · exact .nil _ _
        · split
          · exact .inl (.nil _ _)
          · exact .nil _ _
      simpa using pop ks₁ (h_cont sp [] h_nil)

/-- Close every level: what the bottom owes, at the park (the twin of `ResumeFrames.close`). -/
lemma close {ks : List FrameLevel} {sp : SurfPos} {ev : List Event}
    (h : TResumeFrames P ks sp ev) : P sp ev := by
  have h' : TResumeFrames P [] sp ev := pop ks (by simpa using h)
  cases h' with | bottom _ _ h_bot => exact h_bot

/-- The frames are monotone in their bottom. -/
lemma imp {Q : SurfPos → List Event → Prop} (h : ∀ sp ev, P sp ev → Q sp ev) :
    ∀ {ks : List FrameLevel} {sp : SurfPos} {ev : List Event},
      TResumeFrames P ks sp ev → TResumeFrames Q ks sp ev
  | _, _, _, .bottom _ _ hb => .bottom _ _ (h _ _ hb)
  | _, _, _, .level e ks sp ev hc => .level e ks sp ev fun sp_end ev_t ht => imp h (hc sp_end ev_t ht)

/-- A level's tail with its pending `?` dropped is one of its tails. -/
lemma frameTail_unpend {e : FrameLevel} {sp sp_end : SurfPos} {ev : List Event}
    (h : frameTail { e with pend := false } sp sp_end ev) : frameTail e sp sp_end ev := by
  unfold frameTail at h ⊢
  by_cases hs : e.isSeq = true
  · simpa [hs] using h
  · by_cases hp : e.pend = true
    · simp only [hs, hp] at h ⊢; exact .inl (by simpa using h)
    · simpa [hs, hp] using h

/-- **A level's pending `?` closes for free** (the scanner's stale close): the frames stand with the
bit dropped at any levels. -/
lemma unpend {ks ks' : List FrameLevel} (hu : Unpend ks ks') :
    ∀ {sp : SurfPos} {ev : List Event}, TResumeFrames P ks sp ev → TResumeFrames P ks' sp ev := by
  induction hu with
  | nil => exact fun h => h
  | cons hab _ ih =>
    intro sp ev h
    cases h with
    | level _ _ _ _ hc =>
      exact .level _ _ sp ev fun sp_end ev_t ht => ih (hc sp_end ev_t (by
        rcases hab with rfl | rfl
        · exact ht
        · exact frameTail_unpend ht))

/-- **The `?` of an entry raises the level's pending bit**: behind the key's node the frame stands for
the entry's `:` value, or for none, then the level's remaining entries. -/
lemma mapPend {n : Nat} {ks : List FrameLevel} {s s₁ s₂ s₃ : SurfPos} {ev₀ ev1 : List Event}
    (h : TResumeFrames P (FrameLevel.map n :: ks) s ev₀)
    (h_ind : SIndent n s s₁) (h_later : LaterColonOk s₁) (h_lit : GLit '?' s₁ s₂)
    (h_q : BlockQuestionAt s₂) (h_key : TBlockIndented n .blockOut s₂ s₃ ev1) :
    TResumeFrames P (FrameLevel.pending n :: ks) s₃ (ev₀ ++ ev1) := by
  cases h with
  | level _ _ _ _ h_cont =>
    refine .level _ _ _ _ fun sp_end ev_t ht => ?_
    have ht' : TCompactMapTail n s₃ sp_end ev_t ∨ ∃ mid e1 e2, ExplicitValue n s₃ mid e1 ∧
        TCompactMapTail n mid sp_end e2 ∧ ev_t = e1 ++ e2 := by simpa [frameTail] using ht
    rcases ht' with ht' | ⟨mid, e1, e2, ⟨a₁, a₂, hi, hl, hb, hv⟩, ht', rfl⟩
    · have h1 := TCompactMapTail.cons n s s₁ s₃ sp_end ev1 ev_t h_ind h_later
        (.explicitEmpty n s₁ s₂ s₃ ev1 h_lit h_q h_key) ht'
      simpa [List.append_assoc] using h_cont sp_end (ev1 ++ ev_t) (by simpa [frameTail] using h1)
    · have h1 := TCompactMapTail.cons n s s₁ mid sp_end (ev1 ++ e1) e2 h_ind h_later
        (.explicit n s₁ s₂ s₃ a₁ a₂ mid ev1 e1 h_lit h_q h_key hi hl hb hv) ht'
      simpa [List.append_assoc] using h_cont sp_end (ev1 ++ e1 ++ e2) (by simpa [frameTail] using h1)

/-- **The `:` of a pending `?`**: behind the explicit value's node the level stands with the bit down. -/
lemma explicitValueNext {n : Nat} {ks : List FrameLevel} {s s₁ s₂ s₃ : SurfPos} {ev₀ ev1 : List Event}
    (h : TResumeFrames P (FrameLevel.pending n :: ks) s ev₀)
    (h_ind : SIndent n s s₁) (h_lit : GLit ':' s₁ s₂) (h_b : BlockExplicitValueAt s₂)
    (h_val : TBlockIndented n .blockOut s₂ s₃ ev1) :
    TResumeFrames P (FrameLevel.map n :: ks) s₃ (ev₀ ++ ev1) := by
  cases h with
  | level _ _ _ _ h_cont =>
    refine .level _ _ _ _ fun sp_end ev_t ht => ?_
    have ht' : TCompactMapTail n s₃ sp_end ev_t := by simpa [frameTail] using ht
    simpa [List.append_assoc] using h_cont sp_end (ev1 ++ ev_t)
      (by simpa [frameTail] using
        (Or.inr ⟨s₃, ev1, ev_t, ⟨s₁, s₂, h_ind, h_lit, h_b, h_val⟩, ht', rfl⟩ :
          TCompactMapTail n s sp_end (ev1 ++ ev_t) ∨ ∃ mid e1 e2, ExplicitValue n s mid e1 ∧
            TCompactMapTail n mid sp_end e2 ∧ ev1 ++ ev_t = e1 ++ e2))

/-- A sequence level stands behind its entry: the entry's route, over all of `[183]`'s entries, is the
level's frame once the first entry has closed. -/
lemma seqOpen {n : Nat} {ks : List FrameLevel} {s s₁ s₂ s₃ : SurfPos} {ev₀ ev1 : List Event}
    (h_route : ∀ sp_end ev, TBlockSeqEntries n s sp_end ev → TResumeFrames P ks sp_end (ev₀ ++ ev))
    (h_ind : SIndent n s s₁) (h_lit : GLit '-' s₁ s₂) (h_not : GNot SNsChar s₂)
    (h_entry : TBlockIndented n .blockIn s₂ s₃ ev1) :
    TResumeFrames P (FrameLevel.seq n :: ks) s₃ (ev₀ ++ ev1) := by
  refine .level _ _ _ _ fun sp_end ev_t ht => ?_
  have ht' : TCompactSeqTail n s₃ sp_end ev_t := by simpa [frameTail] using ht
  simpa [List.append_assoc] using h_route sp_end _ (seqEntries_of_tail h_ind h_lit h_not h_entry ht')

/-- A mapping level stands behind its entry (the twin of `seqOpen` for `[187]`). -/
lemma mapOpen {n : Nat} {ks : List FrameLevel} {s s₁ s₂ : SurfPos} {ev₀ ev1 : List Event}
    (h_route : ∀ sp_end ev, TBlockMapEntries n s sp_end ev → TResumeFrames P ks sp_end (ev₀ ++ ev))
    (h_ind : SIndent n s s₁) (h_entry : TBlockMapEntry n s₁ s₂ ev1) :
    TResumeFrames P (FrameLevel.map n :: ks) s₂ (ev₀ ++ ev1) := by
  refine .level _ _ _ _ fun sp_end ev_t ht => ?_
  have ht' : TCompactMapTail n s₂ sp_end ev_t := by simpa [frameTail] using ht
  simpa [List.append_assoc] using h_route sp_end _ (mapEntries_of_tail h_ind h_entry ht')

/-- A mapping level opened by a `?` stands behind the key with its bit up: `[190]`'s value or none. -/
lemma mapOpenPend {n : Nat} {ks : List FrameLevel} {s s₁ s₂ s₃ : SurfPos} {ev₀ ev1 : List Event}
    (h_route : ∀ sp_end ev, TBlockMapEntries n s sp_end ev → TResumeFrames P ks sp_end (ev₀ ++ ev))
    (h_ind : SIndent n s s₁) (h_lit : GLit '?' s₁ s₂) (h_q : BlockQuestionAt s₂)
    (h_key : TBlockIndented n .blockOut s₂ s₃ ev1) :
    TResumeFrames P (FrameLevel.pending n :: ks) s₃ (ev₀ ++ ev1) := by
  refine .level _ _ _ _ fun sp_end ev_t ht => ?_
  have ht' : TCompactMapTail n s₃ sp_end ev_t ∨ ∃ mid e1 e2, ExplicitValue n s₃ mid e1 ∧
      TCompactMapTail n mid sp_end e2 ∧ ev_t = e1 ++ e2 := by simpa [frameTail] using ht
  rcases ht' with ht' | ⟨mid, e1, e2, ⟨a₁, a₂, hi, hl, hb, hv⟩, ht', rfl⟩
  · simpa [List.append_assoc] using h_route sp_end _
      (mapEntries_of_tail h_ind (.explicitEmpty n s₁ s₂ s₃ ev1 h_lit h_q h_key) ht')
  · simpa [List.append_assoc] using h_route sp_end _
      (mapEntries_of_tail h_ind (.explicit n s₁ s₂ s₃ a₁ a₂ mid ev1 e1 h_lit h_q h_key hi hl hb hv) ht')

/-- The sequence's NEXT entry (`TBlockSeqEntries.cons`): the frame stands again behind it. -/
lemma seqNext {n : Nat} {ks : List FrameLevel} {s s₁ s₂ s₃ : SurfPos} {ev₀ ev1 : List Event}
    (h : TResumeFrames P (FrameLevel.seq n :: ks) s ev₀)
    (h_ind : SIndent n s s₁) (h_lit : GLit '-' s₁ s₂) (h_not : GNot SNsChar s₂)
    (h_entry : TBlockIndented n .blockIn s₂ s₃ ev1) :
    TResumeFrames P (FrameLevel.seq n :: ks) s₃ (ev₀ ++ ev1) := by
  cases h with
  | level _ _ _ _ h_cont =>
    refine .level _ _ _ _ fun sp_end ev_t ht => ?_
    have ht' : TCompactSeqTail n s₃ sp_end ev_t := by simpa [frameTail] using ht
    simpa [List.append_assoc] using h_cont sp_end (ev1 ++ ev_t)
      (by simpa [frameTail] using TCompactSeqTail.cons n s s₁ s₂ s₃ sp_end ev1 ev_t h_ind h_lit h_not h_entry ht')

/-- The mapping's NEXT entry: the frame stands again behind it. -/
lemma mapNext {n : Nat} {ks : List FrameLevel} {s s₁ s₂ : SurfPos} {ev₀ ev1 : List Event}
    (h : TResumeFrames P (FrameLevel.map n :: ks) s ev₀)
    (h_ind : SIndent n s s₁) (h_later : LaterColonOk s₁) (h_entry : TBlockMapEntry n s₁ s₂ ev1) :
    TResumeFrames P (FrameLevel.map n :: ks) s₂ (ev₀ ++ ev1) := by
  cases h with
  | level _ _ _ _ h_cont =>
    refine .level _ _ _ _ fun sp_end ev_t ht => ?_
    have ht' : TCompactMapTail n s₂ sp_end ev_t := by simpa [frameTail] using ht
    simpa [List.append_assoc] using h_cont sp_end (ev1 ++ ev_t)
      (by simpa [frameTail] using TCompactMapTail.cons n s s₁ s₂ sp_end ev1 ev_t h_ind h_later h_entry ht')

variable {sp_start : SurfPos}

/-- **The `-` of a next entry, its route DERIVED**: the levels `ks₁` above the sequence close (their
`blockEnd`s), and the entry behind the `-` closes the stream through the sequence's frame. -/
lemma dashRoute (ks₁ : List FrameLevel) {n : Nat} {ks : List FrameLevel} {sp sp_ind : SurfPos}
    {ev₀ : List Event}
    (h : TResumeFrames P (ks₁ ++ FrameLevel.seq n :: ks) sp ev₀)
    (h_ind : SIndent n sp sp_ind) {s' : ScannerState} (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentAt s' (n + 1))
    (h_col : sp_ind.col = n) :
    TPendingNode.IndicatorRoute P s' sp_ind ev₀ '-' :=
  .dash n h_floor (fun _ _ _ h_lit h_not h_entry => (seqNext (pop ks₁ h) h_ind h_lit h_not h_entry).close) h_col

/-- **The `?` of a next entry, its route derived** from the mapping's frame. -/
lemma questionRoute (ks₁ : List FrameLevel) {n : Nat} {ks : List FrameLevel} {sp sp_ind : SurfPos}
    {ev₀ : List Event}
    (h : TResumeFrames P (ks₁ ++ FrameLevel.map n :: ks) sp ev₀)
    (h_ind : SIndent n sp sp_ind) (h_later : LaterColonOk sp_ind) {s' : ScannerState}
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentAt s' (n + 1))
    (h_col : sp_ind.col = n) :
    TPendingNode.IndicatorRoute P s' sp_ind ev₀ '?' :=
  .question n h_floor (fun _ _ h_entry => (mapNext (pop ks₁ h) h_ind h_later h_entry).close) h_col

/-- **The `:` of a next entry behind its implicit key, its route derived**: the key's events `ev_k` are
already in the open trace; the frame is the one that stood before the key. -/
lemma colonRoute (ks₁ : List FrameLevel) {n : Nat} {ks : List FrameLevel} {sp sp_key sp_ind : SurfPos}
    {ev₀ ev_k : List Event}
    (h : TResumeFrames P (ks₁ ++ FrameLevel.map n :: ks) sp ev₀)
    (h_ind : SIndent n sp sp_key) (h_later : LaterColonOk sp_key) (h_key : TImplicitKey sp_key sp_ind ev_k)
    {s' : ScannerState}
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentAt s' (n + 1))
    (h_ivl : s'.implicitValueLine = some s'.line) :
    TPendingNode.IndicatorRoute P s' sp_ind (ev₀ ++ ev_k) ':' :=
  .colon n h_floor h_ivl fun sp' sp_k ev h_lit h_val => by
    simpa [List.append_assoc] using
      (mapNext (pop ks₁ h) h_ind h_later (.implicitKeyNode n _ _ _ _ ev_k ev h_key h_lit h_val)).close

/-- The `:` of a next entry with an empty key (`[195]`'s `e-node`): no key event. -/
lemma colonEmptyRoute (ks₁ : List FrameLevel) {n : Nat} {ks : List FrameLevel} {sp sp_ind : SurfPos}
    {ev₀ : List Event}
    (h : TResumeFrames P (ks₁ ++ FrameLevel.map n :: ks) sp ev₀)
    (h_ind : SIndent n sp sp_ind) (h_later : LaterColonOk sp_ind) {s' : ScannerState}
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentAt s' (n + 1))
    (h_ivl : s'.implicitValueLine = some s'.line) :
    TPendingNode.IndicatorRoute P s' sp_ind ev₀ ':' :=
  .colon n h_floor h_ivl fun _ _ ev h_lit h_val =>
    (mapNext (pop ks₁ h) h_ind h_later (.emptyKeyNode n _ _ _ ev h_lit h_val)).close

/-- A compact sequence's level stands behind its first entry (`[185]`): the route of the block-indented
node that holds it, across the `m` spaces before its `-`, is the level's frame once that entry closed. -/
lemma compactSeqOpen {n m : Nat} {c : YamlContext} {ks : List FrameLevel} {s s₁ s₂ s₃ : SurfPos}
    {ev₀ ev1 : List Event}
    (h_route : ∀ sp_end ev, TBlockIndented n c s sp_end ev → TResumeFrames P ks sp_end (ev₀ ++ ev))
    (h_ind : SIndent m s s₁) (h_lit : GLit '-' s₁ s₂) (h_not : GNot SNsChar s₂)
    (h_entry : TBlockIndented (n + 1 + m) .blockIn s₂ s₃ ev1) :
    TResumeFrames P (FrameLevel.seq (n + 1 + m) :: ks) s₃ (ev₀ ++ ev1) := by
  refine .level _ _ _ _ fun sp_end ev_t ht => ?_
  have ht' : TCompactSeqTail (n + 1 + m) s₃ sp_end ev_t := by simpa [frameTail] using ht
  simpa [List.append_assoc] using h_route sp_end _
    (.compactSeq n c m s s₁ sp_end _ h_ind (.mk _ s₁ s₂ s₃ sp_end ev1 ev_t h_lit h_not h_entry ht'))

/-- A compact mapping's level stands behind its first entry (`[195]`; the twin of `compactSeqOpen`). -/
lemma compactMapOpen {n m : Nat} {c : YamlContext} {ks : List FrameLevel} {s s₁ s₂ : SurfPos}
    {ev₀ ev1 : List Event}
    (h_route : ∀ sp_end ev, TBlockIndented n c s sp_end ev → TResumeFrames P ks sp_end (ev₀ ++ ev))
    (h_ind : SIndent m s s₁) (h_entry : TBlockMapEntry (n + 1 + m) s₁ s₂ ev1) :
    TResumeFrames P (FrameLevel.map (n + 1 + m) :: ks) s₂ (ev₀ ++ ev1) := by
  refine .level _ _ _ _ fun sp_end ev_t ht => ?_
  have ht' : TCompactMapTail (n + 1 + m) s₂ sp_end ev_t := by simpa [frameTail] using ht
  simpa [List.append_assoc] using h_route sp_end _
    (.compactMap n c m s s₁ sp_end _ h_ind (.mk _ s₁ s₂ sp_end ev1 ev_t h_entry ht'))

/-- A compact mapping opened by a `?` stands behind the key with its bit up (`- ? a`). -/
lemma compactMapOpenPend {n m : Nat} {c : YamlContext} {ks : List FrameLevel} {s s₁ s₂ s₃ : SurfPos}
    {ev₀ ev1 : List Event}
    (h_route : ∀ sp_end ev, TBlockIndented n c s sp_end ev → TResumeFrames P ks sp_end (ev₀ ++ ev))
    (h_ind : SIndent m s s₁) (h_lit : GLit '?' s₁ s₂) (h_q : BlockQuestionAt s₂)
    (h_key : TBlockIndented (n + 1 + m) .blockOut s₂ s₃ ev1) :
    TResumeFrames P (FrameLevel.pending (n + 1 + m) :: ks) s₃ (ev₀ ++ ev1) := by
  refine .level _ _ _ _ fun sp_end ev_t ht => ?_
  have ht' : TCompactMapTail (n + 1 + m) s₃ sp_end ev_t ∨ ∃ mid e1 e2,
      ExplicitValue (n + 1 + m) s₃ mid e1 ∧ TCompactMapTail (n + 1 + m) mid sp_end e2 ∧ ev_t = e1 ++ e2 := by
    simpa [frameTail] using ht
  rcases ht' with ht' | ⟨mid, e1, e2, ⟨a₁, a₂, hi, hl, hb, hv⟩, ht', rfl⟩
  · simpa [List.append_assoc] using h_route sp_end _
      (.compactMap n c m s s₁ sp_end _ h_ind (.mk _ s₁ s₃ sp_end ev1 ev_t
        (.explicitEmpty _ s₁ s₂ s₃ ev1 h_lit h_q h_key) ht'))
  · simpa [List.append_assoc] using h_route sp_end _
      (.compactMap n c m s s₁ sp_end _ h_ind (.mk _ s₁ mid sp_end (ev1 ++ e1) e2
        (.explicit _ s₁ s₂ s₃ a₁ a₂ mid ev1 e1 h_lit h_q h_key hi hl hb hv) ht'))

/-- **The `-` that opens a compact sequence, its route derived** from the park behind the enclosing
`-` (`- - a`): the new level is consed on the frames the park closes into. -/
lemma compactDashRoute {n m : Nat} {c : YamlContext} {ks : List FrameLevel} {sp sp_ind : SurfPos} {ev₀ : List Event}
    (h_route : ∀ sp_end ev, TBlockIndented n c sp sp_end ev → TResumeFrames P ks sp_end (ev₀ ++ ev))
    (h_ind : SIndent m sp sp_ind) {s' : ScannerState}
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentAt s' (n + 1 + m + 1))
    (h_col : sp_ind.col = n + 1 + m) :
    TPendingNode.IndicatorRoute (TResumeFrames P (FrameLevel.seq (n + 1 + m) :: ks)) s' sp_ind ev₀ '-' :=
  .dash _ h_floor (fun _ _ _ h_lit h_not h_entry => compactSeqOpen h_route h_ind h_lit h_not h_entry) h_col

/-- **The `?` that opens a compact mapping, its route derived** (`- ? a`). -/
lemma compactQuestionRoute {n m : Nat} {c : YamlContext} {ks : List FrameLevel} {sp sp_ind : SurfPos} {ev₀ : List Event}
    (h_route : ∀ sp_end ev, TBlockIndented n c sp sp_end ev → TResumeFrames P ks sp_end (ev₀ ++ ev))
    (h_ind : SIndent m sp sp_ind) {s' : ScannerState}
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentAt s' (n + 1 + m + 1))
    (h_col : sp_ind.col = n + 1 + m) :
    TPendingNode.IndicatorRoute (TResumeFrames P (FrameLevel.map (n + 1 + m) :: ks)) s' sp_ind ev₀ '?' :=
  .question _ h_floor (fun _ _ h_entry => compactMapOpen h_route h_ind h_entry) h_col

/-- **The `:` that opens a compact mapping on an empty key, its route derived** (`- : a`). -/
lemma compactColonEmptyRoute {n m : Nat} {c : YamlContext} {ks : List FrameLevel} {sp sp_ind : SurfPos} {ev₀ : List Event}
    (h_route : ∀ sp_end ev, TBlockIndented n c sp sp_end ev → TResumeFrames P ks sp_end (ev₀ ++ ev))
    (h_ind : SIndent m sp sp_ind) {s' : ScannerState}
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentAt s' (n + 1 + m + 1))
    (h_ivl : s'.implicitValueLine = some s'.line) :
    TPendingNode.IndicatorRoute (TResumeFrames P (FrameLevel.map (n + 1 + m) :: ks)) s' sp_ind ev₀ ':' :=
  .colon _ h_floor h_ivl fun _ _ ev h_lit h_val =>
    compactMapOpen h_route h_ind (.emptyKeyNode _ _ _ _ ev h_lit h_val)

end TResumeFrames

/-! ## The fold's skeleton: `scan_trace` from its gap

`scan_trace` (S3) as one fold over `scanLoop`, with what is not yet proved as the fields of ONE
premise, `ScanTraceGap`.  The seed and the loop are proved here; each field is a piece of work. -/

/-- The fold's state at flow depth 0: the stream so far, its park, the cursor, the directive flag. -/
@[expose] def TDepth0 (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ b sp_block sp_scan ev_c ev_o p, TSLYamlStream sp_start sc sp_block ev_c ev_o p ∧
    TPendingNode sp_start sc b sp_block sp_scan ev_c ev_o p ∧ ScannerSurfCorr sc sp_scan ∧
    (b = true → sc.directivesPresent = true)

/-- `TDepth0` behind a step from `s₀`, its `[206]` premise still read at `s₀` (see `TFrames0At`). -/
@[expose] def TDepth0At (sp_start : SurfPos) (s₀ sc : ScannerState) : Prop :=
  ∃ b sp_block sp_scan ev_c ev_o p, TSLYamlStream sp_start sc sp_block ev_c ev_o p ∧
    TPendingNodeF (TDocStream sp_start s₀) sp_start sc b sp_block sp_scan ev_c ev_o p ∧
    ScannerSurfCorr sc sp_scan ∧ (b = true → sc.directivesPresent = true)

lemma TDepth0At.back {sp_start : SurfPos} {s₀ sc : ScannerState}
    (h_back : ∀ e, ForbiddenFree.DocFree sc e → ForbiddenFree.DocFree s₀ e)
    (h : TDepth0At sp_start s₀ sc) : TDepth0 sp_start sc := by
  obtain ⟨b, sp_block, sp_scan, ev_c, ev_o, p, hS, hP, h⟩ := h
  exact ⟨b, sp_block, sp_scan, ev_c, ev_o, p, hS, hP.imp (fun _ _ y hd => y (h_back _ hd)), h⟩

/-- The `[206]` premise read back across a step that is no document marker's. -/
lemma docFree_back {sc s_prep s' : ScannerState} {c : Char} {sp : SurfPos}
    (h_corr : ScannerSurfCorr sc sp) (h_ok : scanNextToken sc = .ok (some s'))
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hnb : s_prep.col = 0 → atDocumentBoundary s_prep = false) :
    ∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e := fun _ h =>
  ForbiddenFree.DocFree.back_step h_corr h_ok h_pre (fun ⟨a, b⟩ => by simp [hnb a] at b) h

/-- The state `scan` hands its loop: `streamStart` emitted, a leading BOM consumed. -/
@[expose] def scanSeed (input : String) : ScannerState :=
  match ((ScannerState.mk' input).emit .streamStart).peek? with
  | some '\uFEFF' => ((ScannerState.mk' input).emit .streamStart).consumeBOM
  | _ => (ScannerState.mk' input).emit .streamStart

section FlowFold

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.ContentBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.ScalarProduction L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.Serialization.TraceOf.FlowWalk
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.FlowIndexLift TPendingNode

/-- The scanner-side invariants the fold reads, as one bundle: each is preserved by
`scanNextToken` given the others. -/
structure ScanBundle (s : ScannerState) : Prop where
  kbc : ScannerCorrectness.KeysBehindCursor s
  scf : StaleCursorFloor.StaleKeyCursorFloor s
  base : IndentStackBase.SentinelBase s
  mono : IndentStackMono.Mono s
  sound : PendingKeySound.Sound s
  cf : ColFloor.ColFloor s
  lkt : ScalarWalkColFloor.LiveKeyTop s
  akpi : AllKeysPlaceholderInv s
  fpsv : FlowContextPSV s.tokens
  fni : FlowNestingInv s
  saved : StreamAccum.SavedKey.Inv s ∧ FlowSync.FlowSync s
  fkr : FlowKeyRight.FlowKeyRight s

/-- The bundle rides every scanner step. -/
lemma ScanBundle.step {s s' : ScannerState} (hok : scanNextToken s = .ok (some s')) (b : ScanBundle s) :
    ScanBundle s' := by
  obtain ⟨h1, h2, h3⟩ := scanNextToken_preserves_FlowInv s s' b.fpsv b.fni b.akpi hok
  obtain ⟨hs, hc⟩ := ColFloor.scanNextToken_sound_colfloor hok b.sound b.mono b.base b.cf
  exact ⟨ScannerCorrectness.scanNextToken_preserves_KeysBehindCursor s s' hok b.kbc,
    StaleCursorFloor.scanNextToken_preserves_StaleKeyCursorFloor s s' hok b.scf,
    IndentStackBase.scanNextToken_base hok b.base,
    IndentStackMono.scanNextToken_mono hok b.mono b.base, hs, hc,
    ColFloor.scanNextToken_preserves_LiveKeyTop s s' hok b.lkt b.cf b.base, h3, h1, h2,
    ⟨b.saved.1.step b.saved.2 hok, FlowSync.FlowSync_scanNextToken _ _ b.saved.2 hok⟩,
    b.fkr.step hok b.lkt.2.2⟩

/-- The S side of the fold's state at depth 0: the tuple `scanNextToken_accum_step` rides, with its
directive flag. -/
@[expose] def SDepth0 (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ b sp_gram sp_block sp_flow sp_scan, SLYamlStream sp_start sp_gram ∧
    FlowStackK sp_start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) sp_block sp_flow ∧
    PendingNode sc b sp_start sp_flow sp_scan ∧ (b = true → sc.directivesPresent = true) ∧
    ScannerSurfCorr sc sp_scan ∧ BlockStack sp_gram sp_block

/-- The fold's state at depth 0: the trace side, the S side, the scanner bundle. -/
@[expose] def Depth0 (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  TDepth0 sp_start sc ∧ SDepth0 sp_start sc ∧ ScanBundle sc

/-- The S side rides a step that starts and ends at depth 0. -/
lemma SDepth0.step {sp_start : SurfPos} {sc s' : ScannerState} (hok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h0' : s'.flowLevel = 0) (b : ScanBundle sc) (h : SDepth0 sp_start sc) :
    SDepth0 sp_start s' := by
  obtain ⟨bb, g, bl, fl, sn, h1, h3, h4, h5, h6, h2⟩ := h
  obtain ⟨g', bl', fl', sn', b', q1, q2, q3, q4, q5, q6, _⟩ :=
    scanNextToken_accum_step sc sp_start g bl fl sn s' h1 b.kbc b.scf h2 h3 (fun _ => h4) h5 h6
      (fun h => by omega) b.base b.mono b.sound b.cf b.lkt b.saved.1 hok
  exact ⟨b', g', bl', fl', sn', q1, q3, q4 h0', q5, q6, q2⟩

/-- The outer park's route, frozen at the base `[` / `{`: a finished flow node at `sp_base`, read at
the park's floor `m`, closes the stream over the events before the open, under the `[206]` premise
read from the base (a frozen route cannot follow the scanner state; `FlowInvR` relates the two). -/
@[expose] def FlowRoute (sp_start sp_base : SurfPos) (m : Nat) (ev_pre : List Event) : Prop :=
  ∀ sp_tok evs, TFlowContent m .flowOut sp_base sp_tok evs → ∀ sp_mid, SSLComments sp_tok sp_mid →
    SForbiddenFree sp_base sp_mid → TLYamlStream sp_start sp_mid (ev_pre ++ evs)

/-- The fold's state inside a flow collection: the S-side tuple, the T stack, the event coupling
(nothing held: `p = []`), the scanner bundle, and the outer park as its closed stream, its floor and
what was frozen at the base `[` / `{` (`R`, item 639: the stream's route for `FlowInv`, the entry's
route for a flow key), which no step inside reads. -/
@[expose] def FlowInvR (R : SurfPos → Nat → List Event → Prop) (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ sp_gram sp_block sp_base sp_flow sp_scan sp_blockT ev_c ev_o ev m,
    SLYamlStream sp_start sp_gram ∧ BlockStack sp_gram sp_block ∧
    TFlowStackK sp_start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) sp_block sp_base sp_flow ev ∧
    ScannerSurfCorr sc sp_scan ∧
    (InteriorGap sc (tailOf sc.tokens) sp_flow sp_scan ∧ LastTokenReal sc.tokens ∧
      sc.allowDirectives = false) ∧
    FlowCoupled sc sp_flow sp_scan (ev_c ++ ev_o) ev [] ∧ ScanBundle sc ∧
    TLYamlStream sp_start sp_blockT ev_c ∧ R sp_base m (ev_c ++ ev_o) ∧
    m ≤ minContentIndentOf sc ∧ (∀ e, ForbiddenFree.DocFree sc e → SForbiddenFree sp_base e)

/-- The fold's state inside a flow collection, the outer park's route frozen (`FlowRoute`). -/
@[expose] def FlowInv (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  FlowInvR (FlowRoute sp_start) sp_start sc

/-- What the base `]` / `}` leaves (item 639): the closed collection as `[158]` content from the base
bracket to the cursor, with what was frozen at the open, the stream and its events, the comment gate
behind the bracket, and the S side and the bundle at depth 0. -/
@[expose] def FlowClosedR (R : SurfPos → Nat → List Event → Prop) (sp_start : SurfPos) (s' : ScannerState) : Prop :=
  ∃ sp_base sp_tok sp_blockT ev_c ev_o evs m,
    TSLYamlStream sp_start s' sp_blockT ev_c (ev_o ++ evs) [] ∧ R sp_base m (ev_c ++ ev_o) ∧
    TFlowContent m .flowOut sp_base sp_tok evs ∧ ScannerSurfCorr s' sp_tok ∧
    (s'.col ≠ 0 → ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk s' ∧ s'.peek? = some '#')) ∧
    0 < s'.offset ∧ s'.allowDirectives = false ∧ SDepth0 sp_start s' ∧ ScanBundle s' ∧
    (∀ e, ForbiddenFree.DocFree s' e → SForbiddenFree sp_base e) ∧ NodeLast s'

/-- **The fold's one step inside a flow collection, whatever was frozen at the open** (item 639).
Staying inside keeps `FlowInvR R`; the base `]` / `}` leaves `FlowClosedR R`, the closed content
beside what was frozen. -/
lemma flow_fold_step {R : SurfPos → Nat → List Event → Prop} (sp_start : SurfPos) (sc s' : ScannerState)
    (h_ok : scanNextToken sc = .ok (some s'))
    (h1 : 1 ≤ sc.flowLevel) (hF : FlowInvR R sp_start sc) :
    (1 ≤ s'.flowLevel → FlowInvR R sp_start s') ∧
      (s'.flowLevel = 0 → FlowClosedR R sp_start s') := by
  have h_off : 0 < s'.offset :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress sc s' h_ok)
  obtain ⟨sp_gram, sp_block, sp_base, sp_flow, sp_scan, sp_blockT, ev_c, ev_o, ev, m, h_stream, h_stack, h_flowK,
    h_corr, h_int, h_cpl, b, h_closed, h_route, h_m, h_base⟩ := hF
  have hb' : ScanBundle s' := b.step h_ok
  have h_m' : m ≤ minContentIndentOf s' := by
    rw [minContentIndentOf_congr (L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow sc s'
      (inFlow_of_flowLevel_eq (by omega : sc.flowLevel = (sc.flowLevel - 1) + 1)) h_ok)]
    exact h_m
  have h_pending : sc.flowLevel = 0 → PendingNode sc false sp_start sp_flow sp_scan := fun h => by omega
  have h_interior : sc.flowLevel ≥ 1 → InteriorGap sc (tailOf sc.tokens) sp_flow sp_scan ∧
      LastTokenReal sc.tokens ∧ sc.allowDirectives = false := fun _ => h_int
  obtain ⟨d, hd⟩ : ∃ d, sc.flowLevel = d + 1 := ⟨sc.flowLevel - 1, by omega⟩
  have h_ok₀ := h_ok
  unfold scanNextToken at h_ok
  simp only [bind, Except.bind, pure, Except.pure] at h_ok
  split at h_ok
  · simp at h_ok
  · split at h_ok
    · exact absurd (Except.ok.inj h_ok) nofun
    · rename_i s_pre c_pre h_pre
      split at h_ok
      · simp at h_ok
      rename_i u_dn h_dn
      cases u_dn
      split at h_ok
      · simp at h_ok
      rename_i u_fv h_fv
      cases u_fv
      generalize h_str_eq : scanNextToken_dispatchStructural s_pre c_pre = str_res at h_ok
      split at h_ok
      · simp at h_ok
      · split at h_ok
        · rename_i s_str
          have hfl := preprocess_preserves_flowLevel sc s_pre c_pre h_pre
          exact absurd h_str_eq (L4YAML.Proofs.ScannerAllowDirectives.dispatchStructural_inFlow_no_success
            s_pre s_str c_pre (inFlow_of_flowLevel_eq (hfl.trans hd))
            ((L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives sc s_pre c_pre h_pre).trans h_int.2.2))
        · split at h_ok
          · simp at h_ok
          · split at h_ok
            · simp at h_ok
            rename_i u_bare h_bare
            cases u_bare
            have h_back : ∀ e, ForbiddenFree.DocFree s' e → SForbiddenFree sp_base e := fun e h =>
              h_base e (ForbiddenFree.DocFree.back_step h_corr h_ok₀ h_pre (fun ⟨h0, hb⟩ => by
                have := ForbiddenFree.dispatchStructural_none_not_boundary h_str_eq
                simp [h0, hb] at this) h)
            split at h_ok
            · simp at h_ok
            · split at h_ok
              · rename_i s_flow_out h_flow_disp
                have h := Except.ok.inj h_ok; injection h with h; subst h
                obtain ⟨g', bl', fl', sn', ev_g, q1, q2, _, q4, q5, q6, q7, q8⟩ :=
                  accum_step_flow_pairK (h_dfb := fun e => ForbiddenFree.DocFree.back_step h_corr h_ok₀ h_pre (fun ⟨h0, hb⟩ => by
                      have := ForbiddenFree.dispatchStructural_none_not_boundary h_str_eq
                      simp [h0, hb] at this)) sc sp_start sp_gram sp_block sp_flow sp_scan s_pre s_flow_out c_pre
                    h_stream h_stack h_flowK h_pending h_corr h_interior h_pre b.sound h_dn h_fv h_bare
                    b.base b.mono h_str_eq h_flow_disp
                rcases q4 with ⟨hpos', sb, hsb, hK⟩ | ⟨h0, hin, hK0, sp_tok, hct, hclose⟩
                · refine ⟨fun h1' => ?_, fun h0' => by omega⟩
                  rcases hsb with ⟨_, rfl⟩ | ⟨h0, _⟩
                  · exact ⟨g', bl', sb, fl', sn', sp_blockT, ev_c, ev_o, ev ++ ev_g, m, q1, q2, hK, q6, q7 (by omega),
                      ((q8 _ _).1 (by omega) h_cpl).1 (by omega), hb', h_closed, h_route, h_m', h_back⟩
                  · omega
                · refine ⟨fun h1' => by omega, fun _ => ?_⟩
                  have hgo := ((q8 (ev_c ++ ev_o) []).1 (by omega) h_cpl).2 h0
                  exact ⟨sp_base, sp_tok, sp_blockT, ev_c, ev_o, ev ++ ev_g, m,
                    ⟨h_closed, by simpa [List.append_assoc] using hgo⟩, h_route, hclose m h_m, hct,
                    flow_dispatch_gate
                      (L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update
                        (L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_pre c_pre h_pre).choose_spec)
                      (by have hp := L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre
                          split <;> exact hp) h_flow_disp,
                    h_off, L4YAML.Proofs.StreamAccum.nodir_of_flow_dispatch h_flow_disp,
                    ⟨false, g', bl', fl', sn', q1, hK0.1, q5 h0, nofun, q6, q2⟩, hb', h_back,
                    nodeLast_of_flowClose h_flow_disp (by
                      rw [show (if s_pre.allowDirectives then
                          { s_pre with allowDirectives := false, documentEverStarted := true } else s_pre).flowLevel =
                        s_pre.flowLevel by split <;> rfl, preprocess_preserves_flowLevel sc s_pre c_pre h_pre]
                      omega) h0⟩
              · rename_i h_flow_none
                split at h_ok
                · simp at h_ok
                · split at h_ok
                  · rename_i s_blk h_blk
                    have h := Except.ok.inj h_ok; injection h with h; subst h
                    obtain ⟨g', bl', fl', sn', ev_g, q1, q2, _, hK, _, q6, q7, hHg⟩ :=
                      accum_step_key_pairK (h_dfb := fun e => ForbiddenFree.DocFree.back_step h_corr h_ok₀ h_pre (fun ⟨h0, hb⟩ => by
                      have := ForbiddenFree.dispatchStructural_none_not_boundary h_str_eq
                      simp [h0, hb] at this)) sc sp_start sp_gram sp_block sp_flow sp_scan s_pre s_blk c_pre
                        h_stream b.kbc b.scf h_stack h_flowK h_pending h_corr h_interior h_pre h_dn h_fv
                        h_str_eq h_blk h_bare b.base b.mono b.sound b.cf b.lkt (by omega)
                    have hfl' : s_blk.flowLevel = sc.flowLevel :=
                      (ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ h_blk).trans
                        ((show (if s_pre.allowDirectives then { s_pre with allowDirectives := false, documentEverStarted := true } else s_pre).flowLevel = s_pre.flowLevel by split <;> rfl).trans (preprocess_preserves_flowLevel sc s_pre c_pre h_pre))
                    refine ⟨fun h1' => ?_, fun h0' => by omega⟩
                    exact ⟨g', bl', sp_base, fl', sn', sp_blockT, ev_c, ev_o, ev ++ ev_g, m, q1, q2, hK, q6, q7 (by omega),
                      key_step_coupled (by omega) b.akpi h_pre h_blk hHg h_cpl fl' sn', hb', h_closed, h_route, h_m', h_back⟩
                  · rename_i h_blk_none
                    split at h_ok
                    · simp at h_ok
                    · rename_i u_adj h_adj
                      cases u_adj
                      split at h_ok
                      · simp at h_ok
                      · rename_i s_cnt h_cnt
                        have h := Except.ok.inj h_ok; injection h with h; subst h
                        have h_not_doc : (if s_pre.allowDirectives then
                              { s_pre with allowDirectives := false, documentEverStarted := true }
                            else s_pre).col = 0 →
                          atDocumentBoundary (if s_pre.allowDirectives then
                              { s_pre with allowDirectives := false, documentEverStarted := true }
                            else s_pre) = false := by
                          split
                          · intro hcol
                            have : atDocumentBoundary
                              { s_pre with allowDirectives := false, documentEverStarted := true }
                              = atDocumentBoundary s_pre := by
                              unfold atDocumentBoundary atDocumentStart atDocumentEnd
                                ScannerState.peekAt?; rfl
                            rw [this]
                            exact dispatchStructural_none_not_doc_boundary h_str_eq hcol
                          · exact dispatchStructural_none_not_doc_boundary h_str_eq
                        obtain ⟨g', bl', fl', sn', ev_n, q1, q2, _, q4, q5, hbl, hK, q8⟩ :=
                          accum_step_content_pairK (h_dfb := fun e => ForbiddenFree.DocFree.back_step h_corr h_ok₀ h_pre (fun ⟨h0, hb⟩ => by
                      have := ForbiddenFree.dispatchStructural_none_not_boundary h_str_eq
                      simp [h0, hb] at this)) sc sp_start sp_gram sp_block sp_flow sp_scan s_pre s_cnt c_pre
                            h_stream h_stack h_flowK h_pending h_corr h_interior h_pre b.sound h_dn h_fv
                            h_flow_none h_blk_none h_adj h_bare b.base b.mono h_cnt h_str_eq h_not_doc hd
                        subst hbl
                        have hfl' : s_cnt.flowLevel = sc.flowLevel :=
                          (ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h_cnt).trans
                            ((show (if s_pre.allowDirectives then { s_pre with allowDirectives := false, documentEverStarted := true } else s_pre).flowLevel = s_pre.flowLevel by split <;> rfl).trans (preprocess_preserves_flowLevel sc s_pre c_pre h_pre))
                        refine ⟨fun h1' => ?_, fun h0' => by omega⟩
                        exact ⟨g', bl', sp_base, fl', sn', sp_blockT, ev_c, ev_o, ev ++ ev_n, m, q1, q2, hK, q4, q5 (by omega),
                          q8 _ _ h_cpl, hb', h_closed, h_route, h_m', h_back⟩

/-- The base `]` / `}` over the stream's route lands on `Depth0`, the finished node parked as content. -/
lemma depth0_of_flowClosed {sp_start : SurfPos} {s' : ScannerState}
    (hC : FlowClosedR (FlowRoute sp_start) sp_start s') : Depth0 sp_start s' := by
  obtain ⟨sp_base, sp_tok, sp_blockT, ev_c, ev_o, evs, m, hS, h_route, h_cnt, hct, h_gate, h_off, h_nodir, hSD, hb', h_back, h_last⟩ := hC
  exact ⟨⟨false, sp_blockT, sp_tok, ev_c, ev_o ++ evs, [], hS,
    .pendingContent sp_blockT sp_tok sp_tok ev_c _
      (fun _ sp_mid h_ssl h_df => by
        simpa [List.append_assoc] using h_route sp_tok _ h_cnt sp_mid h_ssl (h_back _ h_df))
      (GStar.nil _) (fun _ => h_gate) h_off h_nodir (.inl h_last), hct, nofun⟩, hSD, hb'⟩

/-- **The outer park's route for a flow node** (item 558): each `ContentPark` takes a finished flow
node at its separation, as it takes a scalar (`content_step_park`). -/
lemma flow_route_park {sp_start sp_scan sp_prep : SurfPos} {sc s_prep : ScannerState} {c c' : Char}
    {ev_c ev : List Event} {m : Nat}
    (park : ContentPark (TDocStream sp_start sc) sp_scan c ev_c m ev)
    (h_sep : SSeparate m .flowOut sp_scan sp_prep)
    (h_corr : ScannerSurfCorr sc sp_scan) (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c')))
    (hc : ScannerSurfCorr s_prep sp_prep) (h_tn : tabNextOk sp_prep.chars = true) :
    FlowRoute sp_start sp_prep m (ev_c ++ ev) := by
  intro sp_tok evs hT sp_mid h_ssl h_ff
  have h_df := docFree_of_landing h_corr h_pre hc h_ff
  revert h_df
  show TDocStream sp_start sc sp_mid (ev_c ++ ev ++ evs)
  cases park with
  | block n _ h_close =>
    exact h_close sp_mid evs (.node n .blockIn _ _ _
      (.flowInBlock (n + 1) .blockIn sp_scan sp_prep sp_tok sp_mid evs h_sep (.of_next h_tn) (.content _ _ _ _ _ hT) h_ssl))
  | mapValue n _ h_close =>
    exact h_close sp_mid evs (TBlockNode.blockOut_of_blockIn
      (.flowInBlock (n + 1) .blockIn sp_scan sp_prep sp_tok sp_mid evs h_sep (.of_next h_tn) (.content _ _ _ _ _ hT) h_ssl))
  | props _ sp_node sp_p ev_o ev_p h_sepP h_props h_route h_value h_tabP =>
    simpa [List.append_assoc] using h_route sp_mid (ev_p ++ evs)
      (.flowInBlock m .blockIn sp_node sp_p sp_tok sp_mid (ev_p ++ evs) h_sepP h_tabP
        (.propsContent m .flowOut sp_p sp_scan sp_prep sp_tok ev_p evs h_props h_sep (fun _ => .of_next h_tn) hT) h_ssl)
  | docStart ed h_doc_route =>
    have h0 : SSeparate 0 .flowOut sp_scan sp_prep := h_sep
    simpa [List.append_assoc] using h_doc_route sp_mid evs (TAlt.left _ _ _
      (.flowInBlock 0 .blockIn sp_scan sp_prep sp_tok sp_mid evs h0 (.of_next h_tn) (.content _ _ _ _ _ hT) h_ssl))

/-- **The park tie, T side** (item 565): the T park carries its own scanner facts, so a pending node
at a value character is a `ContentPark` with its floor and its separator, or one of the four parks
that are not a `ContentPark` (the seed, `...`, a finished content node, content in a compact entry). -/
lemma TPendingNode.contentPark {sp_start sp_block sp_scan : SurfPos} {sc : ScannerState} {c : Char}
    {ev_c ev : List Event} {p : List String}
    (hP : TPendingNode sp_start sc false sp_block sp_scan ev_c ev p)
    (h_value : c ≠ '&' ∧ c ≠ '!' ∧ c ≠ '*') :
    (∃ m, ContentPark (TDocStream sp_start sc) sp_scan c ev_c m ev ∧
        L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m ∧
        L4YAML.Proofs.StreamAccum.NextIsSep sc ∧ p = []) ∨
      (sp_scan = sp_block ∧ sp_scan.col = 0 ∧ ev = [] ∧ ev_c = [] ∧ SLDocumentPrefix sp_start sp_scan ∧
        p = []) ∨
      (ev = [.endDocument] ∧ SCDocumentEnd sp_block sp_scan ∧
        L4YAML.Proofs.LineOpenGuard.LineTailSuffix sp_scan.chars ∧ L4YAML.Proofs.StreamAccum.NextIsSep sc) ∨
      (∃ sp_gram, (ParkClear sc →
          ∀ sp_mid, SSLComments sp_gram sp_mid → TDocStream sp_start sc sp_mid (ev_c ++ ev)) ∧
        GStar SSWhite sp_gram sp_scan ∧ 0 < sc.offset ∧ FinishedLast sc) := by
  cases hP with
  | noPending _ _ h_col h_nodoc h_nil => exact .inr (.inl ⟨rfl, h_col, rfl, h_nil, h_nodoc, rfl⟩)
  | pendingDocEnd _ _ _ h_marker h_line h_next => exact .inr (.inr (.inl ⟨rfl, h_marker, h_line, h_next⟩))
  | pendingDocStart _ _ _ ed h_doc h_floor h_next => exact .inl ⟨0, .docStart ed h_doc, h_floor, h_next, rfl⟩
  | pendingContent _ _ sp_gram _ _ h_closable h_run _ h_off _ h_last =>
    exact .inr (.inr (.inr ⟨sp_gram, h_closable, h_run, h_off, h_last⟩))
  | pendingProps _ _ sp_node sp_p n _ ev_o ev_p h_sep h_props h_route h_floor h_next _ _ _ h_tab =>
    exact .inl ⟨n, .props n sp_node sp_p ev_o ev_p h_sep h_props h_route h_value h_tab, h_floor, h_next, rfl⟩
  | pendingBlock _ _ n _ _ h_close h_floor h_next => exact .inl ⟨n + 1, .block n _ h_close, h_floor, h_next, rfl⟩
  | pendingMapValue _ _ n _ _ h_close h_floor h_next =>
    exact .inl ⟨n + 1, .mapValue n _ h_close, h_floor, h_next, rfl⟩
  | pendingKey _ _ n _ _ h_close h_floor h_next =>
    exact .inl ⟨n + 1, .mapValue n _ (fun _ _ h => h_close _ _ (.node _ _ _ _ _ h)), h_floor, h_next, rfl⟩
  | pendingBlockContent _ _ sp_gram _ _ _ h_closable _ h_run _ h_off _ h_last =>
    exact .inr (.inr (.inr ⟨sp_gram, h_closable, h_run, h_off, .inl h_last⟩))

/-- **Preprocessing is silent** (item 566): its writers are the armed unwind (`blockEnd`s) and the
save (two placeholders); neither has an event, so the token events ride it. -/
lemma preprocess_goOut {sc s_prep : ScannerState} {c : Char}
    (h : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    goOut s_prep.tokens.toList [] = goOut sc.tokens.toList [] := by
  obtain ⟨s_u, s_skip, hsk, rfl, h_cases⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have h_skip : s_skip.tokens = sc.tokens := ScannerCorrectness.skipToContent_preserves_tokens sc s_skip hsk
  have h_close : ∀ s : ScannerState, (closeStaleExplicitKey s).tokens = s.tokens := by
    intro s
    rcases L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_cases s with h | ⟨_, _, h⟩ <;> rw [h] <;> rfl
  have h_u : goOut s_u.tokens.toList [] = goOut sc.tokens.toList [] := by
    rcases h_cases with rfl | rfl
    · rw [h_skip]
    · obtain ⟨ends, he, hall⟩ := unwindIndents_tokens_append s_skip (s_skip.col : Int)
      show goOut (unwindIndents s_skip (s_skip.col : Int)).tokens.toList [] = _
      rw [he, goOut_append, h_skip]
      have := goOut_blockEnds ends hall [] (goOut sc.tokens.toList []).2
      rw [List.append_nil] at this
      rw [this]; simp [goOut]
  rw [h_close, ← h_u]
  unfold saveSimpleKey
  split
  · rfl
  · split
    · show goOut ((s_u.tokens.push _).push _).toList [] = _
      rw [Array.toList_push, Array.toList_push, List.append_assoc, goOut_append]
      simp [goOut, tokenEvent]
    · rfl

/-- **What a depth-0 `[` / `{` needs from the block side** (item 558): the S-side tuple, the scanner
bundle, the closed stream and the preprocessed token events, and the park with its floor.  The last
disjunction is the park (with its floor, the under-run excluded), the line start (item 559:
nothing pending at column 0, floor 0, the bare-document route), or the `...` park (item 562: the
marker, `endDocument` open, the bracket across the marker's `[79]`; `suffixRoute`). -/
@[expose] def OpenFacts (sp_start : SurfPos) (sc s_prep : ScannerState) (c : Char) : Prop :=
  ∃ sp_gram sp_block sp_base sp_flow sp_scan sp_blockT ev_c ev m,
    SLYamlStream sp_start sp_gram ∧ BlockStack sp_gram sp_block ∧
    TFlowStackK sp_start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) sp_block sp_base sp_flow [] ∧
    PendingNode sc false sp_start sp_flow sp_scan ∧ ScannerSurfCorr sc sp_scan ∧ ScanBundle sc ∧
    TLYamlStream sp_start sp_blockT ev_c ∧
    goOut s_prep.tokens.toList [] = (ev_c ++ ev, []) ∧
    ((ContentPark (TDocStream sp_start sc) sp_scan c ev_c m ev ∧ IndentFloor sc m ∧ NextIsSep sc ∧
      (∀ sp_prep sp_mid, ScannerSurfCorr s_prep sp_prep → SSLComments sp_scan sp_mid → sp_mid.col = 0 →
        ¬ WhiteRunUnderRun m sp_mid sp_prep)) ∨
     (m = 0 ∧ sp_scan.col = 0 ∧ ∀ sp_m ev_n, TBlockNode 0 .blockIn sp_scan sp_m ev_n →
        TDocStream sp_start sc sp_m (ev_c ++ ev ++ ev_n)) ∨
     (m = 0 ∧ ev = [.endDocument] ∧ SCDocumentEnd sp_blockT sp_scan ∧
      ∀ sp_prep, ScannerSurfCorr s_prep sp_prep →
        ∃ sp_mid, SSLComments sp_scan sp_mid ∧ SSeparateLines 0 sp_mid sp_prep))

/-- `OpenFacts` with the park's side replaced by what the open freezes (item 639): at a bracket,
`R` at the preprocessed cursor with the floor `m`. -/
@[expose] def OpenFactsR (R : SurfPos → Nat → List Event → Prop) (sp_start : SurfPos) (sc s_prep : ScannerState)
    (c : Char) : Prop :=
  ∃ sp_gram sp_block sp_base sp_flow sp_scan sp_blockT ev_c ev m,
    SLYamlStream sp_start sp_gram ∧ BlockStack sp_gram sp_block ∧
    TFlowStackK sp_start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) sp_block sp_base sp_flow [] ∧
    PendingNode sc false sp_start sp_flow sp_scan ∧ ScannerSurfCorr sc sp_scan ∧ ScanBundle sc ∧
    TLYamlStream sp_start sp_blockT ev_c ∧
    goOut s_prep.tokens.toList [] = (ev_c ++ ev, []) ∧
    ((c = '[' ∨ c = '{') → ∀ sb, ScannerSurfCorr s_prep sb →
      R sb m (ev_c ++ ev) ∧ m ≤ minContentIndentOf s_prep)

/-- At depth 0 the T stack is the S stack: no frame, no event. -/
lemma tflowStackK_of_depth0 {sp_start sp_block sp_flow : SurfPos} {sc : ScannerState} (h0 : sc.flowLevel = 0)
    (h : FlowStackK sp_start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) sp_block sp_flow) :
    TFlowStackK sp_start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) sp_block sp_block sp_flow [] := by
  refine ⟨h, ?_⟩
  obtain ⟨n, kc, km, g, s0, _, hB, hsz, _⟩ := h
  have hks : sc.flowStack = #[] := Array.eq_empty_of_size_eq_zero (by omega)
  rw [h0, hks] at hB ⊢
  generalize tailOf sc.tokens = tl at hB ⊢
  cases hB with
  | nil sp tl => exact ⟨#[], #[], 0, L4YAML.Proofs.StreamAccum.KmSound.empty sc 0, L4YAML.Proofs.StreamAccum.KpSound.empty sc, fun n _ => ⟨.nil _ _, by omega⟩⟩
  | «open» d ks km tl sp_block sp_cur h => cases h

/-- **What the fold's depth-0 state does not give a depth-0 `[` / `{`** (item 566), both read
off the state: a directive run pending (either side's `b` implies the flag), or handles pending. -/
@[expose] def OpenResidue (sc : ScannerState) : Prop :=
  sc.directivesPresent = true ∨ (goOut sc.tokens.toList []).2 ≠ []

/-- **A finished content node at the cursor** (item 566): the scanned events are a stream once `[79]`
closes them, and the cursor is past the input's start (a seed with no BOM is not such a state; `scanSeed` consumes a
leading BOM, so that seed is not told apart).  The
implicit-key open (`k: v⏎[a]: b`) consumes it; it is not a side to refute. -/
@[expose] def OpenFinished (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ sp_scan sp_gram, ScannerSurfCorr sc sp_scan ∧
    (ParkClear sc →
      ∀ sp_mid, SSLComments sp_gram sp_mid → TDocStream sp_start sc sp_mid (goOut sc.tokens.toList []).1) ∧
    GStar SSWhite sp_gram sp_scan ∧ 0 < sc.offset ∧ FinishedLast sc

/-- **The `...` landing** (item 568): a bracket behind a document end marker stands on a later
line.  `scanDocumentEnd` leaves only `[79]` on the marker's line (`h_line`), so a preprocess that
hands a bracket crossed a break; the landing is at column 0 and reads `[70]` at index 0. -/
lemma docEnd_landing {sc s_prep : ScannerState} {c : Char} {sp_block sp_scan sp_prep : SurfPos}
    (h_marker : SCDocumentEnd sp_block sp_scan)
    (h_line : L4YAML.Proofs.LineOpenGuard.LineTailSuffix sp_scan.chars)
    (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc)
    (h_corr : ScannerSurfCorr sc sp_scan) (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : c = '[' ∨ c = '{') (h_corr' : ScannerSurfCorr s_prep sp_prep) :
    ∃ sp_mid, SSLComments sp_scan sp_mid ∧ SSeparateLines 0 sp_mid sp_prep := by
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, h_cmt, h_corr_p, h_pk, _⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_landing sc sp_scan s_prep c h_corr h_pre
      (GStar.nil _) (fun _ _ => h_next.gate)
  obtain rfl := ScannerSurfCorr_unique h_corr' h_corr_p
  have h_eq : sp_prep = sp_ws := by
    cases h_pk with
    | inl h => exact h
    | inr h => rw [L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre] at h; cases h
  subst h_eq
  rcases h_disj with ⟨h_ssl, h_col, _⟩ | ⟨rfl, _⟩
  · exact ⟨sp_mid, h_ssl, .commented 0 sp_mid sp_mid sp_prep (L4YAML.Proofs.StreamAccum.sslComments_refl_of_col0 h_col)
      (SFlowLinePrefix.mk 0 sp_mid sp_mid sp_prep (SIndent.zero sp_mid)
        (ScalarProduction.gstar_sswhite_to_gopt_sep h_ws))⟩
  · exact (L4YAML.Proofs.LineOpenGuard.LineNoOpen.no_open_across_whites h_line.toLineNoOpen h_ws
      (L4YAML.Proofs.LineOpenGuard.head_of_peek h_corr' (L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre)) h_c).elim

/-- **A park the open under-runs** (item 570): the bracket crossed a line and stands left of the
park's floor (`k:⏎[a]: b`, column 0 under floor 1).  It records the landing only, not what follows the
close: the bracket heads an implicit key of an outer mapping, or the scan is refused after the close
(`k:⏎[a]`).  Like `OpenFinished` it is a side to consume, not to refute. -/
@[expose] def OpenUnderRun (sp_start : SurfPos) (sc s_prep : ScannerState) (c : Char) : Prop :=
  ∃ m sp_scan sp_prep sp_mid ev_c ev, ContentPark (TDocStream sp_start sc) sp_scan c ev_c m ev ∧ IndentFloor sc m ∧ NextIsSep sc ∧
    ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_prep ∧ SSLComments sp_scan sp_mid ∧ sp_mid.col = 0 ∧
    WhiteRunUnderRun m sp_mid sp_prep

/-- **The producer of `OpenFacts`** (item 566) off the fold's depth-0 state.  Paid here: the
transport across the silent preprocess (`preprocess_goOut`), the depth-0 T stack, the line-start side
(`bareRoute` off the seed's `[202]*`), the agreement of the two sides' cursors.  Paid at item 568: the
landing behind `...` (`docEnd_landing`).  Still a premise: the character is a bracket (`h_c`); beside
`OpenFacts`, `OpenResidue` (to refute), and `OpenFinished` / `OpenUnderRun` (the implicit-key open's
inputs; item 570: the under-run is not excluded, it is a side). -/
lemma open_facts_of_depth0 {sp_start : SurfPos} {sc s_prep : ScannerState} {c : Char}
    (hD : Depth0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : c = '[' ∨ c = '{') :
    OpenFacts sp_start sc s_prep c ∨ OpenResidue sc ∨ OpenFinished sp_start sc ∨ OpenUnderRun sp_start sc s_prep c := by
  have h_value : c ≠ '&' ∧ c ≠ '!' ∧ c ≠ '*' := by rcases h_c with rfl | rfl <;> decide
  obtain ⟨⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, hdT⟩,
    ⟨bS, sp_gram, sp_block, sp_flow, sp_scan', h_stream, h_flow, h_pending, hdS, h_corr', h_stack⟩, hB⟩ := hD
  obtain rfl := ScannerSurfCorr_unique h_corr' h_corr
  cases bT with
  | true => exact .inr (.inl (.inl (hdT rfl)))
  | false =>
  cases bS with
  | true => exact .inr (.inl (.inl (hdS rfl)))
  | false =>
  have h_flowT := tflowStackK_of_depth0 h0 h_flow
  have h_tr := (preprocess_goOut h_pre).trans hS.events
  rcases hP.contentPark (c := c) h_value with ⟨m, park, h_floor, h_next, rfl⟩ | ⟨rfl, h_col, rfl, rfl, h_nodoc, rfl⟩ |
      ⟨rfl, h_marker, h_line, h_next⟩ | ⟨sp_g, h_closable, h_run⟩
  · by_cases hU : ∀ sp_prep sp_mid, ScannerSurfCorr s_prep sp_prep → SSLComments sp_scan' sp_mid → sp_mid.col = 0 →
        ¬ WhiteRunUnderRun m sp_mid sp_prep
    · exact .inl ⟨sp_gram, sp_block, sp_block, sp_flow, sp_scan', sp_blockT, ev_c, ev, m, h_stream, h_stack, h_flowT,
        h_pending, h_corr, hB, hS.stream, h_tr, .inl ⟨park, h_floor, h_next, hU⟩⟩
    · obtain ⟨sp_prep, hU⟩ := Classical.not_forall.mp hU
      obtain ⟨sp_mid, hU⟩ := Classical.not_forall.mp hU
      obtain ⟨hc, hU⟩ := Classical.not_imp.mp hU
      obtain ⟨hs, hU⟩ := Classical.not_imp.mp hU
      obtain ⟨hcol, hU⟩ := Classical.not_imp.mp hU
      exact .inr (.inr (.inr ⟨m, _, sp_prep, sp_mid, ev_c, ev, park, h_floor, h_next, h_corr, hc, hs, hcol,
        Classical.not_not.mp hU⟩))
  ·     exact .inl ⟨sp_gram, sp_block, sp_block, sp_flow, _, _, [], [], 0, h_stream, h_stack, h_flowT,
      h_pending, h_corr, hB, hS.stream, h_tr,
      .inr (.inl ⟨rfl, h_col, fun sp_m ev_n h h_df => by
        simpa using TLYamlStream.bareRoute h_nodoc sp_m ev_n h (h_df _ h_corr)⟩)⟩
  · by_cases hp : p = []
    · subst hp
      exact .inl ⟨sp_gram, sp_block, sp_block, sp_flow, sp_scan', sp_blockT, ev_c, _, 0, h_stream, h_stack, h_flowT,
        h_pending, h_corr, hB, hS.stream, h_tr,
        .inr (.inr ⟨rfl, rfl, h_marker, fun sp_prep hc => docEnd_landing h_marker h_line h_next h_corr h_pre h_c hc⟩)⟩
    · exact .inr (.inl (.inr (by rw [hS.events]; exact hp)))
  · exact .inr (.inr (.inl ⟨_, sp_g, h_corr, by rw [hS.events]; exact h_closable, h_run.1, h_run.2⟩))

/-- **The base open, one fold step** (item 558): at depth 0 only the flow dispatcher raises the
depth; the park's separation comes off the preprocess, its route takes the bracket's position. -/
lemma flow_open_step {R : SurfPos → Nat → List Event → Prop} (sp_start : SurfPos) (sc s' : ScannerState)
    (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (hO : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → OpenFactsR R sp_start sc s_prep c) :
    FlowInvR R sp_start s' := by
  have h_ok₀ := h_ok
  unfold scanNextToken at h_ok
  simp only [bind, Except.bind, pure, Except.pure] at h_ok
  split at h_ok
  · simp at h_ok
  · split at h_ok
    · exact absurd (Except.ok.inj h_ok) nofun
    · rename_i s_pre c_pre h_pre
      have hfl := preprocess_preserves_flowLevel sc s_pre c_pre h_pre
      have h_ad_fl : (if s_pre.allowDirectives then
          { s_pre with allowDirectives := false, documentEverStarted := true } else s_pre).flowLevel = 0 := by
        rw [← h0, ← hfl]; split <;> rfl
      split at h_ok
      · simp at h_ok
      rename_i u_dn h_dn
      cases u_dn
      split at h_ok
      · simp at h_ok
      rename_i u_fv h_fv
      cases u_fv
      generalize h_str_eq : scanNextToken_dispatchStructural s_pre c_pre = str_res at h_ok
      split at h_ok
      · simp at h_ok
      · split at h_ok
        · rename_i s_str
          have h := Except.ok.inj h_ok; injection h with h; subst h
          have := ScannerCorrectness.dispatchStructural_preserves_flowLevel _ _ _ h_str_eq
          omega
        · split at h_ok
          · simp at h_ok
          · split at h_ok
            · simp at h_ok
            rename_i u_bare h_bare
            cases u_bare
            split at h_ok
            · simp at h_ok
            · split at h_ok
              · rename_i s_flow_out h_flow_disp
                have h := Except.ok.inj h_ok; injection h with h; subst h
                obtain ⟨sp_gram, sp_block, sp_base, sp_flow, sp_scan, sp_blockT, ev_c, ev_o, m, h_stream, h_stack,
                  h_flowK, h_pending, h_corr, b, h_closed, h_go, h_side⟩ := hO _ _ h_pre
                obtain ⟨g', bl', fl', sn', ev_g, q1, q2, arm, q4, _, q6, q7, q8⟩ :=
                  accum_step_flow_pairK (h_dfb := fun e => ForbiddenFree.DocFree.back_step h_corr h_ok₀ h_pre (fun ⟨h0, hb⟩ => by
                      have := ForbiddenFree.dispatchStructural_none_not_boundary h_str_eq
                      simp [h0, hb] at this)) sc sp_start sp_gram sp_block sp_flow sp_scan s_pre s_flow_out c_pre
                    h_stream h_stack h_flowK (fun _ => h_pending) h_corr (fun h => by omega) h_pre b.sound h_dn h_fv
                    h_bare b.base b.mono h_str_eq h_flow_disp
                have h_c : c_pre = '[' ∨ c_pre = '{' := by
                  cases arm with
                  | openBase bb _ _ _ _ _ h_c => subst h_c; cases bb <;> simp
                  | _ => omega
                have h_open : ∃ sb, ScannerSurfCorr s_pre sb ∧
                    TFlowStackK sp_start s_flow_out s_flow_out.flowLevel s_flow_out.flowStack
                      (tailOf s_flow_out.tokens) bl' sb fl' ([] ++ ev_g) := by
                  rcases q4 with ⟨_, sb, hsb, hK⟩ | ⟨h0', _⟩
                  · rcases hsb with ⟨hpos, _⟩ | ⟨_, _, hbr⟩
                    · omega
                    · exact ⟨sb, hbr, hK⟩
                  · omega
                obtain ⟨sb, hbr, hK⟩ := h_open
                have h_route : R sb m (ev_c ++ ev_o) ∧ m ≤ minContentIndentOf s_flow_out := by
                  refine ⟨(h_side h_c sb hbr).1, ?_⟩
                  rw [minContentIndentOf_congr
                    ((L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents h_flow_disp).trans
                      (by split <;> rfl : (if s_pre.allowDirectives then
                          { s_pre with allowDirectives := false, documentEverStarted := true }
                        else s_pre).indents = s_pre.indents))]
                  exact (h_side h_c sb hbr).2
                have hnb : ¬ (s_pre.col = 0 ∧ atDocumentBoundary s_pre = true) := fun ⟨h0, hb⟩ => by
                  have := ForbiddenFree.dispatchStructural_none_not_boundary h_str_eq
                  simp [h0, hb] at this
                exact ⟨g', bl', sb, fl', sn', sp_blockT, ev_c, ev_o, [] ++ ev_g, m, q1, q2, hK, q6, q7 (by omega),
                  (q8 _ _).2 h0 h_go, b.step h_ok₀, h_closed, h_route.1, h_route.2, fun e h =>
                    ForbiddenFree.DocFree.at_landing h_corr h_pre hbr hnb
                      (ForbiddenFree.DocFree.back_step h_corr h_ok₀ h_pre hnb h)⟩
              · rename_i h_flow_none
                split at h_ok
                · simp at h_ok
                · split at h_ok
                  · rename_i s_blk h_blk
                    have h := Except.ok.inj h_ok; injection h with h; subst h
                    have := ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ h_blk
                    omega
                  · rename_i h_blk_none
                    split at h_ok
                    · simp at h_ok
                    · rename_i u_adj h_adj
                      cases u_adj
                      split at h_ok
                      · simp at h_ok
                      · rename_i s_cnt h_cnt
                        have h := Except.ok.inj h_ok; injection h with h; subst h
                        have := ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h_cnt
                        omega

/-- `OpenFacts` gives what the stream's route freezes: each side of the park is `FlowRoute` at the
bracket (item 558's routes, read off the preprocess alone). -/
lemma openFactsR_of_openFacts {sp_start : SurfPos} {sc s_prep : ScannerState} {c : Char}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hO : OpenFacts sp_start sc s_prep c) : OpenFactsR (FlowRoute sp_start) sp_start sc s_prep c := by
  obtain ⟨sp_gram, sp_block, sp_base, sp_flow, sp_scan, sp_blockT, ev_c, ev, m, h_stream, h_stack,
    h_flowK, h_pending, h_corr, b, h_closed, h_go, h_side⟩ := hO
  refine ⟨sp_gram, sp_block, sp_base, sp_flow, sp_scan, sp_blockT, ev_c, ev, m, h_stream, h_stack,
    h_flowK, h_pending, h_corr, b, h_closed, h_go, fun h_c sb hsb0 => ?_⟩
  have h_tn : tabNextOk sb.chars = true := by
    obtain ⟨rest, hr⟩ := peek_some_chars s_prep sb c hsb0 (preprocess_some_peek h_pre)
    rw [hr]; rcases h_c with rfl | rfl <;> rfl
  rcases h_side with ⟨park, h_floor, h_next, h_nur⟩ | ⟨rfl, h_col, h_bare_route⟩ |
    ⟨rfl, rfl, h_marker, h_land⟩
  · obtain ⟨sp_prep, hcorr_prep, h_sep_or⟩ :=
      preprocess_some_separate_at_floor m sc sp_scan s_prep c h_floor h_corr h_pre (GStar.nil _)
        (fun _ _ => h_next.gate)
    have h_sep_or := h_sep_or.imp_left (fun h => And.intro (resolve_eps_of_next h_next
      h_corr hcorr_prep (preprocess_some_peek h_pre) h_c h.1) h.2)
    rcases h_sep_or with ⟨h_sep, h_floor_prep⟩ | ⟨sp_mid, h_ssl, h_col, h_ur, _⟩
    · have hsb : sb = sp_prep := ScannerSurfCorr_unique hsb0 hcorr_prep
      subst hsb
      exact ⟨flow_route_park park h_sep h_corr h_pre hcorr_prep h_tn, h_floor_prep⟩
    · exact absurd h_ur (h_nur _ _ hcorr_prep h_ssl h_col)
  · obtain ⟨sp_prep, h_sep, hcorr_prep⟩ :=
      preprocess_some_separate_lines_0 sc sp_scan s_prep c h_corr h_col h_pre
    have hsb : sb = sp_prep := ScannerSurfCorr_unique hsb0 hcorr_prep
    subst hsb
    exact ⟨fun sp_tok evs hT sp_mid h_ssl h_ff => h_bare_route sp_mid evs
      (.flowInBlock 0 .blockIn sp_scan sb sp_tok sp_mid evs h_sep (.of_next h_tn) (.content _ _ _ _ _ hT) h_ssl)
      (docFree_of_landing h_corr h_pre hcorr_prep h_ff),
      Nat.zero_le _⟩
  · obtain ⟨sp_land, h_ssl_m, h_sep⟩ := h_land sb hsb0
    exact ⟨fun sp_tok evs hT sp_mid h_ssl h_ff => by
      simpa using TLYamlStream.suffixRoute h_closed h_marker h_ssl_m sp_mid evs
        (.flowInBlock 0 .blockIn sp_land sb sp_tok sp_mid evs h_sep (.of_next h_tn) (.content _ _ _ _ _ hT) h_ssl)
        (free_of_landing h_corr h_pre hsb0 (sslComments_suffix h_ssl_m)
          (sepLines_shape h_sep) h_ff),
      Nat.zero_le _⟩

end FlowFold

/-- Every token of the trailing property run (newest first) starts right of column `i`. -/
@[expose] def PropsRight (i : Int) : List (Positioned YamlToken) → Prop
  | [] => True
  | t :: ts => match t.val with
    | .anchor _ | .tag _ _ => i < t.pos.col ∧ PropsRight i ts
    | _ => True

/-- **The bracket stands behind a park's token, right of the open indentation** (item 558, review):
the scanner's last token is one a `ContentPark` is read off (`---`, `-`, `?`, `:`, an anchor, a tag),
and neither the bracket nor a property before it stands at a sibling's column (`k:⏎[a]: b`,
`k:⏎&x [a]: b`).  Projections of the two states. -/
@[expose] def OpenParked (sc s_prep : ScannerState) : Prop :=
  sc.currentIndent < s_prep.col ∧ PropsRight sc.currentIndent sc.tokens.toList.reverse ∧
  match sc.tokens.back? with
  | some t => (match t.val with
    | .documentStart | .blockEntry | .key | .value | .anchor _ | .tag _ _ => True
    | _ => False)
  | none => False

/-- **The base open off the depth-0 state** (item 566): `open_facts_of_depth0` into `flow_open_step`.
`FlowInv` wherever the producer gives `OpenFacts`; the other sides only where it does not. -/
lemma flow_open_of_depth0 {sp_start : SurfPos} {sc s' : ScannerState}
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (hD : Depth0 sp_start sc)
    (h_c : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → c = '[' ∨ c = '{') :
    FlowInv sp_start s' ∨ OpenResidue sc ∨ OpenFinished sp_start sc ∨
      ∃ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) ∧ OpenUnderRun sp_start sc s_prep c := by
  by_cases hO : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → OpenFacts sp_start sc s_prep c
  · exact .inl (flow_open_step sp_start sc s' h_ok h0 h1 fun s_prep c h_pre => openFactsR_of_openFacts h_pre (hO s_prep c h_pre))
  · obtain ⟨s_prep, hO⟩ := Classical.not_forall.mp hO
    obtain ⟨c, hO⟩ := Classical.not_forall.mp hO
    obtain ⟨h_pre, hO⟩ := Classical.not_imp.mp hO
    rcases (open_facts_of_depth0 hD h0 h_pre (h_c _ _ h_pre)).resolve_left hO with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨s_prep, c, h_pre, h⟩))

/-- **What a depth-0 `[` / `{` owes beside the depth-0 state** (item 567): the premise of
`flow_open_of_depth0` at one preprocess — the character is a bracket.  The landing behind `...` is
paid (item 568, `docEnd_landing`); the under-run is not excluded but a side (item 570, `OpenUnderRun`);
the bracket itself is the step's (item 573, `open_step_bracket`). -/
@[expose] def OpenLanding (c : Char) : Prop := c = '[' ∨ c = '{'

/-- The step read a document marker at the preprocessed cursor: `---` (`scanDocumentStart`) or `...`
(`scanDocumentEnd`).  The T side of such a step at depth 0 is the fold's (`marker_of_depth0`). -/
@[expose] def MarkerStep (s_prep s' : ScannerState) : Prop :=
  (atDocumentStart s_prep = true ∧ s' = scanDocumentStart s_prep) ∨
    (atDocumentEnd s_prep = true ∧ scanDocumentEnd s_prep = .ok s')

/-- A flow dispatch that takes its character at depth 0 read `[` or `{`: `]`, `}` and `,` are refused there. -/
lemma flow_dispatch_bracket {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) (h0 : s.flowLevel = 0) :
    c = '[' ∨ c = '{' := by
  by_cases hb : c = '['
  · exact .inl hb
  by_cases hc : c = '{'
  · exact .inr hc
  exfalso
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  simp only [bind, pure, Pure.pure, Except.pure, Except.bind, beq_iff_eq, hb, hc, h0, ite_false, ite_true] at h
  repeat (any_goals (split at h))
  all_goals simp_all

/-- **The step that opens a flow collection at depth 0** (item 573): no directive run is pending
(`[209]`'s check stands before the flow dispatch) and the character is a bracket. -/
lemma open_step_bracket {sc s' : ScannerState} (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel) :
    sc.directivesPresent = false ∧
      ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → OpenLanding c := by
  unfold scanNextToken at h_ok
  simp only [bind, Except.bind, pure, Except.pure] at h_ok
  split at h_ok <;> (try (simp at h_ok; done))
  split at h_ok <;> (try (simp at h_ok; done))
  rename_i s c h_pre
  have h_fl := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre
  have h_dp := L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ h_pre
  split at h_ok <;> (try (simp at h_ok; done))
  split at h_ok <;> (try (simp at h_ok; done))
  split at h_ok <;> (try (simp at h_ok; done))
  rename_i o h_struct
  split at h_ok
  · simp only [Except.ok.injEq, Option.some.injEq] at h_ok
    have := L4YAML.Proofs.ScannerCorrectness.dispatchStructural_preserves_flowLevel _ _ _ h_struct
    subst h_ok; omega
  split at h_ok <;> (try (simp at h_ok; done))
  rename_i u h_dir
  have h_dp' : s.directivesPresent = false := by
    unfold scanNextToken_checkNoPendingDirectives at h_dir
    split at h_dir
    · simp at h_dir
    · rename_i hn; simpa using hn
  split at h_ok <;> (try (simp at h_ok; done))
  split at h_ok <;> (try (simp at h_ok; done))
  rename_i o2 h_flow
  refine ⟨by rw [← h_dp]; exact h_dp', fun s_prep c' h_pre' => ?_⟩
  rw [h_pre] at h_pre'
  simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h_pre'
  obtain ⟨-, rfl⟩ := h_pre'
  split at h_ok
  · simp only [Except.ok.injEq, Option.some.injEq] at h_ok
    subst h_ok
    refine flow_dispatch_bracket h_flow ?_
    split <;> simp_all
  exfalso
  split at h_ok <;> (try (simp at h_ok; done))
  rename_i o3 h_blk
  split at h_ok
  · simp only [Except.ok.injEq, Option.some.injEq] at h_ok
    have := L4YAML.Proofs.ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ h_blk
    subst h_ok
    have : (if s.allowDirectives = true then { s with allowDirectives := false, documentEverStarted := true } else s).flowLevel = s.flowLevel := by
      split <;> rfl
    omega
  split at h_ok <;> (try (simp at h_ok; done))
  split at h_ok <;> (try (simp at h_ok; done))
  rename_i s'' h_cont
  simp only [Except.ok.injEq, Option.some.injEq] at h_ok
  have := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h_cont
  subst h_ok
  have : (if s.allowDirectives = true then { s with allowDirectives := false, documentEverStarted := true } else s).flowLevel = s.flowLevel := by
    split <;> rfl
  omega

/-- A closed directive run leaves no handle pending: `goOut` empties its pending list at each `---`. -/
lemma goOut_pending_of_dirRun : ∀ (l : List (Positioned YamlToken)) (o : Bool) (p : List String),
    (o = false → p = []) → L4YAML.Proofs.DirectiveRuns.dirRun o (l.map Positioned.val) = some false →
    (goOut l p).2 = []
  | [], o, p, hp, h => by
    simp only [List.map_nil, L4YAML.Proofs.DirectiveRuns.dirRun_nil, Option.some.injEq] at h
    simpa [goOut] using hp h
  | t :: ts, o, p, hp, h => by
    obtain ⟨pos, v, e⟩ := t
    simp only [List.map_cons, L4YAML.Proofs.DirectiveRuns.dirRun, List.foldl_cons] at h
    cases v <;> cases o <;>
      simp only [L4YAML.Proofs.DirectiveRuns.dirStep, L4YAML.Proofs.DirectiveRuns.foldl_dirStep_none,
        reduceCtorEq] at h <;>
      simp only [goOut] <;>
      first
        | exact goOut_pending_of_dirRun ts _ _ (by simp_all) h
        | (split <;> exact goOut_pending_of_dirRun ts _ _ (by simp_all) h)

/-- **No residue at a depth-0 open** (item 573), from the directive-run invariant. -/
lemma open_no_residue {sc s' : ScannerState} (hI : L4YAML.Proofs.DirectiveRuns.DirInv sc)
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel) :
    ¬ OpenResidue sc := by
  have h_dp := (open_step_bracket h_ok h0 h1).1
  rintro (h | h)
  · simp [h_dp] at h
  · exact h (goOut_pending_of_dirRun _ false [] (fun _ => rfl) (hI.closed h_dp))

/-- **The `%` step off the fold's depth-0 state**: `scanDirective` takes the flag up, which only the
seed, a `...` and an open run have (the other parks carry `h_nodir`); the landing is the park's `[79]`. -/
lemma directive_of_depth0 {sp_start : SurfPos} {sc s_prep s' : ScannerState}
    (hD : Depth0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, '%'))) (h_col : s_prep.col = 0)
    (hok : scanDirective s_prep = .ok s') : TDepth0 sp_start s' := by
  obtain ⟨⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, -⟩,
    ⟨bS, sp_gram, sp_block, sp_flow, sp_scan', -, -, h_pending, -, h_corr', -⟩, hB⟩ := hD
  obtain rfl := ScannerSurfCorr_unique h_corr' h_corr
  have h_le := L4YAML.Proofs.StreamAccum.preprocess_currentIndent_le h_pre hB.mono hB.base
  have hA : sc.allowDirectives = true :=
    (L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives sc s_prep _ h_pre).symm.trans
      (L4YAML.Proofs.ScannerAllowDirectives.scanDirective_allowDirectives hok)
  have hnf : sc.inFlow = false := by unfold ScannerState.inFlow; rw [h0]; rfl
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk, -⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_landing sc sp_scan' s_prep '%' h_corr h_pre (GStar.nil _)
      (fun _ => h_pending.nil_gate_of_allowDirectives hnf h_corr hA)
  have hpeek := L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre
  obtain rfl : sp_p = sp_ws := by
    cases h_pk with
    | inl h => exact h
    | inr h => rw [hpeek] at h; cases h
  have hcol : sp_p.col = 0 := by rw [h_corr_p.col_eq]; exact h_col
  have h_ssl : SSLComments sp_scan' sp_p := by
    rcases h_disj with ⟨h_ssl, -, -⟩ | ⟨rfl, hne, -⟩
    · obtain rfl := L4YAML.Proofs.StreamAccum.gstar_sswhite_nil_of_col0 h_ws hcol; exact h_ssl
    · obtain rfl := L4YAML.Proofs.StreamAccum.gstar_sswhite_nil_of_col0 h_ws hcol; exact absurd hcol hne
  have hS' : TSLYamlStream sp_start s_prep sp_blockT ev_c ev p :=
    ⟨hS.stream, (preprocess_goOut h_pre).trans hS.events⟩
  have h_park : sc.currentIndent < 0 ∧
      ∃ sp_run ev_r p_r, TPendingNode.DirectivePark sp_start s_prep sp_p sp_run ev_r p_r := by
    cases hP with
    | noPending _ _ h_c0 h_nodoc h_nil _ _ h_top =>
      subst h_nil; exact ⟨h_top, _, _, _, .seed _ hS' h_c0 h_nodoc h_ssl⟩
    | pendingDocEnd _ _ _ h_marker _ _ _ _ h_top => exact ⟨h_top, _, _, _, .docEnd _ _ _ hS' h_marker h_ssl⟩
    | pendingDirective _ _ _ _ h_ready h_acc h_top =>
      exact ⟨h_top, _, _, _, .run _ _ _ _ hS' h_ready
        (by rw [L4YAML.Proofs.ScanStrictCoupling.preprocess_some_seenYamlDirective h_pre]; exact h_acc) h_ssl⟩
    | pendingDocStart _ _ _ _ _ _ _ hd _ => rw [hd] at hA; cases hA
    | pendingContent _ _ _ _ _ _ _ _ _ hd => rw [hd] at hA; cases hA
    | pendingProps _ _ _ _ _ _ _ _ _ _ _ _ _ hd => rw [hd] at hA; cases hA
    | pendingBlock _ _ _ _ _ _ _ _ hd => rw [hd] at hA; cases hA
    | pendingMapValue _ _ _ _ _ _ _ _ hd => rw [hd] at hA; cases hA
    | pendingKey _ _ _ _ _ _ _ _ hd => rw [hd] at hA; cases hA
    | pendingBlockContent _ _ _ _ _ _ _ _ _ _ _ hd => rw [hd] at hA; cases hA
  obtain ⟨h_top, sp_run, ev_r, p_r, h_park⟩ := h_park
  obtain ⟨sp', hc', hS'', hP''⟩ := TPendingNode.directive_step_park h_park h_corr_p hpeek hok
    (Int.lt_of_le_of_lt h_le h_top)
  exact ⟨true, _, sp', _, _, _, hS'', hP'', hc',
    fun _ => L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hok⟩

/-- The scanner's own dangling check passed at a step (`scanNextToken` runs it behind the preprocess). -/
lemma dangling_check_of_step {sc s_prep s' : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s'))
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    scanNextToken_checkDanglingNode sc s_prep = .ok () := by
  unfold scanNextToken at h_ok
  simp only [bind, Except.bind, pure, Except.pure, h_pre] at h_ok
  cases h : scanNextToken_checkDanglingNode sc s_prep with
  | ok u => rfl
  | error e => rw [h] at h_ok; cases h_ok

/-- **The park's guard, paid at a step** (item 702): a landing that re-arms `simpleKeyAllowed` has
passed §9.2's check, so no dangling run stands at the park. -/
lemma dangling_none_of_step {sc s_prep s' : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s'))
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    s_prep.simpleKeyAllowed = true → ParkClear sc := fun h_ska => by
  refine ⟨L4YAML.Proofs.StreamAccum.dangling_none_of_check (dangling_check_of_step h_ok h_pre) h_ska, ?_⟩
  have hd := dangling_check_of_step h_ok h_pre
  unfold scanNextToken at h_ok
  simp only [bind, Except.bind, pure, Except.pure, h_pre, hd] at h_ok
  cases hf : scanNextToken_checkFlowValueIndent sc s_prep with
  | error e => rw [hf] at h_ok; cases h_ok
  | ok u =>
    unfold scanNextToken_checkFlowValueIndent at hf
    rw [ite_eq_left h_ska] at hf
    cases h : underIndentedFlowValuePos? sc with
    | none => rfl
    | some p => rw [h] at hf; cases hf

/-- A landing at column 0 re-arms `simpleKeyAllowed`: across a break, or the park's own flag. -/
lemma landing_ska_col0 {sc s_prep : ScannerState} {c : Char} {sp_scan sp_p : SurfPos}
    (h_corr : ScannerSurfCorr sc sp_scan)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_corr_p : ScannerSurfCorr s_prep sp_p) (hcol : sp_p.col = 0) (h_noflow : s_prep.inFlow = false)
    (h_park : sc.simpleKeyAllowed = true ∨ 0 < sp_scan.col) : s_prep.simpleKeyAllowed = true := by
  obtain ⟨sp_mid, sp_ws, sp_p', h_disj, h_ws, -, h_corr_p', h_pk, -⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol sc sp_scan s_prep c h_corr h_pre
  obtain rfl := ScannerSurfCorr_unique h_corr_p' h_corr_p
  obtain rfl : sp_p' = sp_ws :=
    h_pk.resolve_right (by rw [L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre]; simp)
  rcases h_disj with ⟨-, -, -, h_larm⟩ | ⟨rfl, -⟩
  · exact L4YAML.Proofs.StreamAccum.landing_or_park_ska h_noflow h_larm h_park h_pre
  · obtain rfl := L4YAML.Proofs.StreamAccum.gstar_sswhite_nil_of_col0 h_ws hcol
    exact L4YAML.Proofs.StreamAccum.preprocess_simpleKeyAllowed_mono (h_park.resolve_right (by omega)) h_pre

/-- Where directives are allowed the park is the seed or a `...`: `simpleKeyAllowed` is up. -/
lemma TPendingNodeF.ska_of_allowDirectives {P : SurfPos → List Event → Prop} {sp_start sp_block sp_scan : SurfPos}
    {sc : ScannerState} {ev_c ev_o : List Event} {p : List String}
    (hP : TPendingNodeF P sp_start sc false sp_block sp_scan ev_c ev_o p)
    (hA : sc.allowDirectives = true) : sc.simpleKeyAllowed = true := by
  cases hP with
  | noPending _ _ _ _ _ _ h_key => exact h_key
  | pendingDocEnd _ _ _ _ _ _ _ h_key => exact h_key
  | pendingDocStart _ _ _ _ _ _ _ hd _ => rw [hd] at hA; cases hA
  | pendingContent _ _ _ _ _ _ _ _ _ hd => rw [hd] at hA; cases hA
  | pendingProps _ _ _ _ _ _ _ _ _ _ _ _ _ hd => rw [hd] at hA; cases hA
  | pendingBlock _ _ _ _ _ _ _ _ hd => rw [hd] at hA; cases hA
  | pendingMapValue _ _ _ _ _ _ _ _ hd => rw [hd] at hA; cases hA
  | pendingKey _ _ _ _ _ _ _ _ hd => rw [hd] at hA; cases hA
  | pendingBlockContent _ _ _ _ _ _ _ _ _ _ _ hd => rw [hd] at hA; cases hA

/-- The close over a landing: whatever white run the park holds, `[79]` from it to the landing closes
the open events into the stream (the content parks spend their run and gate, the others their follower). -/
lemma TPendingNode.close_landing {sp_start sp_block sp_scan sp_mid : SurfPos} {sc : ScannerState}
    {ev_c ev_o : List Event} {p : List String}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev_o p)
    (hP : TPendingNode sp_start sc false sp_block sp_scan ev_c ev_o p)
    (h_corr : ScannerSurfCorr sc sp_scan) (h_dn : ParkClear sc)
    (h_land : ∀ sp_g, GStar SSWhite sp_g sp_scan →
      (sp_g = sp_scan → sc.col ≠ 0 → ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk sc ∧ sc.peek? = some '#')) → SSLComments sp_g sp_mid) :
    p = [] ∧ TDocStream sp_start sc sp_mid (ev_c ++ ev_o) := by
  have hc := fun h => TPendingNode.close_with_ssl (sp_mid := sp_mid) hS hP h_dn h
  cases hP with
  | noPending _ _ h_col =>
    exact ⟨rfl, hc (h_land _ (GStar.nil _) fun _ hne => absurd (h_corr.col_eq ▸ h_col) hne)⟩
  | pendingDocEnd _ _ _ _ _ h_next => exact ⟨rfl, hc (h_land _ (GStar.nil _) fun _ _ => h_next.gate)⟩
  | pendingDocStart _ _ _ _ _ _ h_next => exact ⟨rfl, hc (h_land _ (GStar.nil _) fun _ _ => h_next.gate)⟩
  | pendingContent _ _ _ _ _ h_closable h_run h_gate => exact ⟨rfl, h_closable h_dn _ (h_land _ h_run h_gate)⟩
  | pendingProps _ _ _ _ _ _ _ _ _ _ _ _ h_next =>
    exact ⟨rfl, hc (h_land _ (GStar.nil _) fun _ _ => h_next.gate)⟩
  | pendingBlock _ _ _ _ _ _ _ h_next => exact ⟨rfl, hc (h_land _ (GStar.nil _) fun _ _ => h_next.gate)⟩
  | pendingMapValue _ _ _ _ _ _ _ h_next => exact ⟨rfl, hc (h_land _ (GStar.nil _) fun _ _ => h_next.gate)⟩
  | pendingKey _ _ _ _ _ _ _ h_next => exact ⟨rfl, hc (h_land _ (GStar.nil _) fun _ _ => h_next.gate)⟩
  | pendingBlockContent _ _ _ _ _ _ h_closable _ h_run h_gate =>
    exact ⟨rfl, h_closable h_dn _ (h_land _ h_run h_gate)⟩

/-- **The `---` / `...` step off a park that holds no directive run**: the park closes over the
landing, then the marker is read at the line start. -/
lemma marker_of_park {sp_start sp_blockT sp_scan' : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    {ev_c ev : List Event} {p : List String}
    (hS : TSLYamlStream sp_start sc sp_blockT ev_c ev p)
    (hP : TPendingNode sp_start sc false sp_blockT sp_scan' ev_c ev p)
    (h_corr : ScannerSurfCorr sc sp_scan') (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_m : MarkerStep s_prep s') (h_base : IndentStackBase.SentinelBase sc)
    (h_park : sc.simpleKeyAllowed = true ∨ 0 < sp_scan'.col)
    (h_nd : s_prep.simpleKeyAllowed = true → ParkClear sc) : TDepth0 sp_start s' := by
  have hpeek := L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre
  obtain ⟨sp_p, h_corr_p⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan' h_corr s_prep c h_pre
  have hcol : sp_p.col = 0 := by
    rcases h_m with ⟨h, -⟩ | ⟨h, -⟩
    · exact (atDocumentStart_chars s_prep sp_p h_corr_p h).choose_spec.2
    · exact (atDocumentEnd_chars s_prep sp_p h_corr_p h).choose_spec.2
  have h_dn : ParkClear sc := h_nd (landing_ska_col0 h_corr h_pre h_corr_p hcol
    (by unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl)
    h_park)
  have h_land : ∀ sp_g, GStar SSWhite sp_g sp_scan' →
      (sp_g = sp_scan' → sc.col ≠ 0 → ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk sc ∧ sc.peek? = some '#')) → SSLComments sp_g sp_p := by
    intro sp_g h_run h_gate
    obtain ⟨sp_mid, sp_ws, sp_p', h_disj, h_ws, -, h_corr_p', h_pk, -⟩ :=
      L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_landing sc sp_scan' s_prep c h_corr h_pre h_run h_gate
    obtain rfl := ScannerSurfCorr_unique h_corr_p' h_corr_p
    obtain rfl : sp_p' = sp_ws := by
      cases h_pk with
      | inl h => exact h
      | inr h => rw [hpeek] at h; cases h
    obtain rfl := L4YAML.Proofs.StreamAccum.gstar_sswhite_nil_of_col0 h_ws hcol
    rcases h_disj with ⟨h_ssl, -, -⟩ | ⟨rfl, hne, -⟩
    · exact h_ssl
    · exact absurd hcol hne
  have h_ev : goOut s_prep.tokens.toList [] = (ev_c ++ ev, p) := (preprocess_goOut h_pre).trans hS.events
  have h_nic := L4YAML.Proofs.StreamAccum.preprocess_nic_false_of_noflow _ _ _ h_pre
    (by unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl)
  -- the marker off a closed stream at the landing
  have fin : ∀ ev', p = [] → TLYamlStream sp_start sp_p ev' → ev' = ev_c ++ ev → TDepth0 sp_start s' := by
    rintro ev' rfl h_str rfl
    have hS0 : TSLYamlStream sp_start s_prep sp_p (ev_c ++ ev) [] [] := ⟨h_str, by simpa using h_ev⟩
    rcases h_m with ⟨h_at, rfl⟩ | ⟨h_at, hok⟩
    · obtain ⟨rest, hchars, -⟩ := atDocumentStart_chars s_prep sp_p h_corr_p h_at
      obtain ⟨sp1, hde, hcorr1, -⟩ := hS0.docStart sp_p h_corr_p rest hchars hcol
      obtain ⟨sp', hc', hS', hP'⟩ := TPendingNode.docStart_step_noPending hS0 hcol
        (L4YAML.Proofs.StreamAccum.sslComments_refl_of_col0 hcol) h_corr_p rest hchars hcol
        (L4YAML.Proofs.PreprocessIndentStable.IndentFloor.zero
          (L4YAML.Proofs.StreamAccum.scanDocumentStart_park_facts s_prep sp_p h_corr_p rest hchars hcol h_nic).1)
        (L4YAML.Proofs.StreamAccum.nextIsSep_after_marker3 h_corr_p hchars hcorr1
          (L4YAML.Proofs.StreamAccum.SCDirectivesEnd_chars hde hchars)
          (L4YAML.Proofs.StreamAccum.atDocumentStart_follower h_at)) h_nic
        (IndentStackBase.preprocess_base h_pre h_base)
      exact ⟨false, _, sp', _, _, _, hS', hP', hc', nofun⟩
    · obtain ⟨rest, hchars, -⟩ := atDocumentEnd_chars s_prep sp_p h_corr_p h_at
      obtain ⟨sp', hc', hS', hP'⟩ := TPendingNode.docEnd_step hS0 hcol
        (L4YAML.Proofs.StreamAccum.sslComments_refl_of_col0 hcol) h_corr_p rest hchars hcol
        (L4YAML.Proofs.StreamAccum.atDocumentEnd_follower h_at) hok
        (IndentStackBase.preprocess_base h_pre h_base)
      exact ⟨false, _, sp', _, _, _, hS', hP', hc', nofun⟩
  obtain ⟨hp, h_str⟩ := TPendingNode.close_landing hS hP h_corr h_dn h_land
  exact fin _ hp (h_str (ForbiddenFree.DocFree.of_preprocess h_corr h_pre h_corr_p (Nat.le_refl _))) rfl

/-- **The `---` / `...` step off the fold's depth-0 state**: the park closes over the landing (a
directive run flushes at `---` and refuses `...`), then the marker is read at the line start. -/
lemma marker_of_depth0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hD : Depth0 sp_start sc) (hI : L4YAML.Proofs.DirectiveRuns.DirInv sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_m : MarkerStep s_prep s')
    (h_nd : s_prep.simpleKeyAllowed = true → ParkClear sc) : TDepth0 sp_start s' := by
  obtain ⟨⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, h_bdp⟩,
    ⟨bS, sp_gram, sp_block, sp_flow, sp_scan', -, -, h_pending, h_bS, h_corr', -⟩, hB⟩ := hD
  obtain rfl := ScannerSurfCorr_unique h_corr' h_corr
  have hnf : sc.inFlow = false := by unfold ScannerState.inFlow; rw [h0]; rfl
  have hpeek := L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre
  obtain ⟨sp_p, h_corr_p⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan' h_corr s_prep c h_pre
  have hcol : sp_p.col = 0 := by
    rcases h_m with ⟨h, -⟩ | ⟨h, -⟩
    · exact (atDocumentStart_chars s_prep sp_p h_corr_p h).choose_spec.2
    · exact (atDocumentEnd_chars s_prep sp_p h_corr_p h).choose_spec.2
  have h_land : ∀ sp_g, GStar SSWhite sp_g sp_scan' →
      (sp_g = sp_scan' → sc.col ≠ 0 → ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk sc ∧ sc.peek? = some '#')) → SSLComments sp_g sp_p := by
    intro sp_g h_run h_gate
    obtain ⟨sp_mid, sp_ws, sp_p', h_disj, h_ws, -, h_corr_p', h_pk, -⟩ :=
      L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_landing sc sp_scan' s_prep c h_corr h_pre h_run h_gate
    obtain rfl := ScannerSurfCorr_unique h_corr_p' h_corr_p
    obtain rfl : sp_p' = sp_ws := by
      cases h_pk with
      | inl h => exact h
      | inr h => rw [hpeek] at h; cases h
    obtain rfl := L4YAML.Proofs.StreamAccum.gstar_sswhite_nil_of_col0 h_ws hcol
    rcases h_disj with ⟨h_ssl, -, -⟩ | ⟨rfl, hne, -⟩
    · exact h_ssl
    · exact absurd hcol hne
  have h_ev : goOut s_prep.tokens.toList [] = (ev_c ++ ev, p) := (preprocess_goOut h_pre).trans hS.events
  have h_dp := L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ h_pre
  have h_nic := L4YAML.Proofs.StreamAccum.preprocess_nic_false_of_noflow _ _ _ h_pre
    (by unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl)
  cases bT with
  | false =>
    refine marker_of_park hS hP h_corr h0 h_pre h_m hB.base ?_ h_nd
    cases bS with
    | false => exact L4YAML.Proofs.StreamAccum.PendingNodeF.arm_or_col hnf h_pending
    | true => exact .inl (hP.ska_of_allowDirectives (hI.dpAD (h_bS rfl)))
  | true =>
    have hdp : sc.directivesPresent = true := h_bdp rfl
    cases hP with
    | pendingDirective _ _ _ _ h_ready h_acc =>
      have h_ssl := h_land _ (GStar.nil _)
        (fun _ => h_pending.nil_gate_of_allowDirectives hnf h_corr (hI.dpAD hdp))
      rcases h_m with ⟨h_at, rfl⟩ | ⟨-, hok⟩
      · obtain ⟨rest, hchars, -⟩ := atDocumentStart_chars s_prep sp_p h_corr_p h_at
        have hS0 : TSLYamlStream sp_start s_prep sp_blockT ev_c [] p := ⟨hS.stream, h_ev⟩
        obtain ⟨sp1, hde, hcorr1, -⟩ := hS0.docStart sp_p h_corr_p rest hchars hcol
        obtain ⟨sp', hc', hS', hP'⟩ := TPendingNode.docStart_step_run hS0 h_ready (fun m hm => (h_acc m hm).run) h_ssl h_corr_p rest hchars hcol
          (L4YAML.Proofs.PreprocessIndentStable.IndentFloor.zero
            (L4YAML.Proofs.StreamAccum.scanDocumentStart_park_facts s_prep sp_p h_corr_p rest hchars hcol h_nic).1)
          (L4YAML.Proofs.StreamAccum.nextIsSep_after_marker3 h_corr_p hchars hcorr1
            (L4YAML.Proofs.StreamAccum.SCDirectivesEnd_chars hde hchars)
            (L4YAML.Proofs.StreamAccum.atDocumentStart_follower h_at)) h_nic
          (IndentStackBase.preprocess_base h_pre hB.base)
        exact ⟨false, _, sp', _, _, _, hS', hP', hc', nofun⟩
      · have := L4YAML.Proofs.ScanStrictCoupling.scanDocumentEnd_ok_directivesPresent hok
        rw [h_dp, hdp] at this; cases this

section ContentFold

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.ContentBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.ScalarProduction L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.Serialization.TraceOf.FlowWalk
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.FlowIndexLift TPendingNode

/-- **The content landing behind `...`**: `scanDocumentEnd` leaves only `[79]` on the marker's line
(`h_line`) and the content dispatcher takes neither a break nor a `#`, so the content stands on a later
line and reads `[70]` at index 0 from that line's start `sp_mid` (column 0).  The content itself may be
indented (`...⏎  a`): `[71]` at index 0 takes the white run up to it. -/
lemma docEnd_landing_content {sc s_prep s_ad s' : ScannerState} {c : Char} {sp_scan sp_prep : SurfPos}
    (h_line : L4YAML.Proofs.LineOpenGuard.LineTailSuffix sp_scan.chars)
    (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc)
    (h_corr : ScannerSurfCorr sc sp_scan) (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_dispatch : scanNextToken_dispatchContent s_ad c = .ok s') (h_corr' : ScannerSurfCorr s_prep sp_prep)
    (h_top : sc.currentIndent < 0) (h_fl : sc.inFlow = false) (h_col0 : 0 < sp_scan.col) :
    ∃ sp_mid, SSLComments sp_scan sp_mid ∧ SSeparateLines 0 sp_mid sp_prep ∧ TopTabOk 0 sp_mid sp_prep := by
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, h_cmt, h_corr_p, h_pk, h_lt⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol sc sp_scan s_prep c h_corr h_pre
  obtain rfl := ScannerSurfCorr_unique h_corr' h_corr_p
  have h_eq : sp_prep = sp_ws := by
    cases h_pk with
    | inl h => exact h
    | inr h => rw [L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre] at h; cases h
  subst h_eq
  rcases h_disj with ⟨h_from, h_col, h_okc, _⟩ | ⟨rfl, _⟩
  · have h_ssl := L4YAML.Proofs.PreprocessProduction.SSLCommentsFrom_at_park h_corr (GStar.nil _)
      (fun _ _ => h_next.gate) h_from h_okc
    exact ⟨sp_mid, h_ssl, .commented 0 sp_mid sp_mid sp_prep (L4YAML.Proofs.StreamAccum.sslComments_refl_of_col0 h_col)
      (SFlowLinePrefix.mk 0 sp_mid sp_mid sp_prep (SIndent.zero sp_mid)
        (ScalarProduction.gstar_sswhite_to_gopt_sep h_ws)),
      L4YAML.Proofs.Serialization.TraceOf.ContentBridge.topTab_landed h_ws h_col (List.suffix_refl _)
        (tabNextOk_of_streamTab h_corr' (L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre)
          (h_lt (Or.inr (fun h => by rw [h] at h_col; omega))).2 h_top h_fl)⟩
  · exact (L4YAML.Proofs.LineOpenGuard.dispatchContent_ok_not_tailSuffix h_dispatch
      (h_line.across_whites h_ws
        (L4YAML.Proofs.LineOpenGuard.head_of_peek h_corr' (L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre))
        (L4YAML.Proofs.LineOpenGuard.dispatchContent_ok_charFacts h_dispatch).1)).elim

/-- **The content step off a park, by the park's floor alone**: `content_step_park` without the
park's column or its slot gate.  Preprocessing lands the content at `s-separate(m)` (the content is
never glued to the park: `NextIsSep`), or it crossed a line and under-runs the floor. -/
lemma content_step_floor {P : SurfPos → List Event → Prop} {m : Nat} {sp_start sp_block sp_scan sp_prep sp_a : SurfPos}
    {sc s_prep s_ad s' : ScannerState} {c : Char} {ev_c ev : List Event}
    (hS : TSLYamlStream sp_start s_ad sp_block ev_c ev [])
    (park : ContentPark P sp_scan c ev_c m ev)
    (h_ad : s_ad = if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep)
    (h_floor : IndentFloor sc m) (h_next : NextIsSep sc)
    (h_ceil : L4YAML.Proofs.PreprocessIndentStable.IndentCeil s_ad m)
    (h_corr : ScannerSurfCorr sc sp_scan)
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep) (hcorr' : ScannerSurfCorr s' sp_a)
    (h_preprocess : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (arm : ContentArm s_ad s' c sp_prep sp_a)
    (h_depth : s_ad.flowLevel = 0)
    (h_dispatch : scanNextToken_dispatchContent s_ad c = .ok s')
    (h_not_doc : s_ad.col = 0 → atDocumentBoundary s_ad = false)
    (h_top : m = 0 → s_ad.currentIndent < 0)
    (h_top_sc : m = 0 → sc.currentIndent < 0) (h_col0 : m = 0 → 0 < sp_scan.col)
    (h_lo : -1 ≤ s_ad.currentIndent) :
    (∃ ev_n, TSLYamlStream sp_start s' sp_block ev_c (ev ++ ev_n) [] ∧
        TPendingNodeF P sp_start s' false sp_block sp_a ev_c (ev ++ ev_n) []) ∨
      ∃ sp_mid, SSLComments sp_scan sp_mid ∧ sp_mid.col = 0 ∧ WhiteRunUnderRun m sp_mid sp_prep := by
  have h_nic : s_ad.needIndentCheck = false := by
    have h_nf : s_prep.inFlow = false := by
      have : s_prep.flowLevel = 0 := by rw [h_ad] at h_depth; split at h_depth <;> exact h_depth
      unfold ScannerState.inFlow; rw [this]; rfl
    have := preprocess_nic_false_of_noflow sc s_prep c h_preprocess h_nf
    rw [h_ad]; split <;> exact this
  have h_tabs : ∀ s, (s = sp_scan ∨ L4YAML.Proofs.Serialization.TraceOf.ContentBridge.LastNonWhite s sp_scan) → TopTabOk m s sp_prep :=
    fun s hs hm => by
      subst hm
      have h_fl0 : sc.inFlow = false := by
        have h1 : s_prep.flowLevel = 0 := by rw [h_ad] at h_depth; split at h_depth <;> exact h_depth
        rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_preprocess] at h1
        unfold ScannerState.inFlow; rw [h1]; rfl
      exact topTab_of_preprocess h_corr hcorr_prep h_preprocess (h_top_sc rfl) h_fl0
        (fun h => absurd h (by have := (h_col0) rfl; omega)) (hs.imp id (fun h => ⟨(h_col0) rfl, h⟩)) rfl
  have hcorr_ad : ScannerSurfCorr s_ad sp_prep := by
    rw [h_ad]; exact corr_of_allowDirectives_update hcorr_prep
  have hpeek : s_ad.peek? = some c := by
    rw [h_ad]
    have := preprocess_some_peek h_preprocess
    split <;> exact this
  have h_nd : s_ad.allowDirectives = false := by
    rw [h_ad]; exact allowDirectives_update_false _
  obtain ⟨sp_prep', hc', h_or⟩ := preprocess_some_separate_at_floor m sc sp_scan s_prep c h_floor h_corr
    h_preprocess (GStar.nil _) (fun _ _ => h_next.gate)
  obtain rfl := ScannerSurfCorr_unique hc' hcorr_prep
  rcases h_or with ⟨h_sep | ⟨h_eq, -, h_pos⟩, h_fl⟩ | ⟨sp_mid, h_ssl, h_col, h_ur, -⟩
  · refine Or.inl ?_
    have h_sep : SSeparate m .flowOut sp_scan sp_prep' := by unfold SSeparate; exact h_sep
    have h_fl : m ≤ minContentIndentOf s_ad := by
      rw [minContentIndentOf_congr (t := s_prep) (by rw [h_ad]; split <;> rfl)]; exact h_fl
    cases park with
    | block n _ h_close =>
      exact content_step_block hS h_close h_sep arm hcorr_ad hcorr' hpeek h_depth h_dispatch
        h_not_doc h_fl h_ceil h_nic h_nd h_lo
    | mapValue n _ h_close =>
      exact content_step_mapValue hS h_close h_sep arm hcorr_ad hcorr' hpeek h_depth h_dispatch
        h_not_doc h_fl h_ceil h_nic h_nd h_lo
    | props _ sp_node sp_p ev_o ev_p h_sepP h_props h_route h_value h_tabP =>
      exact ⟨[], by
        simpa using content_step_props hS h_sepP h_props h_route h_sep arm hcorr_ad hcorr' hpeek
          h_depth h_dispatch h_not_doc h_fl h_ceil h_value h_nd h_tabP (h_tabs _ (.inl rfl))
            (h_tabs _ (.inr (L4YAML.Proofs.Serialization.TraceOf.ContentBridge.lastNonWhite_pre (L4YAML.Proofs.SurfaceSpan.sSeparate_suffix h_sepP)
              (L4YAML.Proofs.Serialization.TraceOf.ContentBridge.props_last h_props)))) h_lo⟩
    | docStart ed h_doc_route =>
      have h0 : SSeparateLines 0 sp_scan sp_prep' := by unfold SSeparate at h_sep; exact h_sep
      simpa using content_step_docStart hS h_doc_route h0 arm hcorr_ad hcorr' hpeek h_depth h_dispatch h_nic
        h_not_doc h_nd (h_top rfl) (h_tabs _ (.inl rfl)) h_lo
  · have := h_next.eps_col0 h_corr hcorr_ad hpeek
      (by rw [h_ad]; split <;> exact L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ s_prep _ h_preprocess)
      h_dispatch h_eq.symm
    omega
  · exact Or.inr ⟨sp_mid, h_ssl, h_col, h_ur⟩

/-- The step dispatched content at the preprocessed cursor: no directive run is pending (`[209]`'s
check stands before the dispatch), the cursor is not at a document marker, and the content dispatcher
took the character. -/
@[expose] def ContentStep (s_prep s' : ScannerState) (c : Char) : Prop :=
  s_prep.directivesPresent = false ∧
    ((if s_prep.allowDirectives then { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep).col = 0 →
      atDocumentBoundary (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = false) ∧
    scanNextToken_dispatchContent (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) c = .ok s'

/-- A content step does not start at a `:⇥`: its `:` heads a plain scalar. -/
lemma ContentStep.laterColonOk {s_prep s' : ScannerState} {c : Char} {sp : SurfPos}
    (h : ContentStep s_prep s' c) (hcorr : ScannerSurfCorr s_prep sp) (h_pk : s_prep.peek? = some c) :
    LaterColonOk sp := by
  by_cases hc : c = ':'
  · subst hc
    have h1 := L4YAML.Proofs.PreprocessIndentStable.dispatchContent_colon_peekAt h.2.2
    have h2 : s_prep.peekAt? 1 ≠ some '\t' := by
      split at h1 <;> exact h1
    rw [L4YAML.Proofs.CouplingBridge.peekAt_of_corr hcorr 1] at h2
    unfold LaterColonOk
    intro ht
    rcases sp with ⟨_ | ⟨a, _ | ⟨b, r⟩⟩, _⟩ <;> simp at ht
    exact h2 (by simp [ht.2])
  · exact LaterColonOk.of_peek hcorr h_pk hc

/-- A content step's landing is no document marker. -/
lemma ContentStep.not_boundary {s_prep s' : ScannerState} {c : Char} (h : ContentStep s_prep s' c) :
    s_prep.col = 0 → atDocumentBoundary s_prep = false := by
  intro hcol
  have h1 := h.2.1 (by split <;> exact hcol)
  have h2 : atDocumentBoundary (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) =
      atDocumentBoundary s_prep := by
    split
    · unfold atDocumentBoundary atDocumentStart atDocumentEnd ScannerState.peekAt?; rfl
    · rfl
  rw [← h2]; exact h1

/-- **A property run the next property under-runs** (item 723): the landing crossed a line and
stands left of the run's floor.  A side to refute off the scanner's state (`PropUnderRun.landing`). -/
@[expose] def PropUnderRun (sc s_prep : ScannerState) : Prop :=
  ∃ n sp_scan sp_prep sp_mid, IndentFloor sc n ∧ ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_prep ∧
    SSLComments sp_scan sp_mid ∧ sp_mid.col = 0 ∧ WhiteRunUnderRun n sp_mid sp_prep

/-- **What the fold's depth-0 state does not give a content step**: a finished node behind the
content (`k: v⏎j: w`'s `j`: the frames), a landing that under-runs the park's floor (`a:⏎b: c`'s `b`:
the frames again), or, behind a property run (`PropLast`, item 720), what `[96]` does not take (item
723): an alias, a third property, a property of the kind the run holds, a property at or left of the
top level or under the run's floor.  All of the last on the scanner's tokens and cursor. -/
@[expose] def ContentResidue (sp_start : SurfPos) (sc s_prep : ScannerState) (c : Char) : Prop :=
  OpenFinished sp_start sc ∨ OpenUnderRun sp_start sc s_prep c ∨
    ((c = '&' ∨ c = '!' ∨ c = '*') ∧ PropLast sc ∧
      (c = '*' ∨ PropFull sc ∨ (c = '&' ∧ AnchorLast sc) ∨ (c = '!' ∧ TagLast sc) ∨
        (s_prep.col : Int) ≤ s_prep.currentIndent ∨ PropUnderRun sc s_prep))

/-- A content park's routes follow its bottom. -/
lemma TPendingNode.ContentPark.imp {P Q : SurfPos → List Event → Prop} {sp_scan : SurfPos} {c : Char} {ev_c ev : List Event}
    {m : Nat} (h : ∀ sp e, P sp e → Q sp e) (park : ContentPark P sp_scan c ev_c m ev) :
    ContentPark Q sp_scan c ev_c m ev := by
  cases park with
  | block n _ h_close => exact .block n _ fun _ _ ht => h _ _ (h_close _ _ ht)
  | mapValue n _ h_close => exact .mapValue n _ fun _ _ ht => h _ _ (h_close _ _ ht)
  | props _ sp_node sp_p ev_o ev_p h_sep h_props h_route h_value h_tab =>
    exact .props _ sp_node sp_p ev_o ev_p h_sep h_props (fun _ _ ht => h _ _ (h_route _ _ ht)) h_value h_tab
  | docStart ed h_doc => exact .docStart ed fun _ _ ht => h _ _ (h_doc _ _ ht)

/-- **The second property of a run** (item 723): behind a run of one property the other kind lands
at the run's `s-separate(n)` and the run is `[96]`'s two-property arm; the park stays the run's.  The
rest: the landing at or left of the top level, or under the run's floor. -/
lemma props_step_props {P : SurfPos → List Event → Prop} {n : Nat}
    {sp_start sp_block sp_scan sp_node sp_p sp_prep sp_a : SurfPos}
    {sc s_prep s_ad s' : ScannerState} {c : Char} {ev_c ev_o ev_p : List Event}
    (hS : TSLYamlStream sp_start s_ad sp_block ev_c (ev_o ++ ev_p) [])
    (h_sepP : SSeparate n .flowOut sp_node sp_p)
    (h_one : (c = '!' ∧ TCNsAnchorProperty sp_p sp_scan ev_p) ∨ (c = '&' ∧ TCNsTagProperty sp_p sp_scan ev_p))
    (h_route : ∀ sp_m ev_n, TBlockNode n .blockIn sp_node sp_m ev_n → P sp_m (ev_c ++ ev_o ++ ev_n))
    (h_ad : s_ad = if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep)
    (h_floor : IndentFloor sc n) (h_ceil : L4YAML.Proofs.PreprocessIndentStable.IndentCeil sc n) (h_next : NextIsSep sc) (h_pl : PropLast sc)
    (h_corr : ScannerSurfCorr sc sp_scan)
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_preprocess : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_nb : ¬ (s_prep.col = 0 ∧ atDocumentBoundary s_prep = true))
    (arm : ContentArm s_ad s' c sp_prep sp_a)
    (h_depth : s_ad.flowLevel = 0)
    (h_dispatch : scanNextToken_dispatchContent s_ad c = .ok s')
    (h_top : n = 0 → sc.currentIndent < 0) (h_tabP : TopTabOk n sp_node sp_p) :
    (∃ ev_n, TSLYamlStream sp_start s' sp_block ev_c (ev_o ++ ev_p ++ ev_n) [] ∧
        TPendingNodeF P sp_start s' false sp_block sp_a ev_c (ev_o ++ ev_p ++ ev_n) []) ∨
      (s_prep.col : Int) ≤ s_prep.currentIndent ∨ PropUnderRun sc s_prep := by
  by_cases h_ind : s_prep.indents = sc.indents
  case neg =>
    exact .inr (.inl ((L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := h_nb) h_preprocess).resolve_left h_ind))
  have h_nic : s_ad.needIndentCheck = false := by
    have h_nf : s_prep.inFlow = false := by
      have : s_prep.flowLevel = 0 := by rw [h_ad] at h_depth; split at h_depth <;> exact h_depth
      unfold ScannerState.inFlow; rw [this]; rfl
    have := preprocess_nic_false_of_noflow sc s_prep c h_preprocess h_nf
    rw [h_ad]; split <;> exact this
  have hcorr_ad : ScannerSurfCorr s_ad sp_prep := by
    rw [h_ad]; exact corr_of_allowDirectives_update hcorr_prep
  have hpeek : s_ad.peek? = some c := by
    rw [h_ad]
    have := preprocess_some_peek h_preprocess
    split <;> exact this
  have h_nd : s_ad.allowDirectives = false := by
    rw [h_ad]; exact allowDirectives_update_false _
  have h_tok : s_ad.tokens = s_prep.tokens := by rw [h_ad]; split <;> rfl
  have h_ind_ad : s_ad.indents = s_prep.indents := by rw [h_ad]; split <;> rfl
  obtain ⟨sp_prep', hc', h_or⟩ := preprocess_some_separate_at_floor n sc sp_scan s_prep c h_floor h_corr
    h_preprocess (GStar.nil _) (fun _ _ => h_next.gate)
  obtain rfl := ScannerSurfCorr_unique hc' hcorr_prep
  rcases h_or with ⟨h_sep | ⟨h_eq, -, h_pos⟩, h_fl⟩ | ⟨sp_mid, h_ssl, h_col, h_ur, -⟩
  · refine .inl ?_
    have h_sep : SSeparate n .flowOut sp_scan sp_prep' := by unfold SSeparate; exact h_sep
    have h_fl : n ≤ minContentIndentOf s_ad := by
      rw [minContentIndentOf_congr h_ind_ad]; exact h_fl
    obtain ⟨ev_n, hpt, hdisj⟩ := accum_step_content_trace_out arm hcorr_ad hpeek h_depth h_dispatch
    refine ⟨ev_n, ⟨hS.stream, by rw [hpt.goOut_at [], hS.events]; simp⟩, ?_⟩
    have common : (c = '&' ∨ c = '!') → TCNsProperties n .flowOut sp_p sp_a (ev_p ++ ev_n) → NextIsSep s' →
        TPendingNodeF P sp_start s' false sp_block sp_a ev_c (ev_o ++ ev_p ++ ev_n) [] := fun hc h_props hnx => by
      have := TPendingNodeF.pendingProps (P := P) (sp_start := sp_start) sp_block sp_a sp_node sp_p n ev_c ev_o
        (ev_p ++ ev_n) h_sepP h_props h_route (props_floor hc hpeek h_dispatch h_nic h_fl) hnx
        ((L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd)
        (fun hn => by
          rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq
            ((IndentStackBase.dispatchContent_preserves_indents h_dispatch).trans (h_ind_ad.trans h_ind))]
          exact h_top hn)
        (not_entryLast_of_content h_dispatch) h_tabP (not_nodeLast_of_prop h_dispatch hc)
        (propLast_of_prop h_dispatch hc)
        (.inr (.inr (propFull_of_prop h_pl h_preprocess h_ind h_tok h_dispatch hc)))
        (h_ceil.congr ((IndentStackBase.dispatchContent_preserves_indents h_dispatch).trans (h_ind_ad.trans h_ind)))
      simpa [List.append_assoc] using this
    rcases hdisj with ⟨-, -, -, -, -, hv⟩ | ⟨-, hc, -⟩ | ⟨-, hc, -⟩ | ⟨hca, ha, hnx⟩ | ⟨hct, ht, hnx⟩ | ⟨hca, -⟩
    · rcases h_one with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h hv.2.1
      · exact absurd h hv.1
    · rcases h_one with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hc with h | h <;> exact absurd h (by decide)
    · rcases h_one with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hc with h | h <;> exact absurd h (by decide)
    · rcases h_one with ⟨h, -⟩ | ⟨-, htag⟩
      · rw [hca] at h; exact absurd h (by decide)
      · exact common (.inl hca) (by
          simpa using TCNsProperties.tagFirst sp_p sp_scan sp_a ev_p ([] ++ ev_n) htag
            (TOpt.some _ _ _ (TSeq.mk sp_scan sp_prep' sp_a [] ev_n ⟨h_sep, rfl⟩ ha))) hnx
    · rcases h_one with ⟨-, hanc⟩ | ⟨h, -⟩
      · exact common (.inr hct) (by
          simpa using TCNsProperties.anchorFirst sp_p sp_scan sp_a ev_p ([] ++ ev_n) hanc
            (TOpt.some _ _ _ (TSeq.mk sp_scan sp_prep' sp_a [] ev_n ⟨h_sep, rfl⟩ ht))) hnx
      · rw [hct] at h; exact absurd h (by decide)
    · rcases h_one with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hca] at h <;> exact absurd h (by decide)
  · have := h_next.eps_col0 h_corr hcorr_ad hpeek
      (by rw [h_ad]; split <;> exact L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ s_prep _ h_preprocess)
      h_dispatch h_eq.symm
    omega
  · exact .inr (.inr ⟨n, sp_scan, sp_prep', sp_mid, h_floor, h_corr, hcorr_prep, h_ssl, h_col, h_ur⟩)

/-- **The content step off a park of any bottom `P`**: off the seed and behind `...` the node routes
through the stream, which `P` takes where directives are allowed (`h_lift`); off the four indicator
and property parks at their floor it routes through the park's own `P`; the rest is `ContentResidue`,
read through `P`'s close (`h_close`). -/
lemma content_of_park {P : SurfPos → List Event → Prop} {sp_start sp_blockT sp_scan : SurfPos}
    {sc s_prep s' : ScannerState} {c : Char} {bT : Bool} {ev_c ev : List Event} {p : List String}
    (hS : TSLYamlStream sp_start sc sp_blockT ev_c ev p)
    (hP : TPendingNodeF P sp_start sc bT sp_blockT sp_scan ev_c ev p)
    (h_corr : ScannerSurfCorr sc sp_scan) (h_bdp : bT = true → sc.directivesPresent = true)
    (h_lift : sc.allowDirectives = true → ∀ sp e, TDocStream sp_start sc sp e → P sp e)
    (h_close : ∀ sp e, P sp e → TDocStream sp_start sc sp e)
    (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c)
    (h_base : IndentStackBase.SentinelBase sc) (h_mono : IndentStackMono.Mono sc) :
    (∃ sp_a ev', TSLYamlStream sp_start s' sp_blockT ev_c ev' [] ∧
        TPendingNodeF P sp_start s' false sp_blockT sp_a ev_c ev' [] ∧ ScannerSurfCorr s' sp_a) ∨
      ContentResidue sp_start sc s_prep c := by
  have hnb := h_c.not_boundary
  obtain ⟨h_dp, h_not_doc, h_dispatch⟩ := h_c
  have h_dpsc : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ h_pre]; exact h_dp
  cases bT with
  | true => rw [h_bdp rfl] at h_dpsc; cases h_dpsc
  | false =>
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s_ad
      at h_not_doc h_dispatch
  replace h_ad := h_ad.symm
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep c h_pre
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_depth : s_ad.flowLevel = 0 := by rw [h_ad]; split <;> exact h_fl
  have hcorr_ad : ScannerSurfCorr s_ad sp_prep := by
    rw [h_ad]; exact corr_of_allowDirectives_update hcorr_prep
  have hpeek : s_ad.peek? = some c := by
    rw [h_ad]
    have := preprocess_some_peek h_pre
    split <;> exact this
  have h_nic : s_ad.needIndentCheck = false := by
    have := preprocess_nic_false_of_noflow sc s_prep c h_pre (by unfold ScannerState.inFlow; rw [h_fl]; rfl)
    rw [h_ad]; split <;> exact this
  have h_nd : s_ad.allowDirectives = false := by
    rw [h_ad]; exact allowDirectives_update_false _
  obtain ⟨sp_a, arm⟩ := contentArm_of_dispatch s_ad sp_prep c hcorr_ad hpeek h_not_doc (fun h => by omega) h_dispatch
  have hcorr' := ContentArm_corr arm
  have h_top_ad : sc.currentIndent < 0 → s_ad.currentIndent < 0 := fun h => by
    have h_le := L4YAML.Proofs.StreamAccum.preprocess_currentIndent_le h_pre h_mono h_base
    have : s_ad.currentIndent = s_prep.currentIndent := by rw [h_ad]; split <;> rfl
    omega
  have h_lo_ad : -1 ≤ s_ad.currentIndent := by
    have : s_ad.currentIndent = s_prep.currentIndent := by rw [h_ad]; split <;> rfl
    rw [this]
    exact currentIndent_ge_of_base (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base) hcorr_prep
  have hS_ad : TSLYamlStream sp_start s_ad sp_blockT ev_c ev p :=
    ⟨hS.stream, by
      rw [show s_ad.tokens = s_prep.tokens by rw [h_ad]; split <;> rfl]
      exact (preprocess_goOut h_pre).trans hS.events⟩
  have h_fl0 : sc.inFlow = false := by unfold ScannerState.inFlow; rw [h0]; rfl
  have fin : ∀ ev' : List Event → List Event, (∃ ev_n, TSLYamlStream sp_start s' sp_blockT ev_c (ev' ev_n) [] ∧
      TPendingNodeF P sp_start s' false sp_blockT sp_a ev_c (ev' ev_n) []) →
      ∃ sp_a ev', TSLYamlStream sp_start s' sp_blockT ev_c ev' [] ∧
        TPendingNodeF P sp_start s' false sp_blockT sp_a ev_c ev' [] ∧ ScannerSurfCorr s' sp_a :=
    fun _ ⟨_, hS', hP'⟩ => ⟨sp_a, _, hS', hP', hcorr'⟩
  have park_side : ∀ m, ContentPark P sp_scan c ev_c m ev → IndentFloor sc m → L4YAML.Proofs.PreprocessIndentStable.IndentCeil sc m → NextIsSep sc → p = [] →
      (m = 0 → sc.currentIndent < 0) → (m = 0 → 0 < sp_scan.col) →
      (∃ sp_a ev', TSLYamlStream sp_start s' sp_blockT ev_c ev' [] ∧
        TPendingNodeF P sp_start s' false sp_blockT sp_a ev_c ev' [] ∧ ScannerSurfCorr s' sp_a) ∨
        ContentResidue sp_start sc s_prep c := by
    rintro m park h_floor h_ceil h_next rfl h_top h_col0
    have h_ci : s_ad.currentIndent ≤ sc.currentIndent := by
      rw [h_ad]; have := L4YAML.Proofs.StreamAccum.preprocess_currentIndent_le h_pre h_mono h_base
      split <;> exact this
    rcases content_step_floor hS_ad park h_ad h_floor h_next (h_ceil.of_le h_ci) h_corr hcorr_prep hcorr' h_pre arm h_depth
      h_dispatch h_not_doc (fun hm => h_top_ad (h_top hm)) h_top h_col0 h_lo_ad with h | ⟨sp_mid, h_ssl, h_col, h_ur⟩
    · exact .inl (fin (ev ++ ·) h)
    · exact .inr (.inr (.inl ⟨m, sp_scan, sp_prep, sp_mid, ev_c, ev, ContentPark.imp h_close park, h_floor, h_next, h_corr, hcorr_prep,
        h_ssl, h_col, h_ur⟩))
  cases hP with
  | noPending _ _ h_col h_nodoc h_nil h_dir _ h_top h_nicf =>
    subst h_nil
    obtain ⟨sp_prep', h_sep, hc'⟩ := preprocess_some_separate_lines_0 sc _ s_prep c h_corr h_col h_pre
    obtain rfl := ScannerSurfCorr_unique hc' hcorr_prep
    exact .inl (fin (fun e => e) (content_step_noPending hS_ad h_sep arm hcorr_ad hcorr' hpeek h_depth h_dispatch
      (fun _ _ ht => h_lift h_dir _ _ (fun hd => by
        simpa using TLYamlStream.bareRoute h_nodoc _ _ ht (hd _ h_corr))) h_nic h_not_doc h_nd (h_top_ad h_top)
      (topTab_of_preprocess h_corr hcorr_prep h_pre h_top h_fl0 (fun _ => h_nicf) (.inl rfl)) h_lo_ad))
  | pendingDocEnd _ _ _ h_marker h_line h_next h_dir _ h_top =>
    obtain ⟨sp_mid, h_ssl, h_sep, h_tab⟩ := docEnd_landing_content h_line h_next h_corr h_pre h_dispatch hcorr_prep
      h_top h_fl0 (by have := L4YAML.Proofs.StreamAccum.scDocumentEnd_col h_marker; omega)
    exact .inl (fin (fun e => .endDocument :: e) (content_step_docEnd hS_ad h_marker h_ssl h_sep arm hcorr_ad hcorr'
      hpeek h_depth h_dispatch h_nic h_not_doc h_nd (fun sp ev h => h_lift h_dir sp ev (fun hd =>
        h (docFree_read h_corr hcorr_prep hnb (sslComments_suffix h_ssl) (sepLines_shape h_sep) hd)))
      (h_top_ad h_top) h_tab h_lo_ad))
  | pendingDocStart _ _ _ ed h_doc h_floor h_next _ h_mark h_top =>
    exact park_side 0 (.docStart ed h_doc) h_floor (.of_neg h_top) h_next rfl (fun _ => h_top)
      (fun _ => by have := h_mark.2.2.2; rw [← h_corr.col_eq] at this; omega)
  | pendingContent _ _ sp_gram _ _ h_closable h_run _ h_off _ h_last =>
    exact .inr (.inl ⟨_, sp_gram, h_corr, by rw [hS.events]; exact fun hn sp h => h_close _ _ (h_closable hn sp h), h_run, h_off, h_last⟩)
  | pendingProps _ _ sp_node sp_p n _ ev_o ev_p h_sep h_props h_route h_floor h_next _ h_top _ h_tab _ h_pl h_shape h_ceil =>
    by_cases h_value : c ≠ '&' ∧ c ≠ '!' ∧ c ≠ '*'
    · exact park_side n (.props n sp_node sp_p ev_o ev_p h_sep h_props h_route h_value h_tab) h_floor h_ceil h_next rfl h_top
        (fun _ => props_col h_props)
    · have hc3 : c = '&' ∨ c = '!' ∨ c = '*' := by
        by_cases h1 : c = '&'
        · exact .inl h1
        by_cases h2 : c = '!'
        · exact .inr (.inl h2)
        by_cases h3 : c = '*'
        · exact .inr (.inr h3)
        exact absurd ⟨h1, h2, h3⟩ h_value
      have more : (c = '!' ∧ TCNsAnchorProperty sp_p sp_scan ev_p) ∨ (c = '&' ∧ TCNsTagProperty sp_p sp_scan ev_p) →
          (∃ sp_a ev', TSLYamlStream sp_start s' sp_blockT ev_c ev' [] ∧
            TPendingNodeF P sp_start s' false sp_blockT sp_a ev_c ev' [] ∧ ScannerSurfCorr s' sp_a) ∨
            ContentResidue sp_start sc s_prep c := fun h_one =>
        (props_step_props (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 hnb) hS_ad h_sep h_one h_route h_ad h_floor h_ceil h_next h_pl h_corr hcorr_prep h_pre arm
          h_depth h_dispatch h_top h_tab).elim (fun h => .inl (fin (ev_o ++ ev_p ++ ·) h))
          (fun h => .inr (.inr (.inr ⟨hc3, h_pl, .inr (.inr (.inr (.inr h)))⟩)))
      rcases h_shape with ⟨ha, hal⟩ | ⟨ht, htl⟩ | hf
      · by_cases hb : c = '!'
        · exact more (.inl ⟨hb, ha⟩)
        · refine .inr (.inr (.inr ⟨hc3, h_pl, ?_⟩))
          rcases hc3 with h | h | h
          · exact .inr (.inr (.inl ⟨h, hal⟩))
          · exact absurd h hb
          · exact .inl h
      · by_cases hb : c = '&'
        · exact more (.inr ⟨hb, ht⟩)
        · refine .inr (.inr (.inr ⟨hc3, h_pl, ?_⟩))
          rcases hc3 with h | h | h
          · exact absurd h hb
          · exact .inr (.inr (.inr (.inl ⟨h, htl⟩)))
          · exact .inl h
      · exact .inr (.inr (.inr ⟨hc3, h_pl, .inr (.inl hf)⟩))
  | pendingBlock _ _ n _ _ h_close h_floor h_next _ _ _ _ _ h_ceil => exact park_side (n + 1) (.block n _ h_close) h_floor h_ceil h_next rfl (fun h => absurd h (Nat.succ_ne_zero n)) (fun h => absurd h (Nat.succ_ne_zero n))
  | pendingMapValue _ _ n _ _ h_close h_floor h_next _ _ _ _ h_ceil =>
    exact park_side (n + 1) (.mapValue n _ h_close) h_floor h_ceil h_next rfl (fun h => absurd h (Nat.succ_ne_zero n)) (fun h => absurd h (Nat.succ_ne_zero n))
  | pendingKey _ _ n _ _ h_close h_floor h_next _ _ _ _ h_ceil =>
    exact park_side (n + 1) (.mapValue n _ (fun _ _ h => h_close _ _ (.node _ _ _ _ _ h))) h_floor h_ceil h_next rfl (fun h => absurd h (Nat.succ_ne_zero n)) (fun h => absurd h (Nat.succ_ne_zero n))
  | pendingBlockContent _ _ sp_gram _ _ _ h_closable _ h_run _ h_off _ h_last =>
    exact .inr (.inl ⟨_, sp_gram, h_corr, by rw [hS.events]; exact fun hn sp h => h_close _ _ (h_closable hn sp h), h_run, h_off, .inl h_last⟩)

/-- **The content step off the fold's depth-0 state**: off the seed, behind `...`, and off the four
indicator and property parks at their floor, the node parks behind the content and the T side
follows; the rest is `ContentResidue`. -/
lemma content_of_depth0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hD : Depth0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) :
    TDepth0At sp_start sc s' ∨ ContentResidue sp_start sc s_prep c := by
  obtain ⟨⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, h_bdp⟩, -, hB⟩ := hD
  rcases content_of_park hS hP h_corr h_bdp (fun _ _ _ h => h) (fun _ _ h => h) h0 h_pre h_c
    hB.base hB.mono with
    ⟨sp_a, ev', hS', hP', hcorr'⟩ | h
  · exact .inl ⟨false, _, sp_a, _, _, _, hS', hP', hcorr', nofun⟩
  · exact .inr h

/-- An entry's levels: itself, behind the sequence open at a mapping entry's column. -/
@[expose] def frameOf (toks : Array (Positioned YamlToken)) (e : IndentEntry) : List FrameLevel :=
  if !e.isSequence && sameIndentSequenceOpen toks e.column
  then [FrameLevel.seq e.column.toNat, FrameLevel.ofEntry e] else [FrameLevel.ofEntry e]

/-- The open levels of `sc`, innermost first: its indentation entries above the sentinel, and above a
mapping entry the sequence the scanner reads open at its column (`sameIndentSequenceOpen`; item 727). -/
@[expose] def levelsOf (sc : ScannerState) : List FrameLevel :=
  (sc.indents.toList.drop 1).reverse.flatMap (frameOf sc.tokens)

/-- The scanner's pending `?` at the mapping level of column `w`: its `pendingKeys` slot is up. -/
@[expose] def pendAt (indents : Array IndentEntry) (pk : Array (Option Nat)) (w : Nat) : Bool :=
  pk.size == indents.size &&
    ((indents.toList.zip pk.toList).drop 1).any fun (e, p) => !e.isSequence && e.column == (w : Int) && p.isSome

/-- A mapping level with the scanner's pending `?` marked; a sequence level as it is. -/
@[expose] def markPend (indents : Array IndentEntry) (pk : Array (Option Nat)) (l : FrameLevel) : FrameLevel :=
  if l.isSeq then l else { l with pend := pendAt indents pk l.width }

/-- The open levels of `sc`, each mapping level with its pending `?` (item 879): what the frames
stand over. -/
@[expose] def pendLevels (sc : ScannerState) : List FrameLevel :=
  (levelsOf sc).map (markPend sc.indents sc.pendingKeys)

lemma pendLevels_nil {sc : ScannerState} (h : levelsOf sc = []) : pendLevels sc = [] := by
  unfold pendLevels; rw [h]; rfl

/-- Pending `?`s only dropped: the marked levels stand with the bits dropped. -/
lemma unpend_map {i i' : Array IndentEntry} {p p' : Array (Option Nat)}
    (hp : ∀ w, pendAt i' p' w = true → pendAt i p w = true) (L : List FrameLevel) :
    Unpend (L.map (markPend i p)) (L.map (markPend i' p')) := by
  induction L with
  | nil => exact .nil
  | cons a l ih =>
    refine .cons ?_ ih
    unfold markPend
    by_cases hs : a.isSeq = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases h1 : pendAt i' p' a.width
      · exact .inr rfl
      · exact .inl (by rw [hp _ h1])

/-- The pending `?` at column `w`, read as a marked slot above the sentinel. -/
lemma pendAt_iff {i : Array IndentEntry} {p : Array (Option Nat)} {w : Nat} :
    pendAt i p w = true ↔ ∃ j e l, p.size = i.size ∧ i[j + 1]? = some e ∧ p[j + 1]? = some (some l) ∧
      e.isSequence = false ∧ e.column = (w : Int) := by
  unfold pendAt
  rw [Bool.and_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨hsz, ⟨e, q⟩, hmem, hep⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
    rw [List.getElem?_drop, List.getElem?_zip_eq_some] at hj
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hep
    obtain ⟨hep, l, rfl⟩ := hep
    exact ⟨j, e, l, by simpa using hsz, by simpa [Nat.add_comm] using hj.1,
      by simpa [Nat.add_comm] using hj.2, by simpa using hep.1, by simpa using hep.2⟩
  · rintro ⟨j, e, l, hsz, h1, h2, h3, h4⟩
    refine ⟨by simpa using hsz, (e, some l), List.mem_iff_getElem?.2 ⟨j, ?_⟩, by simp [h3, h4]⟩
    rw [List.getElem?_drop, List.getElem?_zip_eq_some]
    exact ⟨by simpa [Nat.add_comm] using h1, by simpa [Nat.add_comm] using h2⟩

open L4YAML.Proofs.PendingKeySound in
/-- A step that only drops pending `?`s drops them at the levels' columns. -/
lemma pendAt_of_marksLe {s' s : ScannerState} (hm : MarksLe s' s) (w : Nat)
    (h : pendAt s'.indents s'.pendingKeys w = true) : pendAt s.indents s.pendingKeys w = true := by
  obtain ⟨j, e, l, hsz, h1, h2, h3, h4⟩ := pendAt_iff.1 h
  obtain ⟨hsz', h1', l', h2'⟩ := hm (j + 1) e ⟨hsz, h1, l, h2⟩
  exact pendAt_iff.2 ⟨j, e, l', hsz', h1', h2', h3, h4⟩

open L4YAML.Proofs.PendingKeySound in
/-- A step that marks at most its top slot: a pending `?` elsewhere was pending before. -/
lemma pendAt_of_marked_top {s' s : ScannerState}
    (hm : ∀ i e, Marked s' i e → Marked s i e ∨ i + 1 = s'.indents.size) (w : Nat)
    (h : pendAt s'.indents s'.pendingKeys w = true) :
    pendAt s.indents s.pendingKeys w = true ∨ ∃ e, s'.indents.back? = some e ∧ e.column = (w : Int) := by
  obtain ⟨j, e, l, hsz, h1, h2, h3, h4⟩ := pendAt_iff.1 h
  rcases hm (j + 1) e ⟨hsz, h1, l, h2⟩ with ⟨hsz', h1', l', h2'⟩ | htop
  · exact .inl (pendAt_iff.2 ⟨j, e, l', hsz', h1', h2', h3, h4⟩)
  · exact .inr ⟨e, by rw [Array.back?_eq_getElem?, ← htop]; simpa using h1, h4⟩

/-- A pending `?` stands at an entry's column. -/
lemma pendAt_mem {s : ScannerState} {w : Nat} (h : pendAt s.indents s.pendingKeys w = true) :
    ∃ e ∈ s.indents, e.column = (w : Int) := by
  obtain ⟨j, e, l, -, h1, -, -, h4⟩ := pendAt_iff.1 h
  exact ⟨e, Array.mem_of_getElem? h1, h4⟩

/-- Pending `?`s only dropped at the levels of `L`: its marked levels stand with the bits dropped. -/
lemma unpend_map_mem {i i' : Array IndentEntry} {p p' : Array (Option Nat)} : ∀ (L : List FrameLevel),
    (∀ l ∈ L, l.isSeq = false → pendAt i' p' l.width = true → pendAt i p l.width = true) →
    Unpend (L.map (markPend i p)) (L.map (markPend i' p'))
  | [], _ => .nil
  | a :: l, hp => by
    refine .cons ?_ (unpend_map_mem l fun x hx => hp x (List.mem_cons_of_mem _ hx))
    unfold markPend
    by_cases hs : a.isSeq = true
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases h1 : pendAt i' p' a.width
      · exact .inr rfl
      · exact .inl (by rw [hp a (List.mem_cons_self ..) (by simpa using hs) h1])

/-- The marked levels of a state whose levels are known. -/
lemma pendLevels_of_eq {s : ScannerState} {X : List FrameLevel} (h : levelsOf s = X) :
    pendLevels s = X.map (markPend s.indents s.pendingKeys) := by
  unfold pendLevels; rw [h]

open L4YAML.Proofs.PendingKeySound in
/-- **The frames ride a step that only drops pending `?`s**, over any levels marked at its two ends. -/
lemma TResumeFrames.remark {P : SurfPos → List Event → Prop} {s' s : ScannerState} (hm : MarksLe s' s)
    (L : List FrameLevel) {sp : SurfPos} {ev : List Event}
    (h : TResumeFrames P (L.map (markPend s.indents s.pendingKeys)) sp ev) :
    TResumeFrames P (L.map (markPend s'.indents s'.pendingKeys)) sp ev :=
  h.unpend (unpend_map (pendAt_of_marksLe hm) L)

open L4YAML.Proofs.PendingKeySound in
/-- The frames ride a step that leaves the levels and only drops pending `?`s. -/
lemma TResumeFrames.ride {P : SurfPos → List Event → Prop} {s' s : ScannerState} (hm : MarksLe s' s)
    (h_lv : levelsOf s' = levelsOf s) {sp : SurfPos} {ev : List Event}
    (h : TResumeFrames P (pendLevels s) sp ev) : TResumeFrames P (pendLevels s') sp ev := by
  rw [pendLevels_of_eq h_lv]; exact h.remark hm _

/-- A level stands at or under the top of the stack. -/
lemma levelsOf_width_le {s : ScannerState} (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase s)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono s) {l : FrameLevel} (hl : l ∈ levelsOf s) :
    (l.width : Int) ≤ s.currentIndent := by
  unfold levelsOf at hl
  obtain ⟨e, he, hle⟩ := List.mem_flatMap.1 hl
  have hw : l.width = e.column.toNat := by
    unfold frameOf at hle
    split at hle
    · rcases List.mem_cons.1 hle with rfl | hle
      · rfl
      · rw [List.mem_singleton.1 hle]; rfl
    · rw [List.mem_singleton.1 hle]; rfl
  have he' : e ∈ s.indents := Array.mem_toList_iff.mp (List.mem_of_mem_drop (List.mem_reverse.1 he))
  have h1 := h_mono.le_currentIndent _ he'
  have hsz : 1 < s.indents.size := by
    rcases Nat.lt_or_ge 1 s.indents.size with hgt | hle'
    · exact hgt
    · rw [List.drop_eq_nil_of_le (by simpa using hle')] at he; cases he
  have h2 := h_mono.le_currentIndent _ (Array.getElem_mem (i := 1) hsz)
  have h3 := h_mono 0 hsz
  have h4 : s.indents[0]'(by omega) = { column := -1, isSequence := false } := by
    have := h_base
    rw [L4YAML.Proofs.IndentStackBase.SentinelBase, Array.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  rw [h4] at h3
  simp only [Nat.zero_add] at h3
  omega

open L4YAML.Proofs.PendingKeySound in
/-- The frames ride a step that opens a sequence level. -/
lemma TResumeFrames.rideSeq {P : SurfPos → List Event → Prop} {s' s : ScannerState} {k : Nat}
    {L : List FrameLevel}
    (hm : MarksLe s' s) (h_lv : levelsOf s' = FrameLevel.seq k :: L) {sp : SurfPos} {ev : List Event}
    (h : TResumeFrames P (FrameLevel.seq k :: L.map (markPend s.indents s.pendingKeys)) sp ev) :
    TResumeFrames P (pendLevels s') sp ev := by
  rw [pendLevels_of_eq h_lv]
  exact h.unpend (.cons (.inl rfl) (unpend_map (pendAt_of_marksLe hm) _))

open L4YAML.Proofs.PendingKeySound in
/-- The frames ride a step that opens a mapping level right of the stack, no `?` pending on it. -/
lemma TResumeFrames.rideMap {P : SurfPos → List Event → Prop} {s' s t : ScannerState} {k : Nat}
    (hm : MarksLe s' s) (hmt : MarksLe s' t) (h_mono : L4YAML.Proofs.IndentStackMono.Mono t)
    (hk : t.currentIndent < (k : Int))
    (h_lv : levelsOf s' = FrameLevel.map k :: levelsOf s) {sp : SurfPos} {ev : List Event}
    (h : TResumeFrames P (FrameLevel.map k :: pendLevels s) sp ev) : TResumeFrames P (pendLevels s') sp ev := by
  rw [pendLevels_of_eq h_lv]
  refine h.unpend (.cons (.inl ?_) (unpend_map (pendAt_of_marksLe hm) _))
  have hf : pendAt s'.indents s'.pendingKeys k = false := by
    cases hp : pendAt s'.indents s'.pendingKeys k
    · rfl
    · obtain ⟨e, he, hc⟩ := pendAt_mem (pendAt_of_marksLe hmt k hp)
      have := h_mono.le_currentIndent _ he
      omega
  simp [markPend, hf]

open L4YAML.Proofs.PendingKeySound in
/-- The frames ride a step that stands on a mapping level and leaves no `?` pending on it. -/
lemma TResumeFrames.rideStay {P : SurfPos → List Event → Prop} {s' s : ScannerState} {k : Nat}
    {L : List FrameLevel} (hm : MarksLe s' s) (h_lv : levelsOf s' = FrameLevel.map k :: L)
    {sp : SurfPos} {ev : List Event}
    (h : TResumeFrames P (FrameLevel.map k :: L.map (markPend s.indents s.pendingKeys)) sp ev)
    (hp : TResumeFrames P (FrameLevel.pending k :: L.map (markPend s.indents s.pendingKeys)) sp ev ∨
      pendAt s'.indents s'.pendingKeys k = false) :
    TResumeFrames P (pendLevels s') sp ev := by
  rw [pendLevels_of_eq h_lv]
  cases hf : pendAt s'.indents s'.pendingKeys k
  · exact h.unpend (.cons (.inl (by simp [markPend, hf])) (unpend_map (pendAt_of_marksLe hm) _))
  · rcases hp with hp | hp
    · exact hp.unpend (.cons (.inl (by simp [markPend, hf])) (unpend_map (pendAt_of_marksLe hm) _))
    · rw [hf] at hp; cases hp

open L4YAML.Proofs.PendingKeySound in
/-- The marked levels behind a step that opens a mapping level right of the stack. -/
lemma Unpend.openMap {s' s t : ScannerState} {k : Nat}
    (hm : MarksLe s' s) (hmt : MarksLe s' t) (h_mono : L4YAML.Proofs.IndentStackMono.Mono t)
    (hk : t.currentIndent < (k : Int)) (h_lv : levelsOf s' = FrameLevel.map k :: levelsOf s) :
    Unpend (FrameLevel.map k :: pendLevels s) (pendLevels s') := by
  rw [pendLevels_of_eq h_lv]
  refine .cons (.inl ?_) (unpend_map (pendAt_of_marksLe hm) _)
  have hf : pendAt s'.indents s'.pendingKeys k = false := by
    cases hp : pendAt s'.indents s'.pendingKeys k
    · rfl
    · obtain ⟨e, he, hc⟩ := pendAt_mem (pendAt_of_marksLe hmt k hp)
      have := h_mono.le_currentIndent _ he
      omega
  simp [markPend, hf]

open L4YAML.Proofs.PendingKeySound in
/-- The marked levels behind a step that stands on a mapping level and leaves no `?` pending on it. -/
lemma Unpend.stay {s' s : ScannerState} {k : Nat} {L : List FrameLevel} (hm : MarksLe s' s)
    (h_lv : levelsOf s' = FrameLevel.map k :: L) (hf : pendAt s'.indents s'.pendingKeys k = false) :
    Unpend (FrameLevel.map k :: L.map (markPend s.indents s.pendingKeys)) (pendLevels s') := by
  rw [pendLevels_of_eq h_lv]
  exact .cons (.inl (by simp [markPend, hf])) (unpend_map (pendAt_of_marksLe hm) _)

/-- A marked level's frames are its unmarked level's. -/
lemma TResumeFrames.unmark {P : SurfPos → List Event → Prop} {i : Array IndentEntry} {p : Array (Option Nat)}
    {l : FrameLevel} (hl : l.pend = false) {ks : List FrameLevel} {sp : SurfPos} {ev : List Event}
    (h : TResumeFrames P (markPend i p l :: ks) sp ev) : TResumeFrames P (l :: ks) sp ev := by
  refine h.unpend (.cons (.inr ?_) (Unpend.refl _))
  obtain ⟨w, b, q⟩ := l
  subst hl
  unfold markPend; split <;> rfl

lemma flatMap_congr_mem {α β : Type} {f g : α → List β} : ∀ (l : List α), (∀ a ∈ l, f a = g a) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      flatMap_congr_mem l fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The levels are read off the indentation entries and the scanner's walk at their columns. -/
lemma levelsOf_of_frames {s t : ScannerState} (hi : t.indents = s.indents)
    (hf : ∀ e ∈ s.indents.toList, frameOf t.tokens e = frameOf s.tokens e) :
    levelsOf t = levelsOf s := by
  unfold levelsOf; rw [hi]
  exact flatMap_congr_mem _ fun e he => hf e (List.mem_of_mem_drop (List.mem_reverse.mp he))

lemma levelsOf_congr {s t : ScannerState} (hi : t.indents = s.indents)
    (ht : ∀ k, sameIndentSequenceOpen t.tokens k = sameIndentSequenceOpen s.tokens k) :
    levelsOf t = levelsOf s :=
  levelsOf_of_frames hi fun e _ => by unfold frameOf; rw [ht]

lemma frameOf_cases (toks : Array (Positioned YamlToken)) (e : IndentEntry) :
    frameOf toks e = [FrameLevel.seq e.column.toNat, FrameLevel.ofEntry e] ∨
      frameOf toks e = [FrameLevel.ofEntry e] := by
  unfold frameOf; split
  · exact .inl rfl
  · exact .inr rfl

lemma frameOf_ne_nil (toks : Array (Positioned YamlToken)) (e : IndentEntry) : frameOf toks e ≠ [] := by
  unfold frameOf; split <;> simp

lemma levelsOf_eq_nil_iff {s : ScannerState} : levelsOf s = [] ↔ s.indents.toList.drop 1 = [] := by
  unfold levelsOf
  constructor
  · intro h
    cases hd : (s.indents.toList.drop 1).reverse with
    | nil => simpa using hd
    | cons a l =>
      rw [hd, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h).1 (frameOf_ne_nil _ _)
  · intro h; rw [h]; rfl

lemma walkLoop_push_below {ts : Array (Positioned YamlToken)} {p : Positioned YamlToken} {k : Int} :
    ∀ j, j ≤ ts.size →
      sameIndentSequenceOpenLoop (ts.push p) k j = sameIndentSequenceOpenLoop ts k j
  | 0, _ => rfl
  | j + 1, h => by
    rw [sameIndentSequenceOpenLoop, sameIndentSequenceOpenLoop,
      L4YAML.Proofs.StreamAccum.push_getElem!_below _ (by omega), walkLoop_push_below j (by omega)]

/-- The scanner's walk over one more token: a `-` at the column answers yes, a key or value at or
left of it no, any other token is skipped. -/
lemma walk_push (ts : Array (Positioned YamlToken)) (p : Positioned YamlToken) (k : Int) :
    sameIndentSequenceOpen (ts.push p) k =
      if p.val == .blockEntry && (p.pos.col : Int) == k then true
      else if (p.val == .key || p.val == .value) && (p.pos.col : Int) <= k then false
      else sameIndentSequenceOpen ts k := by
  unfold sameIndentSequenceOpen
  rw [Array.size_push, sameIndentSequenceOpenLoop, L4YAML.Proofs.StreamAccum.push_getElem!_top,
    walkLoop_push_below _ (Nat.le_refl _)]

lemma frameOf_seq (toks : Array (Positioned YamlToken)) {e : IndentEntry} (h : e.isSequence = true) :
    frameOf toks e = [FrameLevel.ofEntry e] := by
  unfold frameOf; simp [h]

/-- A token right of an entry's column leaves the entry's levels. -/
lemma frameOf_push_right {ts : Array (Positioned YamlToken)} {p : Positioned YamlToken} {e : IndentEntry}
    (h : e.column < (p.pos.col : Int)) : frameOf (ts.push p) e = frameOf ts e := by
  have hw : sameIndentSequenceOpen (ts.push p) e.column = sameIndentSequenceOpen ts e.column := by
    have h1 : ¬ ((p.pos.col : Int) = e.column) := by omega
    have h2 : ¬ ((p.pos.col : Int) ≤ e.column) := by omega
    rw [walk_push]; simp [h1, h2]
  unfold frameOf; rw [hw]

/-- A token that is no `-`, key or value leaves every entry's levels. -/
lemma frameOf_push_plain {ts : Array (Positioned YamlToken)} {p : Positioned YamlToken} (e : IndentEntry)
    (h : p.val ≠ .blockEntry ∧ p.val ≠ .key ∧ p.val ≠ .value) : frameOf (ts.push p) e = frameOf ts e := by
  have hw : sameIndentSequenceOpen (ts.push p) e.column = sameIndentSequenceOpen ts e.column := by
    rw [walk_push]; simp [h.1, h.2.1, h.2.2]
  unfold frameOf; rw [hw]

/-- A key or value at or left of an entry's column: the entry stands bare. -/
lemma frameOf_push_key {ts : Array (Positioned YamlToken)} {p : Positioned YamlToken} {e : IndentEntry}
    (hv : p.val = .key ∨ p.val = .value) (h : (p.pos.col : Int) ≤ e.column) :
    frameOf (ts.push p) e = [FrameLevel.ofEntry e] := by
  have hw : sameIndentSequenceOpen (ts.push p) e.column = false := by
    rw [walk_push]; rcases hv with hv | hv <;> simp [hv, h]
  unfold frameOf; rw [hw]; simp

/-- A `-` at a mapping entry's column: the sequence stands open above it. -/
lemma frameOf_push_dash {ts : Array (Positioned YamlToken)} {p : Positioned YamlToken} {e : IndentEntry}
    (hv : p.val = .blockEntry) (h : (p.pos.col : Int) = e.column) (he : e.isSequence = false) :
    frameOf (ts.push p) e = [FrameLevel.seq e.column.toNat, FrameLevel.ofEntry e] := by
  have hw : sameIndentSequenceOpen (ts.push p) e.column = true := by
    rw [walk_push]; simp [hv, h]
  unfold frameOf; rw [hw]; simp [he]

/-- An entry below the top of a monotone stack stands left of it. -/
lemma mono_lt_or_back {s : ScannerState} (hm : L4YAML.Proofs.IndentStackMono.Mono s) {e : IndentEntry}
    (he : e ∈ s.indents.toList) : e.column < s.currentIndent ∨ s.indents.back? = some e := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp he)
  by_cases hl : i + 1 < s.indents.size
  · have hlt := hm i hl
    have hle := hm.le_currentIndent _ (Array.getElem_mem hl)
    exact .inl (by omega)
  · refine .inr ?_
    rw [Array.back?_eq_getElem?, show s.indents.size - 1 = i by omega, Array.getElem?_eq_getElem hi]

/-- The innermost level is the top entry's first. -/
lemma levelsOf_head {s : ScannerState} {l : FrameLevel} {ks : List FrameLevel}
    (h : levelsOf s = l :: ks) :
    ∃ e, 1 < s.indents.size ∧ s.indents.back? = some e ∧ (frameOf s.tokens e).head? = some l := by
  have hne : s.indents.toList.drop 1 ≠ [] := fun h0 => by
    rw [levelsOf_eq_nil_iff.mpr h0] at h; cases h
  have hsz : 1 < s.indents.size := by
    rcases Nat.lt_or_ge 1 s.indents.size with hgt | hle
    · exact hgt
    · exact absurd (List.drop_eq_nil_of_le (by simpa using hle)) hne
  refine ⟨(s.indents.toList.drop 1).getLast hne, hsz, ?_, ?_⟩
  · rw [Array.back?_eq_getElem?, ← Array.getElem?_toList, List.getLast_eq_getElem]
    simp only [List.getElem_drop, List.length_drop, Array.length_toList]
    rw [List.getElem?_eq_getElem (by simp; omega)]
    congr 2; omega
  · unfold levelsOf at h
    rw [← List.dropLast_concat_getLast hne] at h
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.flatMap_cons] at h
    cases hf : frameOf s.tokens ((s.indents.toList.drop 1).getLast hne) with
    | nil => exact absurd hf (frameOf_ne_nil _ _)
    | cons a r => rw [hf] at h; simp at h; simp [h.1]

/-- A push opens the entry's levels above the stack's. -/
lemma levelsOf_push {sc t : ScannerState} {e : IndentEntry}
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc) (h : t.indents = sc.indents.push e)
    (hf : ∀ e' ∈ sc.indents.toList, frameOf t.tokens e' = frameOf sc.tokens e') :
    levelsOf t = frameOf t.tokens e ++ levelsOf sc := by
  have h_pos := h_base.size_pos
  unfold levelsOf
  rw [h, Array.toList_push, List.drop_append_of_le_length (by simp; omega)]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.flatMap_cons]
  congr 1
  exact flatMap_congr_mem _ fun e' he' => hf e' (List.mem_of_mem_drop (List.mem_reverse.mp he'))

/-- The step keeps the scanner's walk at every entry it keeps, and a new entry stands bare (item 727):
decidable on the two states. -/
@[expose] def WalkKept (s t : ScannerState) : Prop :=
  ∀ i (h : i < t.indents.size), frameOf t.tokens t.indents[i] =
    if i < s.indents.size then frameOf s.tokens t.indents[i] else [FrameLevel.ofEntry t.indents[i]]

instance (s t : ScannerState) : Decidable (WalkKept s t) := by unfold WalkKept; infer_instance

lemma levelsOf_kept {s t : ScannerState} (hi : t.indents = s.indents) (h : WalkKept s t) :
    levelsOf t = levelsOf s :=
  levelsOf_of_frames hi fun e he => by
    obtain ⟨i, hi', rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp he)
    have := h i (by rw [hi]; exact hi')
    simp only [hi, hi', ↓reduceIte] at this
    exact this

lemma levelsOf_kept_push {s t : ScannerState} {e : IndentEntry}
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase s) (hi : t.indents = s.indents.push e)
    (h : WalkKept s t) : levelsOf t = FrameLevel.ofEntry e :: levelsOf s := by
  have h_top := h s.indents.size (by rw [hi]; simp)
  simp only [hi, Array.getElem_push_eq, Nat.lt_irrefl, ↓reduceIte] at h_top
  rw [levelsOf_push h_base hi fun e' he' => by
    obtain ⟨i, hi', rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp he')
    have := h i (by rw [hi]; simp; omega)
    simp only [hi, Array.getElem_push_lt hi', hi', ↓reduceIte] at this
    exact this, h_top]
  rfl

/-- The step shuts the scanner's walk at the top entry it had and keeps it below (item 731): what the
`:` of a key at the top mapping level's column does.  Decidable on the two states. -/
@[expose] def WalkShut (s t : ScannerState) : Prop :=
  ∀ i (h : i < t.indents.size), frameOf t.tokens t.indents[i] =
    if i + 1 < s.indents.size then frameOf s.tokens t.indents[i] else [FrameLevel.ofEntry t.indents[i]]

instance (s t : ScannerState) : Decidable (WalkShut s t) := by unfold WalkShut; infer_instance

/-- The walk reads two arrays alike where their tokens act alike at the column. -/
lemma walkLoop_congr {ts us : Array (Positioned YamlToken)} {k : Int} :
    ∀ n, (∀ j, j < n →
        (us[j]!.val == .blockEntry && (us[j]!.pos.col : Int) == k) =
          (ts[j]!.val == .blockEntry && (ts[j]!.pos.col : Int) == k) ∧
        ((us[j]!.val == .key || us[j]!.val == .value) && (us[j]!.pos.col : Int) <= k) =
          ((ts[j]!.val == .key || ts[j]!.val == .value) && (ts[j]!.pos.col : Int) <= k)) →
      sameIndentSequenceOpenLoop us k n = sameIndentSequenceOpenLoop ts k n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sameIndentSequenceOpenLoop, sameIndentSequenceOpenLoop]
    dsimp only
    rw [(h n (by omega)).1, (h n (by omega)).2,
      walkLoop_congr n fun j hj => h j (by omega)]

/-- A key at or left of the column, with no `-` behind it, answers the walk no. -/
lemma walk_false_of_key {us : Array (Positioned YamlToken)} {i : Nat} {k : Int}
    (hi : i < us.size) (hk : us[i]!.val = .key) (hc : (us[i]!.pos.col : Int) ≤ k)
    (ht : ∀ j, i < j → j < us.size → us[j]!.val ≠ .blockEntry) :
    sameIndentSequenceOpen us k = false := by
  have aux : ∀ n, i + 1 + n ≤ us.size → sameIndentSequenceOpenLoop us k (i + 1 + n) = false := by
    intro n
    induction n with
    | zero => intro; simp [sameIndentSequenceOpenLoop, hk, hc]
    | succ n ih =>
      intro hn
      have hne := ht (i + 1 + n) (by omega) (by omega)
      rw [← Nat.add_assoc, sameIndentSequenceOpenLoop]
      simp [hne, ih (by omega)]
  unfold sameIndentSequenceOpen
  have := aux (us.size - (i + 1)) (by omega)
  rwa [show i + 1 + (us.size - (i + 1)) = us.size by omega] at this

open L4YAML.Proofs.ScannerPlainScalarValid (SimpleKeyPlaceholderInv) in
/-- The walk over the tokens `scanValuePrepare` leaves, in block context: the key it writes into
its slot answers no at every column at or right of it; elsewhere the walk is the one before. -/
lemma prepare_walk {u : ScannerState} (hf : u.inFlow = false)
    (hcl : u.simpleKey.possible = true → L4YAML.Proofs.StreamAccum.SavedKey.Clear (L4YAML.Proofs.DirectiveRuns.toks u.tokens) u.simpleKey.tokenIndex)
    (hph : SimpleKeyPlaceholderInv u) (c : Int) :
    sameIndentSequenceOpen (scanValuePrepare u).tokens c =
      if u.simpleKey.possible = true ∧ (u.simpleKey.pos.col : Int) ≤ c then false
      else sameIndentSequenceOpen u.tokens c := by
  by_cases hp : u.simpleKey.possible = true
  · obtain ⟨h0, h1, hp0, hp1⟩ := hph hp
    have hcl := hcl hp
    have hne : ∀ j, u.simpleKey.tokenIndex + 1 < j → j < u.tokens.size → u.tokens[j]!.val ≠ .blockEntry := by
      intro j hj hj' he
      apply hcl.2
      refine List.mem_iff_getElem.mpr ⟨j - (u.simpleKey.tokenIndex + 2), by simp; omega, ?_⟩
      rw [List.getElem_drop]
      rw [getElem!_pos u.tokens j hj'] at he
      simpa [L4YAML.Proofs.DirectiveRuns.toks, show u.simpleKey.tokenIndex + 2 + (j - (u.simpleKey.tokenIndex + 2)) = j by omega] using he
    have key : ∀ ts : Array (Positioned YamlToken), ts.size = u.tokens.size →
        (∀ j, j ≠ u.simpleKey.tokenIndex → j ≠ u.simpleKey.tokenIndex + 1 → ts[j]! = u.tokens[j]!) →
        (ts[u.simpleKey.tokenIndex]!.val == .blockEntry) = false →
        (ts[u.simpleKey.tokenIndex]!.val == .key) = false →
        (ts[u.simpleKey.tokenIndex]!.val == .value) = false →
        ts[u.simpleKey.tokenIndex + 1]! = ⟨u.simpleKey.pos, .key, u.simpleKey.pos⟩ →
        sameIndentSequenceOpen ts c =
          if u.simpleKey.possible = true ∧ (u.simpleKey.pos.col : Int) ≤ c then false
          else sameIndentSequenceOpen u.tokens c := by
      intro ts hsz hoth hb hk hv hkey
      by_cases hc : (u.simpleKey.pos.col : Int) ≤ c
      · rw [if_pos ⟨hp, hc⟩]
        refine walk_false_of_key (i := u.simpleKey.tokenIndex + 1) (by omega) (by rw [hkey]) (by rw [hkey]; exact hc) ?_
        intro j hj hj'
        rw [hoth j (by omega) (by omega)]
        exact hne j hj (by omega)
      · rw [if_neg (fun h => hc h.2)]
        unfold sameIndentSequenceOpen
        rw [hsz]
        refine walkLoop_congr _ fun j _ => ?_
        by_cases e0 : j = u.simpleKey.tokenIndex
        · subst e0
          rw [getElem!_pos u.tokens _ h0, hp0 h0]
          rw [hb, hk, hv]
          exact ⟨rfl, rfl⟩
        by_cases e1 : j = u.simpleKey.tokenIndex + 1
        · subst e1
          rw [hkey, getElem!_pos u.tokens _ h1, hp1 h1]
          have hd : decide ((u.simpleKey.pos.col : Int) ≤ c) = false := by simpa using hc
          show ((YamlToken.key == YamlToken.blockEntry) && _) = _ ∧
            (((YamlToken.key == YamlToken.key) || (YamlToken.key == YamlToken.value)) &&
              decide ((u.simpleKey.pos.col : Int) ≤ c)) = _
          rw [hd]
          exact ⟨rfl, rfl⟩
        rw [hoth j e0 e1]
        exact ⟨rfl, rfl⟩
    unfold scanValuePrepare
    simp only [hp, hf, Bool.not_false, ↓reduceIte]
    split
    · refine (key ((u.tokens.setIfInBounds u.simpleKey.tokenIndex
          ⟨u.simpleKey.pos, .blockMappingStart, u.simpleKey.pos⟩).setIfInBounds (u.simpleKey.tokenIndex + 1)
          ⟨u.simpleKey.pos, .key, u.simpleKey.pos⟩) (by simp only [Array.size_setIfInBounds])
        (fun j e0 e1 => ?_) ?_ ?_ ?_ ?_).trans (by simp [hp])
      · rw [L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_ne (Ne.symm e1), L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_ne (Ne.symm e0)]
      · rw [L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_ne (by omega), L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_self h0]; rfl
      · rw [L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_ne (by omega), L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_self h0]; rfl
      · rw [L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_ne (by omega), L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_self h0]; rfl
      · rw [L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_self (by simpa using h1)]
    · refine (key (u.tokens.setIfInBounds (u.simpleKey.tokenIndex + 1)
          ⟨u.simpleKey.pos, .key, u.simpleKey.pos⟩) (by simp only [Array.size_setIfInBounds])
        (fun j e0 e1 => ?_) ?_ ?_ ?_ ?_).trans (by simp [hp])
      · rw [L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_ne (Ne.symm e1)]
      · rw [L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_ne (by omega), getElem!_pos u.tokens _ h0, hp0 h0]; rfl
      · rw [L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_ne (by omega), getElem!_pos u.tokens _ h0, hp0 h0]; rfl
      · rw [L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_ne (by omega), getElem!_pos u.tokens _ h0, hp0 h0]; rfl
      · rw [L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_self h1]
  · have hp' : u.simpleKey.possible = false := by simpa using hp
    rw [if_neg (fun h => hp h.1)]
    unfold scanValuePrepare
    simp only [hp', hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · unfold pushMappingIndent
      split
      · simp only [ScannerState.emit]
        rw [walk_push]; simp
      · rfl

open L4YAML.Proofs.ScannerPlainScalarValid (SimpleKeyPlaceholderInv) in
/-- **The walk behind a block `:`** (item 733): the `.value` token answers no at every column at or
right of the cursor's, the key written into its slot at every column at or right of the key's;
elsewhere the walk is the one before. -/
lemma scanValue_walk {s t : ScannerState} (hv : scanValue s = .ok t) (hf : s.inFlow = false)
    (hr : L4YAML.Proofs.StreamAccum.SavedKey.Ready s) (hph : SimpleKeyPlaceholderInv s) (c : Int) :
    sameIndentSequenceOpen t.tokens c =
      if (s.col : Int) ≤ c then false
      else if (scanValueClearKey s).simpleKey.possible = true ∧
          ((scanValueClearKey s).simpleKey.pos.col : Int) ≤ c then false
      else sameIndentSequenceOpen s.tokens c := by
  obtain ⟨hcol, hind, hfl, hpos, -⟩ := L4YAML.Proofs.PreprocessIndentStable.scanValueClearKey_fields s
  have htok : (scanValueClearKey s).tokens = s.tokens := (L4YAML.Proofs.StreamAccum.scanValueClearKey_sameLine_reads s).2.2.1
  have hkey : (scanValueClearKey s).simpleKey.possible = true →
      (scanValueClearKey s).simpleKey = s.simpleKey := by
    intro hp
    unfold scanValueClearKey at hp ⊢
    repeat' split
    all_goals first | rfl | simp_all
  have hpw := prepare_walk (u := scanValueClearKey s) (by rw [hfl]; exact hf)
    (fun hp => by
      have := hkey hp
      rw [htok, this]
      exact hr.1 (by rw [← this]; exact hp))
    (fun hp => by
      have hk := hkey hp
      rw [hk] at hp
      have := hph hp
      rw [htok, hk]
      exact this) c
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ hv]
  simp only [ScannerState.emit]
  rw [walk_push, hpw, htok]
  have hpc : ((scanValuePrepare (scanValueClearKey s)).currentPos.col : Int) = s.col := by
    have : (scanValuePrepare (scanValueClearKey s)).currentPos = (scanValueClearKey s).currentPos := by
      unfold scanValuePrepare pushMappingIndent
      repeat' split
      all_goals rfl
    rw [this, hpos]; rfl
  simp only [hpc]
  by_cases hc : (s.col : Int) ≤ c
  · simp [hc]
  · simp [hc]

/-- Where a block `:` shuts the walk at the top level: the `:` at the top level's column, or its
key there.  Decidable on the preprocessed state. -/
@[expose] def ColonShut (s : ScannerState) : Prop :=
  (s.col : Int) ≤ s.currentIndent ∨
    ((scanValueClearKey s).simpleKey.possible = true ∧
      ((scanValueClearKey s).simpleKey.pos.col : Int) = s.currentIndent)

instance (s : ScannerState) : Decidable (ColonShut s) := by unfold ColonShut; infer_instance

/-- The stack `scanValue` leaves: the one it had, or one more mapping entry, at the cursor's column
or at the key's. -/
lemma scanValue_indents_shape {s t : ScannerState} (hv : scanValue s = .ok t) :
    t.indents = s.indents ∨ ∃ k : Nat, t.indents = s.indents.push { column := (k : Int), isSequence := false } ∧
      (k = s.col ∨ ((scanValueClearKey s).simpleKey.possible = true ∧
        k = (scanValueClearKey s).simpleKey.pos.col)) := by
  obtain ⟨hcol, hind, -⟩ := L4YAML.Proofs.PreprocessIndentStable.scanValueClearKey_fields s
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_indents_eq hv]
  unfold scanValuePrepare
  split
  · rename_i hp
    split
    · split
      · exact .inr ⟨_, by rw [hind], .inr ⟨hp, rfl⟩⟩
      · exact .inl hind
    · exact .inl hind
  · split
    · exact .inl hind
    · split
      · unfold pushMappingIndent
        split
        · exact .inr ⟨_, by simp only [ScannerState.emit]; rw [hind, hcol], .inl rfl⟩
        · exact .inl hind
      · exact .inl hind

open L4YAML.Proofs.ScannerPlainScalarValid (SimpleKeyPlaceholderInv) in
/-- **What a block `:` does to the levels' walk** (item 733), off the scanner's own invariants: the
entry it pushes stands bare; the top entry stands bare on `ColonShut` and reads as before off it; the
entries below read as before. -/
lemma scanValue_frames {s t : ScannerState} (hv : scanValue s = .ok t) (hf : s.inFlow = false)
    (hr : L4YAML.Proofs.StreamAccum.SavedKey.Ready s) (hph : SimpleKeyPlaceholderInv s)
    (hm : L4YAML.Proofs.IndentStackMono.Mono s) (hfl : s.currentIndent ≤ (s.col : Int))
    (hkt : (scanValueClearKey s).simpleKey.possible = true →
      s.currentIndent ≤ ((scanValueClearKey s).simpleKey.pos.col : Int)) :
    (ColonShut s → WalkShut s t) ∧ (¬ ColonShut s → WalkKept s t) := by
  have hw := scanValue_walk hv hf hr hph
  have bare : ∀ (e : IndentEntry) (toks : Array (Positioned YamlToken)),
      (e.isSequence = false → sameIndentSequenceOpen toks e.column = false) →
      frameOf toks e = [FrameLevel.ofEntry e] := by
    intro e toks h
    unfold frameOf
    cases hs : e.isSequence with
    | true => simp
    | false => simp [h hs]
  have same : ∀ (e : IndentEntry),
      (e.isSequence = false → sameIndentSequenceOpen t.tokens e.column = sameIndentSequenceOpen s.tokens e.column) →
      frameOf t.tokens e = frameOf s.tokens e := by
    intro e h
    unfold frameOf
    cases hs : e.isSequence with
    | true => simp
    | false => simp [h hs]
  -- the entries of the stack it had
  have old : ∀ i (h : i < s.indents.size) (h' : i < t.indents.size), t.indents[i] = s.indents[i] := by
    intro i h h'
    rcases scanValue_indents_shape hv with e | ⟨k, e, -⟩
    · simp [e]
    · simp only [e]; rw [Array.getElem_push_lt h]
  have below : ∀ i (h : i + 1 < s.indents.size), (s.indents[i]'(by omega)).column < s.currentIndent := by
    intro i h
    have h1 := hm i h
    have h2 := hm.le_currentIndent _ (Array.getElem_mem (i := i + 1) h)
    omega
  have top : ∀ i (h : i < s.indents.size), i + 1 = s.indents.size → (s.indents[i]).column = s.currentIndent := by
    intro i h he
    have hb : s.indents.back? = some s.indents[i] := by
      rw [Array.back?_eq_getElem?, show s.indents.size - 1 = i by omega, Array.getElem?_eq_getElem h]
    simp [ScannerState.currentIndent, hb]
  have pushed : ∀ i (h : i < t.indents.size), ¬ i < s.indents.size →
      frameOf t.tokens t.indents[i] = [FrameLevel.ofEntry t.indents[i]] := by
    intro i h hn
    rcases scanValue_indents_shape hv with e | ⟨k, e, hk⟩
    · rw [e] at h; exact absurd h hn
    · have hi : i = s.indents.size := by rw [e, Array.size_push] at h; omega
      have he : t.indents[i] = { column := (k : Int), isSequence := false } := by
        simp only [e]; subst hi; simp
      rw [he]
      refine bare _ _ fun _ => ?_
      rw [hw]
      rcases hk with rfl | ⟨hp, rfl⟩
      · simp
      · by_cases hc : (s.col : Int) ≤ ((scanValueClearKey s).simpleKey.pos.col : Int)
        · simp [hc]
        · simp [hc, hp]
  have lower : ∀ i (h : i + 1 < s.indents.size) (h' : i < t.indents.size),
      frameOf t.tokens t.indents[i] = frameOf s.tokens t.indents[i] := by
    intro i h h'
    rw [old i (by omega) h']
    refine same _ fun _ => ?_
    have hlt := below i h
    rw [hw, if_neg (by omega), if_neg (fun hh => by have := hkt hh.1; omega)]
  constructor
  · intro hs i h
    by_cases h1 : i + 1 < s.indents.size
    · rw [if_pos h1]; exact lower i h1 h
    · rw [if_neg h1]
      by_cases h2 : i < s.indents.size
      · rw [old i h2 h]
        refine bare _ _ fun _ => ?_
        have ht := top i h2 (by omega)
        rw [hw, ht]
        rcases hs with hs | ⟨hp, hk⟩
        · simp [hs]
        · by_cases hc : (s.col : Int) ≤ s.currentIndent
          · simp [hc]
          · simp [hc, hp, hk]
      · exact pushed i h h2
  · intro hs i h
    by_cases h2 : i < s.indents.size
    · rw [if_pos h2]
      by_cases h1 : i + 1 < s.indents.size
      · exact lower i h1 h
      · rw [old i h2 h]
        refine same _ fun _ => ?_
        have ht := top i h2 (by omega)
        have hc : ¬ (s.col : Int) ≤ s.currentIndent := fun hc => hs (.inl hc)
        rw [hw, ht, if_neg hc, if_neg (fun hh => hs (.inr ⟨hh.1, by have := hkt hh.1; omega⟩))]
    · rw [if_neg h2]; exact pushed i h h2

/-- What a `:` step owes the scanner's walk (items 727, 731, 733): `WalkShut` on `ColonShut`,
`WalkKept` off it.  PAID by `colonWalk_of_step`. -/
@[expose] def ColonWalk (s_prep s' : ScannerState) : Prop :=
  if ColonShut s_prep then WalkShut s_prep s' else WalkKept s_prep s'

instance (s t : ScannerState) : Decidable (ColonWalk s t) := by unfold ColonWalk; infer_instance

/-- `scanValueClearKey` keeps a key it leaves possible. -/
lemma clearKey_possible {s : ScannerState} (hp : (scanValueClearKey s).simpleKey.possible = true) :
    (scanValueClearKey s).simpleKey = s.simpleKey := by
  unfold scanValueClearKey at hp ⊢
  repeat' split
  all_goals first | rfl | simp_all

lemma ColonWalk.kept {s t : ScannerState} (h : ColonWalk s t) (hr : s.currentIndent < (s.col : Int))
    (hk : s.simpleKey.possible = true → s.currentIndent < (s.simpleKey.pos.col : Int)) : WalkKept s t := by
  unfold ColonWalk at h
  rw [if_neg] at h
  · exact h
  · rintro (hc | ⟨hp, hc⟩)
    · omega
    · have he := clearKey_possible hp
      rw [he] at hp hc
      have := hk hp; omega

lemma ColonWalk.shut_at {s t : ScannerState} (h : ColonWalk s t) (h_at : (s.col : Int) ≤ s.currentIndent) :
    WalkShut s t := by
  unfold ColonWalk at h
  rwa [if_pos (.inl h_at)] at h

/-- No `?` pending on another line clears the `:`'s key (item 747): none pending off the cursor's line,
or the key saved neither at the `:` nor on the `?`'s line.  Fields of the scanner's state. -/
@[expose] def KeyKept (s : ScannerState) : Prop :=
  ∀ l, s.explicitKeyLine = some l →
    l = s.line ∨ (s.simpleKey.pos.offset ≠ s.offset ∧ s.simpleKey.pos.line ≠ l)

lemma KeyKept.clearKey {s : ScannerState} (h : KeyKept s) : scanValueClearKey s = s := by
  unfold scanValueClearKey
  cases h_e : s.explicitKeyLine with
  | none => rfl
  | some l =>
    rcases h l h_e with h | ⟨h1, h2⟩
    · simp [h]
    · simp [h1, h2]

lemma ColonWalk.shut_key {s t : ScannerState} (h : ColonWalk s t) (hp : s.simpleKey.possible = true)
    (h_at : (s.simpleKey.pos.col : Int) = s.currentIndent)
    (h_nek : KeyKept s) : WalkShut s t := by
  have h_id : scanValueClearKey s = s := h_nek.clearKey
  unfold ColonWalk at h
  rwa [if_pos (.inr (by rw [h_id]; exact ⟨hp, h_at⟩))] at h

/-- Under a mapping level at the top, every level stands left of the stack's top. -/
lemma levelsOf_tail_lt {s : ScannerState} (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase s)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono s) {l0 l : FrameLevel} {ks : List FrameLevel}
    (h : levelsOf s = l0 :: ks) (h0 : l0.isSeq = false) (hl : l ∈ ks) : (l.width : Int) < s.currentIndent := by
  obtain ⟨e, hsz, hb, -⟩ := levelsOf_head h
  have hbk : s.indents[s.indents.size - 1]'(by omega) = e := by
    rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem (by omega)] at hb; exact Option.some.inj hb
  have hpush : s.indents = ({ s with indents := s.indents.pop } : ScannerState).indents.push e := by
    refine Array.ext (by simp; omega) fun i h1 _ => ?_
    by_cases hi : i < s.indents.size - 1
    · simp [Array.getElem_push, hi]
    · have : i = s.indents.size - 1 := by omega
      subst this; simp [Array.getElem_push, hbk]
  have hbt : L4YAML.Proofs.IndentStackBase.SentinelBase { s with indents := s.indents.pop } := by
    unfold L4YAML.Proofs.IndentStackBase.SentinelBase at h_base ⊢
    rw [Array.getElem?_eq_getElem (by omega)] at h_base
    rw [Array.getElem?_eq_getElem (by simp; omega)]
    simpa [Array.getElem_pop] using h_base
  have hmt : L4YAML.Proofs.IndentStackMono.Mono { s with indents := s.indents.pop } := fun i hi => by
    have hi' : i + 1 < s.indents.size := by simp at hi; omega
    simpa [Array.getElem_pop] using h_mono i hi'
  rw [levelsOf_push hbt hpush fun _ _ => rfl] at h
  have hks : ks = levelsOf { s with indents := s.indents.pop } := by
    unfold frameOf at h
    split at h
    · simp only [List.cons_append, List.cons.injEq] at h
      rw [← h.1] at h0; cases h0
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact h.2.symm
  rw [hks] at hl
  have h1 := levelsOf_width_le hbt hmt hl
  have h2 := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last
    (s := { s with indents := s.indents.pop }) (by simp; omega)
  have h3 := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last (s := s) (by omega)
  have h4 := h_mono (s.indents.size - 2) (by omega)
  simp only [Array.size_pop, Array.getElem_pop] at h2
  have e1 : s.indents.size - 1 - 1 = s.indents.size - 2 := by omega
  have e2 : s.indents.size - 2 + 1 = s.indents.size - 1 := by omega
  simp only [e1] at h2
  simp only [e2] at h4
  omega

open L4YAML.Proofs.PendingKeySound in
/-- The frames ride a `?` at a mapping level, opened or stood on: its bit up or down. -/
lemma TResumeFrames.ridePend {P : SurfPos → List Event → Prop} {s' s : ScannerState} {k : Nat}
    {L : List FrameLevel}
    (hm : ∀ i e, Marked s' i e → Marked s i e ∨ i + 1 = s'.indents.size)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase s') (h_mono : L4YAML.Proofs.IndentStackMono.Mono s')
    (h_lv : levelsOf s' = FrameLevel.map k :: L) {sp : SurfPos} {ev : List Event}
    (h : TResumeFrames P (FrameLevel.pending k :: L.map (markPend s.indents s.pendingKeys)) sp ev) :
    TResumeFrames P (pendLevels s') sp ev := by
  rw [pendLevels_of_eq h_lv]
  refine h.unpend (.cons ?_ (unpend_map_mem _ fun l hl _ hp => ?_))
  · cases hp : pendAt s'.indents s'.pendingKeys k
    · exact .inr (by simp [markPend, hp])
    · exact .inl (by simp [markPend, hp])
  · rcases pendAt_of_marked_top hm _ hp with h1 | ⟨e, he, hc⟩
    · exact h1
    · have h2 := levelsOf_tail_lt h_base h_mono h_lv rfl hl
      have h3 : s'.currentIndent = e.column := by unfold ScannerState.currentIndent; rw [he]
      omega

/-- A content dispatch leaves the levels: it writes one node token and no entry. -/
lemma levelsOf_dispatchContent {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent s c = .ok s') : levelsOf s' = levelsOf s :=
  levelsOf_congr (L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents h) fun _ =>
    L4YAML.Proofs.StreamAccum.ValueTail.content_walk h

open L4YAML.Proofs.PendingKeySound in
/-- Setting the document flags marks nothing. -/
lemma marksLe_ad (s : ScannerState) : MarksLe (if s.allowDirectives then
    { s with allowDirectives := false, documentEverStarted := true } else s) s :=
  .of_eq (by split <;> rfl) (by split <;> rfl)

open L4YAML.Proofs.PendingKeySound in
/-- A content step marks no slot. -/
lemma ContentStep.marksLe {sc s_prep s' : ScannerState} {c : Char}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) (h_c : ContentStep s_prep s' c) :
    MarksLe s' sc :=
  ((MarksLe.of_eq (L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents h_c.2.2)
    (dispatchContent_pendingKeys h_c.2.2)).trans (marksLe_ad _)).trans (preprocess_marksLe h_pre)

open L4YAML.Proofs.PendingKeySound in
/-- A content step marks no slot of its preprocessed state. -/
lemma ContentStep.marksLe_prep {s_prep s' : ScannerState} {c : Char} (h_c : ContentStep s_prep s' c) :
    MarksLe s' s_prep :=
  (MarksLe.of_eq (L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents h_c.2.2)
    (dispatchContent_pendingKeys h_c.2.2)).trans (marksLe_ad _)

/-- `TDepth0` with its frames: the same park, each conclusion closing into the open levels of `sc`
(`TResumeFrames` over `levelsOf sc`) in place of the stream; where directives are allowed (the seed,
behind `...`) no level is open. -/
@[expose] def TFrames0 (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ b sp_block sp_scan ev_c ev_o p, TSLYamlStream sp_start sc sp_block ev_c ev_o p ∧
    TPendingNodeF (TResumeFrames (TDocStream sp_start sc) (pendLevels sc)) sp_start sc b sp_block sp_scan
      ev_c ev_o p ∧ ScannerSurfCorr sc sp_scan ∧ (b = true → sc.directivesPresent = true) ∧
    (sc.allowDirectives = true → levelsOf sc = []) ∧
    L4YAML.Proofs.IndentStackBase.SentinelBase sc ∧ L4YAML.Proofs.IndentStackMono.Mono sc ∧
    (sc.col = 0 → sc.simpleKeyAllowed = true)

/-- `TFrames0` behind a step from `s₀`, its `[206]` premise still read at `s₀`: what a producer
concludes off the step's parts; the fold, which holds the whole step, reads it at `sc`
(`TFrames0At.back`). -/
@[expose] def TFrames0At (sp_start : SurfPos) (s₀ sc : ScannerState) : Prop :=
  ∃ b sp_block sp_scan ev_c ev_o p, TSLYamlStream sp_start sc sp_block ev_c ev_o p ∧
    TPendingNodeF (TResumeFrames (TDocStream sp_start s₀) (pendLevels sc)) sp_start sc b sp_block sp_scan
      ev_c ev_o p ∧ ScannerSurfCorr sc sp_scan ∧ (b = true → sc.directivesPresent = true) ∧
    (sc.allowDirectives = true → levelsOf sc = []) ∧
    L4YAML.Proofs.IndentStackBase.SentinelBase sc ∧ L4YAML.Proofs.IndentStackMono.Mono sc ∧
    (sc.col = 0 → sc.simpleKeyAllowed = true)

lemma TFrames0At.back {sp_start : SurfPos} {s₀ sc : ScannerState}
    (h_back : ∀ e, ForbiddenFree.DocFree sc e → ForbiddenFree.DocFree s₀ e)
    (h : TFrames0At sp_start s₀ sc) : TFrames0 sp_start sc := by
  obtain ⟨b, sp_block, sp_scan, ev_c, ev_o, p, hS, hP, h⟩ := h
  exact ⟨b, sp_block, sp_scan, ev_c, ev_o, p, hS,
    hP.imp (fun _ _ x => x.imp (fun _ _ y hd => y (h_back _ hd))), h⟩

lemma TFrames0At.back_step {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h_ok : scanNextToken sc = .ok (some s'))
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hnb : s_prep.col = 0 → atDocumentBoundary s_prep = false)
    (h : TFrames0At sp_start sc s') : TFrames0 sp_start s' := by
  obtain ⟨_, _, _, _, _, _, _, _, h_corr, _⟩ := id hT
  exact h.back (docFree_back h_corr h_ok h_pre hnb)

/-- A block-context content step that ends at a line's start (a block scalar) re-arms the simple key. -/
lemma lineStart_of_content {sc s_prep s' : ScannerState} {c : Char} (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) : s'.col = 0 → s'.simpleKeyAllowed = true := by
  intro hz
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  rcases L4YAML.Proofs.LineOpenGuard.dispatchContent_arm_or_col_any
    (by unfold ScannerState.inFlow; split <;> simp [h_fl])
    (by have hp := L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre; split <;> exact hp) h_c.2.1 h_c.2.2 with h | h
  · exact h.1
  · omega

/-- A content step that lands right of the top level keeps the levels: the preprocess popped nothing
(`preprocess_indents_or_underIndent`) and the content dispatch writes no level. -/
lemma levelsOf_content_of_right {sc s_prep s' : ScannerState} {c : Char}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_right : s_prep.currentIndent < (s_prep.col : Int)) :
    levelsOf s' = levelsOf sc := by
  have h1 : s_prep.indents = sc.indents := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 h_c.not_boundary) h_pre with h | h
    · exact h
    · omega
  have h2 := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents h_c.2.2
  have h3 : (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).indents = s_prep.indents := by
    split <;> rfl
  refine levelsOf_congr (by rw [h2, h3, h1]) fun k => ?_
  rw [L4YAML.Proofs.StreamAccum.ValueTail.content_walk h_c.2.2,
    show (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).tokens = s_prep.tokens by
      split <;> rfl,
    L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk h_pre]

/-- **The content step off the frames' depth-0 state**: the node parks behind the content with the
same levels below it; the rest is `ContentResidue`, or the content landed at or left of the top
level (a sibling or a dedent: the preprocess may have popped levels). -/
lemma content_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) :
    TFrames0At sp_start sc s' ∨ ContentResidue sp_start sc s_prep c ∨ (s_prep.col : Int) ≤ s_prep.currentIndent := by
  by_cases h_left : (s_prep.col : Int) ≤ s_prep.currentIndent
  · exact .inr (.inr h_left)
  have h_right : s_prep.currentIndent < (s_prep.col : Int) := by omega
  have h_lv := levelsOf_content_of_right h_pre h_c h_right
  obtain ⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, h_bdp, h_e, h_base, h_mono, h_ls⟩ := hT
  rcases content_of_park hS hP h_corr h_bdp
    (fun hd sp e h => by rw [pendLevels_nil (h_e hd)]; exact .bottom _ _ h) (fun _ _ h => h.close) h0 h_pre h_c h_base h_mono with
    ⟨sp_a, ev', hS', hP', hcorr'⟩ | h
  · refine .inl ⟨false, _, sp_a, _, _, _, hS', hP'.imp fun _ _ x => x.ride (h_c.marksLe h_pre) h_lv, hcorr', nofun, fun hd => ?_,
      L4YAML.Proofs.IndentStackBase.dispatchContent_base h_c.2.2
        ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq (by split <;> rfl)),
      L4YAML.Proofs.IndentStackMono.dispatchContent_mono h_c.2.2
        ((L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).of_indents_eq (by split <;> rfl)),
      lineStart_of_content h0 h_pre h_c⟩
    have := (L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_c.2.2).trans
      (allowDirectives_update_false _)
    rw [this] at hd; cases hd
  · exact .inr (.inl h)

lemma realPrev_push_real {ts : Array (Positioned YamlToken)} {p : Positioned YamlToken}
    (h_ph : p.val ≠ .placeholder) (h_prop : p.val.isNodeProperty = false) :
    (∃ i, prevRealIdx? (ts.push p) (ts.push p).size = some i ∧ (ts.push p)[i]!.val.isNodeProperty = false) := by
  refine ⟨ts.size, ?_, ?_⟩
  · rw [Array.size_push]
    unfold prevRealIdx?
    rw [ite_eq_right (by
      rw [getElem!_pos _ ts.size (by simp [Array.size_push])]
      simp [Array.getElem_push, h_ph])]
  · rw [getElem!_pos _ ts.size (by simp [Array.size_push])]
    simpa [Array.getElem_push] using h_prop

lemma realPrev_push_placeholder {ts : Array (Positioned YamlToken)}
    {p : Positioned YamlToken} (h_ph : p.val = .placeholder)
    (h : (∃ i, prevRealIdx? ts ts.size = some i ∧ ts[i]!.val.isNodeProperty = false)) : (∃ i, prevRealIdx? (ts.push p) (ts.push p).size = some i ∧ (ts.push p)[i]!.val.isNodeProperty = false) := by
  obtain ⟨i, h_i, h_prop⟩ := h
  have hi : i < ts.size := L4YAML.Proofs.StreamAccum.prevRealIdx?_lt h_i
  refine ⟨i, ?_, ?_⟩
  · rw [Array.size_push]
    unfold prevRealIdx?
    rw [ite_eq_left (by
      rw [getElem!_pos _ ts.size (by simp [Array.size_push])]
      simp [Array.getElem_push, h_ph])]
    rw [L4YAML.Proofs.StreamAccum.prevRealIdx?_push ts.size (Nat.le_refl _)]
    exact h_i
  · rw [getElem!_pos _ i (by simp [Array.size_push]; omega), Array.getElem_push_lt hi,
      ← getElem!_pos ts i hi]
    exact h_prop

/-- `RealPrev` across preprocessing, as `preprocess_danglingPred`. -/
lemma preprocess_realPrev {sc s_prep : ScannerState} {c : Char}
    (h_pred : (∃ i, prevRealIdx? sc.tokens sc.tokens.size = some i ∧ sc.tokens[i]!.val.isNodeProperty = false))
    (h : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    (∃ i, prevRealIdx? s_prep.tokens s_prep.tokens.size = some i ∧ s_prep.tokens[i]!.val.isNodeProperty = false) := by
  obtain ⟨s_u, s_skip, hsk, h_save, h_cases⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have h_tok_skip : s_skip.tokens = sc.tokens :=
    L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_tokens sc s_skip hsk
  have h_u : (∃ i, prevRealIdx? s_u.tokens s_u.tokens.size = some i ∧ s_u.tokens[i]!.val.isNodeProperty = false) := by
    rcases h_cases with rfl | rfl
    · rw [h_tok_skip]; exact h_pred
    · show (∃ i, prevRealIdx? (unwindIndents s_skip (s_skip.col : Int)).tokens (unwindIndents s_skip (s_skip.col : Int)).tokens.size = some i ∧ (unwindIndents s_skip (s_skip.col : Int)).tokens[i]!.val.isNodeProperty = false)
      rcases L4YAML.Proofs.StreamAccum.unwindIndents_tokens_shape s_skip (s_skip.col : Int) with hq | ⟨ts, p, hp, hv⟩
      · rw [hq, h_tok_skip]; exact h_pred
      · rw [hp]
        exact realPrev_push_real (by rw [hv]; nofun) (by rw [hv]; rfl)
  rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_tokens]
  rcases L4YAML.Proofs.StreamAccum.saveSimpleKey_tokens_shape s_u with hq | ⟨p, hph, hq⟩
  · rw [hq]; exact h_u
  · rw [hq]
    exact realPrev_push_placeholder hph (realPrev_push_placeholder hph h_u)

/-- **The dangling reading of a body, whatever its predecessor offers** (item 712).  A scalar or
    collection start pushed at an open level's column is §9.2-dangling behind any real token that is
    no property: the predecessor's slot is read only for a run that is neither body nor property
    (`a:⏎b`, the `b`). -/
lemma danglingPark_of_dispatch_body {s s' : ScannerState} {c : Char}
    (hok : scanNextToken_dispatchContent s c = .ok s')
    (h_amp : c ≠ '&') (h_bang : c ≠ '!')
    (h_noflow : s'.inFlow = false)
    (h_prev : (∃ i, prevRealIdx? s.tokens s.tokens.size = some i ∧ s.tokens[i]!.val.isNodeProperty = false))
    (h_op : (s.indents.any fun e => e.column == (s.col : Int)) = true) :
    danglingNodePos? s' = some s.currentPos := by
  obtain ⟨i, h_i, h_iprop⟩ := h_prev
  obtain ⟨t, h_body, h_tok⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push hok h_amp h_bang
  have h_run : trailingNodeRun? s'.tokens = some (s.tokens.size, some i) := by
    rw [h_tok]; exact L4YAML.Proofs.StreamAccum.trailingNodeRun?_push_node (.inl h_body) h_i h_iprop
  have h_at : s'.tokens[s.tokens.size]! = { pos := s.currentPos, val := t } := by
    rw [h_tok, getElem!_pos _ (s.tokens.size) (by simp only [Array.size_push]; omega)]
    simp [Array.getElem_push]
  have h_ind : s'.indents = s.indents :=
    L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hok
  unfold danglingNodePos?
  rw [h_noflow]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [h_run]
  simp only [h_at, h_body, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, h_ind]
  show (if (s.indents.any fun e => e.column == (s.col : Int)) then some s.currentPos
        else match crossedPropsExcessPos? s'.tokens with
          | some q => some q
          | none => runLineCrossDanglingPos? s'.tokens s.indents) = some s.currentPos
  rw [h_op]
  rfl

/-- **A body pushed behind a property on an earlier line is the crossing** (item 751), where the
    park's own block has none: `k: &x⏎a` reads the pushed body's position. -/
lemma runLineCrossPos?_push_body_crossed {ts : Array (Positioned YamlToken)}
    {p : Positioned YamlToken} {i : Nat}
    (hb : p.val.isNodeBody = true)
    (hprev : prevRealIdx? ts ts.size = some i)
    (hiprop : ts[i]!.val.isNodeProperty = true)
    (hline : ts[i]!.pos.line < p.pos.line)
    (hpark : runLineCrossPos? ts = none) :
    runLineCrossPos? (ts.push p) = some p.pos := by
  have hph : (p.val == YamlToken.placeholder) = false := by
    cases hv : p.val <;> simp_all [YamlToken.isNodeBody]
  have hp : p.val.isNodeProperty = false := by
    cases hv : p.val <;> simp_all [YamlToken.isNodeBody, YamlToken.isNodeProperty]
  have hi : i < ts.size := L4YAML.Proofs.StreamAccum.prevRealIdx?_lt hprev
  have hget : (ts.push p)[ts.size]! = p := by simp [Array.getElem_push]
  have hlast : prevRealIdx? (ts.push p) (ts.push p).size = some ts.size := by
    have hsz' : (ts.push p).size = ts.size + 1 := Array.size_push ..
    rw [hsz']
    show (if (ts.push p)[ts.size]!.val == .placeholder then
            prevRealIdx? (ts.push p) ts.size else some ts.size) = some ts.size
    rw [hget, hph]; rfl
  have hpred : prevRealIdx? (ts.push p) ts.size = some i := by
    rw [L4YAML.Proofs.StreamAccum.prevRealIdx?_push ts.size (by omega)]; exact hprev
  have hloop : propsBlockLineCrossLoop (ts.push p) ts.size
      = propsBlockLineCrossLoop ts (i + 1) := by
    have hcongr : propsBlockLineCrossLoop (ts.push p) (i + 1)
        = propsBlockLineCrossLoop ts (i + 1) :=
      L4YAML.Proofs.StreamAccum.propsBlockLineCrossLoop_congr_below _ (fun j hj => L4YAML.Proofs.StreamAccum.push_getElem!_below j (by omega))
    by_cases hii : i + 1 = ts.size
    · rw [← hii]; exact hcongr
    · have hgap : ∀ m, i < m → m < ts.size →
          ((ts.push p)[m]!.val == YamlToken.placeholder) = true := by
        intro m him hms
        rw [L4YAML.Proofs.StreamAccum.push_getElem!_below m hms]
        exact L4YAML.Proofs.StreamAccum.prevRealIdx?_gap hprev m him hms
      rw [L4YAML.Proofs.StreamAccum.propsBlockLineCrossLoop_skip_gap ts.size (by omega) hgap]
      exact hcongr
  have hq : propsBlockLineCrossLoop ts (i + 1) = none := by
    rw [← hpark]
    unfold runLineCrossPos?
    rw [hprev]
    simp only [hiprop, ↓reduceIte]
  unfold runLineCrossPos?
  rw [hlast]
  simp only [hget, hp, hb, Bool.false_eq_true, ↓reduceIte, hloop, hq, hpred,
    L4YAML.Proofs.StreamAccum.push_getElem!_below i hi, hiprop, hline, Bool.true_and, decide_true]

/-- Behind a property the trailing run starts at a property (item 751). -/
lemma trailingNodeRun?_onProp_start {ts : Array (Positioned YamlToken)} {i : Nat}
    (hprev : prevRealIdx? ts ts.size = some i)
    (hiprop : ts[i]!.val.isNodeProperty = true) :
    ∃ st pred, trailingNodeRun? ts = some (st, pred) ∧ ts[st]!.val.isNodeProperty = true := by
  unfold trailingNodeRun?
  rw [hprev]
  simp only [hiprop, ↓reduceIte]
  cases hj : prevRealIdx? ts i with
  | none => exact ⟨i, _, rfl, hiprop⟩
  | some j =>
    by_cases hjp : ts[j]!.val.isNodeProperty = true
    · exact ⟨j, prevRealIdx? ts j, by simp [hjp], hjp⟩
    · exact ⟨i, prevRealIdx? ts i, by simp [hjp], hiprop⟩

/-- The last real token is a property whose run starts at an open level's column (item 769;
`a: b⏎&x`): a later entry's key under its property.  Reads the token array and the indent stack. -/
@[expose] def StayRun (s : ScannerState) : Prop :=
  ∃ i st pred, prevRealIdx? s.tokens s.tokens.size = some i ∧ s.tokens[i]!.val.isNodeProperty = true ∧
    trailingNodeRun? s.tokens = some (st, pred) ∧
    (s.indents.any fun e => e.column == (s.tokens[st]!.pos.col : Int)) = true

/-- **A body behind a property run that starts at an open level's column is the scanner's dangling
node** (item 769; `a: b⏎&x c`): the run's start is the property, so §9.2 reads its column. -/
lemma danglingPark_of_dispatch_stayRun {s s' : ScannerState} {c : Char}
    (hok : scanNextToken_dispatchContent s c = .ok s')
    (h_amp : c ≠ '&') (h_bang : c ≠ '!')
    (h_noflow : s'.inFlow = false) (h : StayRun s) :
    danglingNodePos? s' ≠ none := by
  obtain ⟨i, st, pred, h_i, h_iprop, h_run, h_any⟩ := h
  obtain ⟨t, h_body, h_tok⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push hok h_amp h_bang
  obtain ⟨st', pred', h_run2, h_st⟩ := trailingNodeRun?_onProp_start h_i h_iprop
  rw [h_run] at h_run2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h_run2)
  have h_run' : trailingNodeRun? s'.tokens = some (st, pred) := by
    rw [h_tok, L4YAML.Proofs.StreamAccum.trailingNodeRun?_push_body_onProp h_body h_i h_iprop]; exact h_run
  have h_get : s'.tokens[st]! = s.tokens[st]! := by
    have hlt : st < s.tokens.size := by
      rcases Nat.lt_or_ge st s.tokens.size with h | h
      · exact h
      · rw [getElem!_neg _ _ (by omega)] at h_st; cases h_st
    rw [h_tok, L4YAML.Proofs.StreamAccum.push_getElem!_below st hlt]
  have h_ind : s'.indents = s.indents :=
    L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hok
  unfold danglingNodePos?
  rw [h_noflow]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [h_run']
  simp only [h_get, h_st, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, h_ind, h_any]
  nofun

/-- A property's dispatch keeps `needIndentCheck` and leaves `simpleKeyAllowed` down. -/
lemma dispatchContent_prop_flags {s s' : ScannerState} {c : Char} (hp : s.peek? = some c)
    (hok : scanNextToken_dispatchContent s c = .ok s') (hc : c = '&' ∨ c = '!') :
    s'.needIndentCheck = s.needIndentCheck ∧ s'.simpleKeyAllowed = false := by
  rcases hc with rfl | rfl
  · refine ⟨(L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_anchor_line_nic hp hok).2, ?_⟩
    unfold scanNextToken_dispatchContent at hok
    simp only [bind, Except.bind, pure, Except.pure] at hok
    split at hok
    · split at hok
      · simp at hok
      generalize h_anch : scanAnchorOrAlias s true = r at hok
      cases r with
      | error => simp at hok
      | ok s_anch =>
        change Except.ok _ = Except.ok s' at hok
        have h := Except.ok.inj hok; subst h
        show s_anch.simpleKeyAllowed = false
        exact L4YAML.Proofs.EntryBoundaryLayout.scanAnchorOrAlias_simpleKeyAllowed_false h_anch
    · rename_i h_neq; exact absurd rfl h_neq
  · refine ⟨(L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_tag_line_nic hp hok).2, ?_⟩
    unfold scanNextToken_dispatchContent at hok
    simp only [bind, Except.bind, pure, Except.pure] at hok
    split at hok
    · rename_i h_eq; exact absurd h_eq (by decide)
    · split at hok
      · rename_i h_eq; exact absurd h_eq (by decide)
      · split at hok
        · split at hok
          · simp at hok
          generalize h_tag : scanTag s = r at hok
          cases r with
          | error => simp at hok
          | ok s_tag =>
            simp only [Except.ok.injEq] at hok; subst hok
            exact L4YAML.Proofs.EntryBoundaryLayout.scanTag_simpleKeyAllowed_false h_tag
        · rename_i h_neq; exact absurd rfl h_neq

/-- **A property pushed at an open level's column behind a real token is the scanner's dangling
node** (item 769; `a: b⏎&x`). -/
lemma finishedLast_of_stayProp {s s' : ScannerState} {c : Char}
    (hok : scanNextToken_dispatchContent s c = .ok s') (hc : c = '&' ∨ c = '!')
    (h_noflow : s'.inFlow = false)
    (h_prev : (∃ i, prevRealIdx? s.tokens s.tokens.size = some i ∧ s.tokens[i]!.val.isNodeProperty = false))
    (h_op : (s.indents.any fun e => e.column == (s.col : Int)) = true)
    (h_nic : s.needIndentCheck = false) (h_pk : s.peek? = some c) :
    FinishedLast s' := by
  refine .inr ⟨propLast_of_prop hok hc, ?_, (dispatchContent_prop_flags h_pk hok hc).1.trans h_nic,
    (dispatchContent_prop_flags h_pk hok hc).2⟩
  obtain ⟨i, h_i, h_iprop⟩ := h_prev
  obtain ⟨t, h_p, h_tok⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_prop hok hc
  have h_run : trailingNodeRun? s'.tokens = some (s.tokens.size, some i) := by
    rw [h_tok]; exact L4YAML.Proofs.StreamAccum.trailingNodeRun?_push_prop h_p h_i h_iprop
  have h_at : s'.tokens[s.tokens.size]! = { pos := s.currentPos, val := t } := by
    rw [h_tok, getElem!_pos _ (s.tokens.size) (by simp only [Array.size_push]; omega)]
    simp [Array.getElem_push]
  have h_ind : s'.indents = s.indents :=
    L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hok
  unfold danglingNodePos?
  rw [h_noflow]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [h_run]
  simp only [h_at, h_p, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, h_ind]
  show (if (s.indents.any fun e => e.column == (s.col : Int)) then some s.currentPos
        else match crossedPropsExcessPos? s'.tokens with
          | some q => some q
          | none => runLineCrossDanglingPos? s'.tokens s.indents) ≠ none
  rw [h_op]
  nofun

/-- **A body at an open level's column behind a property on an earlier line is the scanner's dangling
node** (item 751; `a: &x⏎b`), where the park's own run crosses no line: the scanner's fifth dangler
reads the body's position. -/
lemma danglingPark_of_dispatch_crossed {s s' : ScannerState} {c : Char}
    (hok : scanNextToken_dispatchContent s c = .ok s')
    (h_amp : c ≠ '&') (h_bang : c ≠ '!')
    (h_noflow : s'.inFlow = false)
    (h_prev : ∃ i, prevRealIdx? s.tokens s.tokens.size = some i ∧ s.tokens[i]!.val.isNodeProperty = true ∧
      s.tokens[i]!.pos.line < s.line)
    (h_cross : runLineCrossPos? s.tokens = none)
    (h_op : (s.indents.any fun e => e.column == (s.col : Int)) = true) :
    danglingNodePos? s' ≠ none := by
  obtain ⟨i, h_i, h_iprop, h_line⟩ := h_prev
  obtain ⟨t, h_body, h_tok⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push hok h_amp h_bang
  obtain ⟨st, pred, h_run, h_st⟩ := trailingNodeRun?_onProp_start h_i h_iprop
  have h_run' : trailingNodeRun? s'.tokens = some (st, pred) := by
    rw [h_tok, L4YAML.Proofs.StreamAccum.trailingNodeRun?_push_body_onProp h_body h_i h_iprop]; exact h_run
  have h_st' : s'.tokens[st]!.val.isNodeProperty = true := by
    have hlt : st < s.tokens.size := by
      rcases Nat.lt_or_ge st s.tokens.size with h | h
      · exact h
      · rw [getElem!_neg _ _ (by omega)] at h_st; cases h_st
    rw [h_tok, L4YAML.Proofs.StreamAccum.push_getElem!_below st hlt]; exact h_st
  have h_x : runLineCrossPos? s'.tokens = some s.currentPos := by
    rw [h_tok]
    exact runLineCrossPos?_push_body_crossed (p := { pos := s.currentPos, val := t })
      h_body h_i h_iprop h_line h_cross
  have h_ind : s'.indents = s.indents :=
    L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hok
  unfold danglingNodePos?
  rw [h_noflow]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [h_run']
  simp only [h_st', Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  split
  · nofun
  · split
    · nofun
    · unfold runLineCrossDanglingPos?
      rw [h_x, h_ind]
      show (if (s.indents.any fun e => e.column == (s.col : Int)) then some s.currentPos else none) ≠ none
      rw [h_op]
      nofun

/-- The last token is a real token that is no property (item 712): what a body behind it needs to
be the scanner's dangling node at an open level's column. -/
@[expose] def RealLast (sc : ScannerState) : Prop :=
  ∃ t, sc.tokens.back? = some t ∧ t.val ≠ .placeholder ∧ t.val.isNodeProperty = false

/-- A real last token is the predecessor of the run behind it. -/
lemma RealLast.prev {sc : ScannerState} (h : RealLast sc) :
    ∃ i, prevRealIdx? sc.tokens sc.tokens.size = some i ∧ sc.tokens[i]!.val.isNodeProperty = false := by
  obtain ⟨t, hb, hph, hprop⟩ := h
  obtain ⟨ts, p, hts⟩ := Array.eq_push_of_size_ne_zero (xs := sc.tokens) (by
    intro h; rw [Array.eq_empty_of_size_eq_zero h] at hb; cases hb)
  rw [hts, Array.back?_push] at hb
  obtain rfl := Option.some.inj hb
  rw [hts]
  exact realPrev_push_real hph hprop

/-- The last real token is a property on an earlier line, its run crossing no line of its own
(item 751; `a: &x⏎b`): read off the token array and the cursor's line. -/
@[expose] def CrossedProp (s_prep : ScannerState) : Prop :=
  (∃ i, prevRealIdx? s_prep.tokens s_prep.tokens.size = some i ∧
      s_prep.tokens[i]!.val.isNodeProperty = true ∧ s_prep.tokens[i]!.pos.line < s_prep.line) ∧
    runLineCrossPos? s_prep.tokens = none

/-- The preprocessed array's last real token is no property (item 912): `RealLast` read behind the
preprocess, so behind the `blockEnd` of a dedent too (`a:⏎  b: !⏎c: d`). -/
@[expose] def RealPrev (s_prep : ScannerState) : Prop :=
  ∃ i, prevRealIdx? s_prep.tokens s_prep.tokens.size = some i ∧
    s_prep.tokens[i]!.val.isNodeProperty = false

/-- **What the frames' state does not give a content step at or left of the top level** (item 705):
directives still allowed (the seed, behind `...`), no real token that is no property behind it
after the preprocess (item 912) and no property on an earlier line (item 751), or no open level at
the landing's column.  A property behind a property of
an earlier line is the fold's since item 911 (`stayProp_of_crossed`). -/
@[expose] def ContentStayResidue (sc s_prep : ScannerState) (_c : Char) : Prop :=
  sc.allowDirectives = true ∨ (¬ RealPrev s_prep ∧ ¬ CrossedProp s_prep) ∨
    (s_prep.indents.any fun e => e.column == (s_prep.col : Int)) = false

/-- A body behind a property run that starts at an open level's column (item 769; `a: b⏎&x c`'s
`c`): the scanner's dangling node, so its park owes no close. -/
@[expose] def StayBody (sc s_prep : ScannerState) (c : Char) : Prop :=
  StayRun s_prep ∧ c ≠ '&' ∧ c ≠ '!' ∧ sc.allowDirectives = false

/-- A property behind a property of its own kind (item 837; `!⏎! :`, `&a⏎&b c: d`): no `[96]` run
holds both, so the second starts a key and the scanner reads the run as dangling.  Reads the token
array. -/
@[expose] def PropDup (sc s_prep : ScannerState) (c : Char) : Prop :=
  sc.allowDirectives = false ∧ ∃ k, prevRealIdx? s_prep.tokens s_prep.tokens.size = some k ∧
    ((c = '&' ∧ s_prep.tokens[k]!.val.isAnchorProperty = true) ∨
      (c = '!' ∧ s_prep.tokens[k]!.val.isTagProperty = true))

/-- **A property pushed behind a property of its own kind is the scanner's dangling node** (item
837): the block's excess (`crossed_push_prop_same`), read by `danglingNodePos?` at a run that starts
with a property. -/
lemma stayProp_of_dup {s s' : ScannerState} {c : Char}
    (hok : scanNextToken_dispatchContent s c = .ok s') (h_noflow : s'.inFlow = false)
    (h_dup : ∃ k, prevRealIdx? s.tokens s.tokens.size = some k ∧
      ((c = '&' ∧ s.tokens[k]!.val.isAnchorProperty = true) ∨
        (c = '!' ∧ s.tokens[k]!.val.isTagProperty = true)))
    (h_nic : s.needIndentCheck = false) (h_pk : s.peek? = some c) :
    danglingNodePos? s' ≠ none ∧ FinishedLast s' := by
  obtain ⟨k, hk, hkind⟩ := h_dup
  have hc : c = '&' ∨ c = '!' := hkind.elim (fun h => .inl h.1) (fun h => .inr h.1)
  have hkp : s.tokens[k]!.val.isNodeProperty = true := by
    rcases hkind with ⟨-, h⟩ | ⟨-, h⟩ <;>
      (cases hv : s.tokens[k]!.val <;> simp_all [YamlToken.isNodeProperty, YamlToken.isAnchorProperty,
        YamlToken.isTagProperty])
  obtain ⟨t, ht, h_tok, hsame⟩ : ∃ t : YamlToken, t.isNodeProperty = true ∧
      s'.tokens = s.tokens.push { pos := s.currentPos, val := t } ∧
      ((t.isAnchorProperty = true ∧ s.tokens[k]!.val.isAnchorProperty = true) ∨
        (t.isTagProperty = true ∧ s.tokens[k]!.val.isTagProperty = true)) := by
    rcases hkind with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · obtain ⟨name, h'⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_anchor_tokens hok
      exact ⟨.anchor name, rfl, h', .inl ⟨rfl, h⟩⟩
    · obtain ⟨handle, suffix, h'⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tag_tokens hok
      exact ⟨.tag handle suffix, rfl, h', .inr ⟨rfl, h⟩⟩
  have h_x := L4YAML.Proofs.StreamAccum.crossed_push_prop_same
    (p := { pos := s.currentPos, val := t }) ht hk hkp hsame
  have h_run := L4YAML.Proofs.StreamAccum.trailingNodeRun?_push_prop_onProp
    (p := { pos := s.currentPos, val := t }) ht hk hkp
  have hkk : k < s.tokens.size := L4YAML.Proofs.StreamAccum.prevRealIdx?_lt hk
  have h_get : (s.tokens.push { pos := s.currentPos, val := t })[k]! = s.tokens[k]! :=
    L4YAML.Proofs.StreamAccum.push_getElem!_below k hkk
  have h_d : danglingNodePos? s' ≠ none := by
    unfold danglingNodePos?
    rw [h_noflow, h_tok, h_run]
    simp only [Bool.false_eq_true, ↓reduceIte, h_get, hkp, Bool.not_true, Bool.and_false]
    split
    · nofun
    · cases hx : crossedPropsExcessPos? (s.tokens.push { pos := s.currentPos, val := t }) with
      | none => exact absurd hx h_x
      | some q => simp
  exact ⟨h_d, .inr ⟨propLast_of_prop hok hc, h_d, (dispatchContent_prop_flags h_pk hok hc).1.trans h_nic,
    (dispatchContent_prop_flags h_pk hok hc).2⟩⟩

/-- A property pushed behind a property of an earlier line whose run crossed no line is the run's
crossing (item 911; `runLineCrossPos?_push_body_crossed`'s twin). -/
lemma runLineCrossPos?_push_prop_crossed {ts : Array (Positioned YamlToken)}
    {p : Positioned YamlToken} {i : Nat}
    (hp : p.val.isNodeProperty = true)
    (hprev : prevRealIdx? ts ts.size = some i)
    (hiprop : ts[i]!.val.isNodeProperty = true)
    (hline : ts[i]!.pos.line < p.pos.line)
    (hpark : runLineCrossPos? ts = none) :
    runLineCrossPos? (ts.push p) = some p.pos := by
  have hph : (p.val == YamlToken.placeholder) = false :=
    L4YAML.Proofs.StreamAccum.not_placeholder_of_isNodeProperty hp
  have hi : i < ts.size := L4YAML.Proofs.StreamAccum.prevRealIdx?_lt hprev
  have hget : (ts.push p)[ts.size]! = p := by simp [Array.getElem_push]
  have hlast : prevRealIdx? (ts.push p) (ts.push p).size = some ts.size := by
    have hsz' : (ts.push p).size = ts.size + 1 := Array.size_push ..
    rw [hsz']
    show (if (ts.push p)[ts.size]!.val == .placeholder then
            prevRealIdx? (ts.push p) ts.size else some ts.size) = some ts.size
    rw [hget, hph]; rfl
  have hpred : prevRealIdx? (ts.push p) ts.size = some i := by
    rw [L4YAML.Proofs.StreamAccum.prevRealIdx?_push ts.size (by omega)]; exact hprev
  have hloop : propsBlockLineCrossLoop (ts.push p) ts.size
      = propsBlockLineCrossLoop ts (i + 1) := by
    have hcongr : propsBlockLineCrossLoop (ts.push p) (i + 1)
        = propsBlockLineCrossLoop ts (i + 1) :=
      L4YAML.Proofs.StreamAccum.propsBlockLineCrossLoop_congr_below _ (fun j hj => L4YAML.Proofs.StreamAccum.push_getElem!_below j (by omega))
    by_cases hii : i + 1 = ts.size
    · rw [← hii]; exact hcongr
    · have hgap : ∀ m, i < m → m < ts.size →
          ((ts.push p)[m]!.val == YamlToken.placeholder) = true := by
        intro m him hms
        rw [L4YAML.Proofs.StreamAccum.push_getElem!_below m hms]
        exact L4YAML.Proofs.StreamAccum.prevRealIdx?_gap hprev m him hms
      rw [L4YAML.Proofs.StreamAccum.propsBlockLineCrossLoop_skip_gap ts.size (by omega) hgap]
      exact hcongr
  have hq : propsBlockLineCrossLoop ts (i + 1) = none := by
    rw [← hpark]
    unfold runLineCrossPos?
    rw [hprev]
    simp only [hiprop, ↓reduceIte]
  unfold runLineCrossPos?
  rw [hlast]
  simp only [hget, hp, ↓reduceIte]
  rw [L4YAML.Proofs.StreamAccum.propsBlockLineCrossLoop_succ]
  simp only [hget, hph, hp, Bool.false_eq_true, ↓reduceIte, hloop, hq, hpred,
    L4YAML.Proofs.StreamAccum.push_getElem!_below i hi, hiprop, hline, Bool.true_and, decide_true]

/-- **A property pushed at an open level's column behind a property of an earlier line is the
scanner's dangling node** (item 911; `a: !⏎! :`, `a: !⏎&x b: c`), where the park's own run crosses
no line: `danglingPark_of_dispatch_crossed`'s twin at a property. -/
lemma stayProp_of_crossed {s s' : ScannerState} {c : Char}
    (hok : scanNextToken_dispatchContent s c = .ok s') (hc : c = '&' ∨ c = '!')
    (h_noflow : s'.inFlow = false)
    (h_prev : ∃ i, prevRealIdx? s.tokens s.tokens.size = some i ∧ s.tokens[i]!.val.isNodeProperty = true ∧
      s.tokens[i]!.pos.line < s.line)
    (h_cross : runLineCrossPos? s.tokens = none)
    (h_op : (s.indents.any fun e => e.column == (s.col : Int)) = true)
    (h_nic : s.needIndentCheck = false) (h_pk : s.peek? = some c) :
    danglingNodePos? s' ≠ none ∧ FinishedLast s' := by
  obtain ⟨i, h_i, h_iprop, h_line⟩ := h_prev
  obtain ⟨t, ht, h_tok⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_prop hok hc
  have h_run := L4YAML.Proofs.StreamAccum.trailingNodeRun?_push_prop_onProp
    (p := { pos := s.currentPos, val := t }) ht h_i h_iprop
  have h_get : (s.tokens.push { pos := s.currentPos, val := t })[i]! = s.tokens[i]! :=
    L4YAML.Proofs.StreamAccum.push_getElem!_below i (L4YAML.Proofs.StreamAccum.prevRealIdx?_lt h_i)
  have h_x : runLineCrossPos? (s.tokens.push { pos := s.currentPos, val := t }) = some s.currentPos :=
    runLineCrossPos?_push_prop_crossed (p := { pos := s.currentPos, val := t }) ht h_i h_iprop h_line h_cross
  have h_ind : s'.indents = s.indents :=
    L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hok
  have h_d : danglingNodePos? s' ≠ none := by
    unfold danglingNodePos?
    rw [h_noflow, h_tok, h_run]
    simp only [Bool.false_eq_true, ↓reduceIte, h_get, h_iprop, Bool.not_true, Bool.and_false]
    split
    · nofun
    · split
      · nofun
      · unfold runLineCrossDanglingPos?
        rw [h_x, h_ind]
        show (if (s.indents.any fun e => e.column == (s.col : Int)) then some s.currentPos else none) ≠ none
        rw [h_op]
        nofun
  exact ⟨h_d, .inr ⟨propLast_of_prop hok hc, h_d, (dispatchContent_prop_flags h_pk hok hc).1.trans h_nic,
    (dispatchContent_prop_flags h_pk hok hc).2⟩⟩

/-- **What a content step is owed on** (item 705): right of the top level `ContentResidue` off
`StayBody` (item 769) and `PropDup` (item 837), at or left of it `ContentStayResidue`. -/
@[expose] def ContentOwed (sp_start : SurfPos) (sc s_prep : ScannerState) (c : Char) : Prop :=
  (s_prep.currentIndent < (s_prep.col : Int) ∧ ContentResidue sp_start sc s_prep c ∧
      ¬ StayBody sc s_prep c ∧ ¬ PropDup sc s_prep c) ∨
    ((s_prep.col : Int) ≤ s_prep.currentIndent ∧ ContentStayResidue sc s_prep c)

/-- **A content step whose node the scanner reads as dangling parks with no close owed** (items
705, 769): `contentStay_of_frames0`'s and `StayBody`'s common construction. -/
lemma contentPark_of_dangling {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_dir : ¬ sc.allowDirectives = true)
    (h_dang : ∀ s_ad : ScannerState, s_ad.tokens = s_prep.tokens → s_ad.indents = s_prep.indents →
      s_ad.col = s_prep.col → s_ad.line = s_prep.line →
      s_ad.needIndentCheck = false → s_ad.peek? = some c →
      scanNextToken_dispatchContent s_ad c = .ok s' → s'.inFlow = false →
      danglingNodePos? s' ≠ none ∧ FinishedLast s') :
    TFrames0At sp_start sc s' := by
  obtain ⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, h_bdp, h_e, h_base, h_mono, h_ls⟩ := hT
  have hnb := h_c.not_boundary
  have h_lsc := lineStart_of_content h0 h_pre h_c
  obtain ⟨h_dp, h_not_doc, h_dispatch⟩ := h_c
  have hp : p = [] := by
    cases hP with
    | noPending _ _ _ _ _ hd => exact absurd hd h_dir
    | pendingDocEnd _ _ _ _ _ _ hd => exact absurd hd h_dir
    | pendingDirective =>
      have : sc.directivesPresent = false := by
        rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ h_pre]; exact h_dp
      rw [h_bdp rfl] at this; cases this
    | _ => rfl
  subst hp
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s_ad
      at h_not_doc h_dispatch
  replace h_ad := h_ad.symm
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep c h_pre
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_depth : s_ad.flowLevel = 0 := by rw [h_ad]; split <;> exact h_fl
  have hcorr_ad : ScannerSurfCorr s_ad sp_prep := by
    rw [h_ad]; exact corr_of_allowDirectives_update hcorr_prep
  have hpeek : s_ad.peek? = some c := by
    rw [h_ad]
    have := preprocess_some_peek h_pre
    split <;> exact this
  have h_nd : s_ad.allowDirectives = false := by
    rw [h_ad]; exact allowDirectives_update_false _
  have h_tok : s_ad.tokens = s_prep.tokens := by rw [h_ad]; split <;> rfl
  have h_ind : s_ad.indents = s_prep.indents := by rw [h_ad]; split <;> rfl
  have h_col : s_ad.col = s_prep.col := by rw [h_ad]; split <;> rfl
  obtain ⟨sp_a, arm⟩ := contentArm_of_dispatch s_ad sp_prep c hcorr_ad hpeek h_not_doc (fun h => by omega) h_dispatch
  have hcorr' := ContentArm_corr arm
  have hS_ad : TSLYamlStream sp_start s_ad sp_blockT ev_c ev [] :=
    ⟨hS.stream, by rw [h_tok]; exact (preprocess_goOut h_pre).trans hS.events⟩
  have h_fl' : s'.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h_dispatch, h_depth]; rfl
  have h_line : s_ad.line = s_prep.line := by rw [h_ad]; split <;> rfl
  have h_nic : s_ad.needIndentCheck = false := by
    have := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false
      (by unfold ScannerState.inFlow; rw [h0]; rfl) h_pre
    rw [h_ad]; split <;> exact this
  obtain ⟨h_dn, h_fin⟩ := h_dang s_ad h_tok h_ind h_col h_line h_nic hpeek h_dispatch h_fl'
  obtain ⟨ev_n, hpt, hdisj⟩ := accum_step_content_trace_out arm hcorr_ad hpeek h_depth h_dispatch
  have h_nodir' : s'.allowDirectives = false :=
    (L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd
  have h_park : ∃ sp_gram, GStar SSWhite sp_gram sp_a ∧ (sp_gram = sp_a → s'.col ≠ 0 →
      ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk s' ∧ s'.peek? = some '#')) := by
    by_cases hq : c = '"' ∨ c = '\'' ∨ c = '|' ∨ c = '>' ∨ c = '*'
    · exact ⟨sp_a, GStar.nil _, fun _ => content_end_gate hcorr_ad hpeek hq h_dispatch⟩
    by_cases h_pr : c = '&' ∨ c = '!'
    · refine ⟨sp_a, GStar.nil _, fun _ _ => ?_⟩
      rcases hdisj with ⟨-, -, -, -, -, h1, h2, -⟩ | ⟨-, hc, -⟩ | ⟨-, hc, -⟩ | ⟨-, -, hnx⟩ | ⟨-, -, hnx⟩ | ⟨hc, -⟩
      · exact (h_pr.elim h1 h2).elim
      · exact (hq (hc.elim .inl (fun h => .inr (.inl h)))).elim
      · exact (hq (hc.elim (fun h => .inr (.inr (.inl h))) (fun h => .inr (.inr (.inr (.inl h)))))).elim
      · exact hnx.gate
      · exact hnx.gate
      · exact (hq (.inr (.inr (.inr (.inr hc))))).elim
    · obtain ⟨sp_gram, sp_res, -, hws, hg, hcorr_res⟩ :=
        L4YAML.Proofs.Serialization.TraceOf.ContentBridge.content_leaf_at 0 hcorr_ad hpeek
          (by unfold ScannerState.inFlow; rw [h_depth]; rfl) h_not_doc
          (fun h => h_pr (.inl h)) (fun h => hq (.inr (.inr (.inr (.inr h))))) (fun h => h_pr (.inr h))
          (fun h => hq (.inr (.inr (.inl h)))) (fun h => hq (.inr (.inr (.inr (.inl h)))))
          h_dispatch (Nat.zero_le _)
      obtain rfl : sp_res = sp_a := ScannerSurfCorr_unique hcorr_res hcorr'
      exact ⟨sp_gram, hws, hg⟩
  obtain ⟨sp_gram, hws, hg⟩ := h_park
  exact ⟨false, _, sp_a, _, _, _, ⟨hS.stream, by rw [hpt.goOut_at [], hS_ad.events]; simp⟩,
    .pendingContent _ _ sp_gram _ (ev ++ ev_n) (fun h => absurd h.1 h_dn) hws hg
      (content_offset_pos hpeek h_not_doc h_dispatch) h_nodir' h_fin,
    hcorr', nofun, (fun hd => by rw [h_nodir'] at hd; cases hd),
    L4YAML.Proofs.IndentStackBase.dispatchContent_base h_dispatch
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq h_ind),
    L4YAML.Proofs.IndentStackMono.dispatchContent_mono h_dispatch
      ((L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).of_indents_eq h_ind),
    h_lsc⟩

/-- **The content step at an open level's column behind a finished node** (item 705; `a: b⏎c: d`'s
`c`): the scanner holds a dangling node behind it (`danglingPark_of_dispatch`), so the content park
owes no close; the rest is `ContentStayResidue`. -/
lemma contentStay_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) :
    TFrames0At sp_start sc s' ∨ ContentStayResidue sc s_prep c := by
  by_cases h_dir : sc.allowDirectives = true
  · exact .inr (.inl h_dir)
  by_cases h_last : ¬ RealPrev s_prep ∧ ¬ CrossedProp s_prep
  · exact .inr (.inr (.inl h_last))
  replace h_last : RealPrev s_prep ∨ CrossedProp s_prep := by
    by_cases h : RealPrev s_prep
    · exact .inl h
    · exact .inr (Classical.byContradiction fun hc => h_last ⟨h, hc⟩)
  by_cases h_op : (s_prep.indents.any fun e => e.column == (s_prep.col : Int)) = false
  · exact .inr (.inr (.inr h_op))
  replace h_op := Bool.not_eq_false _ ▸ h_op
  refine .inl (contentPark_of_dangling hT h0 h_pre h_c h_dir
    fun s_ad h_tok h_ind h_col h_line h_nic h_pk h_dispatch h_fl' => ?_)
  by_cases h_p : c = '&' ∨ c = '!'
  · rcases h_last with h_rl | ⟨h_x, h_cross⟩
    · have h_fin := finishedLast_of_stayProp h_dispatch h_p h_fl'
        (by rw [h_tok]; exact h_rl)
        (by rw [h_ind, h_col]; exact h_op) h_nic h_pk
      exact ⟨h_fin.elim (fun h => absurd h (not_nodeLast_of_prop h_dispatch h_p)) (·.2.1), h_fin⟩
    · exact stayProp_of_crossed h_dispatch h_p h_fl' (by rw [h_tok, h_line]; exact h_x)
        (by rw [h_tok]; exact h_cross) (by rw [h_ind, h_col]; exact h_op) h_nic h_pk
  have h_amp : c ≠ '&' := fun h => h_p (.inl h)
  have h_bang : c ≠ '!' := fun h => h_p (.inr h)
  refine ⟨?_, .inl (nodeLast_of_content h_dispatch h_amp h_bang)⟩
  rcases h_last with h_last | ⟨h_x, h_cross⟩
  · rw [danglingPark_of_dispatch_body h_dispatch h_amp h_bang h_fl'
      (by rw [h_tok]; exact h_last)
      (by rw [h_ind, h_col]; exact h_op)]
    nofun
  · exact danglingPark_of_dispatch_crossed h_dispatch h_amp h_bang h_fl'
      (by rw [h_tok, h_line]; exact h_x) (by rw [h_tok]; exact h_cross)
      (by rw [h_ind, h_col]; exact h_op)

/-- **The content step off the frames' depth-0 state, by its side** (item 705): right of the top
level `content_of_frames0`, at or left of it `contentStay_of_frames0`. -/
lemma contentOwed_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) :
    TFrames0At sp_start sc s' ∨ ContentOwed sp_start sc s_prep c := by
  by_cases h_left : (s_prep.col : Int) ≤ s_prep.currentIndent
  · exact (contentStay_of_frames0 hT h0 h_pre h_c).imp id fun h => .inr ⟨h_left, h⟩
  by_cases h_sb : StayBody sc s_prep c
  · obtain ⟨h_sr, h_amp, h_bang, h_dir⟩ := h_sb
    exact .inl (contentPark_of_dangling hT h0 h_pre h_c (by rw [h_dir]; nofun)
      fun s_ad h_tok h_ind _ _ _ _ h_dispatch h_fl' =>
        ⟨danglingPark_of_dispatch_stayRun h_dispatch h_amp h_bang h_fl' (by
            obtain ⟨i, st, pred, h1, h2, h3, h4⟩ := h_sr
            exact ⟨i, st, pred, by rw [h_tok]; exact h1, by rw [h_tok]; exact h2,
              by rw [h_tok]; exact h3, by rw [h_tok, h_ind]; exact h4⟩),
          .inl (nodeLast_of_content h_dispatch h_amp h_bang)⟩)
  by_cases h_pd : PropDup sc s_prep c
  · obtain ⟨h_dir, h_dup⟩ := h_pd
    exact .inl (contentPark_of_dangling hT h0 h_pre h_c (by rw [h_dir]; nofun)
      fun s_ad h_tok _ _ _ h_nic h_pk h_dispatch h_fl' =>
        stayProp_of_dup h_dispatch h_fl' (by rw [h_tok]; exact h_dup) h_nic h_pk)
  · rcases content_of_frames0 hT h0 h_pre h_c with h | h | h
    · exact .inl h
    · exact .inr (.inl ⟨by omega, h, h_sb, h_pd⟩)
    · exact absurd h h_left

/-- The frames' state gives the fold's back: every level closed (`TResumeFrames.close`). -/
lemma TFrames0.depth0 {sp_start : SurfPos} {sc : ScannerState} (h : TFrames0 sp_start sc) :
    TDepth0 sp_start sc := by
  obtain ⟨b, sp_block, sp_scan, ev_c, ev_o, p, hS, hP, hcorr, hb, -⟩ := h
  exact ⟨b, sp_block, sp_scan, ev_c, ev_o, p, hS, hP.imp (fun _ _ x => x.close), hcorr, hb⟩

/-- The fold's state where no level is open is the frames' state. -/
lemma TFrames0.of_depth0 {sp_start : SurfPos} {sc : ScannerState} (h : TDepth0 sp_start sc)
    (h_lv : levelsOf sc = []) (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_ls : sc.col = 0 → sc.simpleKeyAllowed = true) : TFrames0 sp_start sc := by
  obtain ⟨b, sp_block, sp_scan, ev_c, ev_o, p, hS, hP, hcorr, hb⟩ := h
  exact ⟨b, sp_block, sp_scan, ev_c, ev_o, p, hS, by rw [pendLevels_nil h_lv]; exact hP.imp (fun _ _ x => .bottom _ _ x),
    hcorr, hb, fun _ => h_lv, h_base, h_mono, h_ls⟩

/-- A document marker leaves no level open: `unwindIndents s (-1)` pops the stack to its sentinel
(the stack is monotone above it, so a top at `-1` is the sentinel itself). -/
lemma levelsOf_marker {s_prep s' : ScannerState} (h_m : MarkerStep s_prep s')
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase s_prep)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono s_prep) : levelsOf s' = [] := by
  have hind : s'.indents = (unwindIndents s_prep (-1)).indents := by
    rcases h_m with ⟨-, rfl⟩ | ⟨-, hok⟩
    · unfold scanDocumentStart
      simp [L4YAML.Proofs.IndentStackBase.advanceN_preserves_indents]
    · rw [L4YAML.Proofs.ColFloor.scanDocumentEnd_shape hok]
      simp [L4YAML.Proofs.IndentStackBase.advanceN_preserves_indents]
  have hb' := L4YAML.Proofs.IndentStackBase.unwindIndents_base s_prep (-1) h_base
  have hm' := L4YAML.Proofs.IndentStackMono.unwindIndents_mono s_prep (-1) h_mono
  have hsz : (unwindIndents s_prep (-1)).indents.size ≤ 1 := by
    rcases L4YAML.Proofs.DirectiveRuns.unwindIndents_neg_one_quiet s_prep with h | h
    · exact h
    · rcases Nat.lt_or_ge 1 (unwindIndents s_prep (-1)).indents.size with hgt | hle
      · have h1 := hm'.le_currentIndent _ (Array.getElem_mem (i := 1) hgt)
        have h2 := hm' 0 hgt
        have h3 : (unwindIndents s_prep (-1)).indents[0]'(by omega) = { column := -1, isSequence := false } := by
          have := hb'
          rw [L4YAML.Proofs.IndentStackBase.SentinelBase, Array.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this
        rw [h3] at h2
        simp only [Nat.zero_add] at h2
        omega
      · exact hle
  have hd : s'.indents.toList.drop 1 = [] := by
    rw [hind]; exact List.drop_eq_nil_of_le (by simpa using hsz)
  exact levelsOf_eq_nil_iff.mpr hd

/-- A stack whose top is the sentinel's column holds no level (the stack is monotone above it). -/
lemma levelsOf_nil_of_top {s : ScannerState}
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase s)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono s)
    (h : s.currentIndent ≤ -1 ∨ s.indents.size ≤ 1) : levelsOf s = [] := by
  have hsz : s.indents.size ≤ 1 := by
    rcases h with h | h
    · rcases Nat.lt_or_ge 1 s.indents.size with hgt | hle
      · have h1 := h_mono.le_currentIndent _ (Array.getElem_mem (i := 1) hgt)
        have h2 := h_mono 0 hgt
        have h3 : s.indents[0]'(by omega) = { column := -1, isSequence := false } := by
          have := h_base
          rw [L4YAML.Proofs.IndentStackBase.SentinelBase, Array.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this
        rw [h3] at h2
        simp only [Nat.zero_add] at h2
        omega
      · exact hle
    · exact h
  have hd : s.indents.toList.drop 1 = [] := List.drop_eq_nil_of_le (by simpa using hsz)
  unfold levelsOf
  rw [hd]
  rfl

/-- The innermost open level stands at the top of the indentation stack (item 709). -/
lemma levelsOf_head_width {s : ScannerState} {l : FrameLevel} {ks : List FrameLevel}
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase s)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono s)
    (h : levelsOf s = l :: ks) : (l.width : Int) = s.currentIndent := by
  have hsz : 1 < s.indents.size := by
    rcases Nat.lt_or_ge 1 s.indents.size with hgt | hle
    · exact hgt
    · rw [levelsOf_nil_of_top h_base h_mono (.inr hle)] at h; cases h
  have h3 : s.indents[0]'(by omega) = { column := -1, isSequence := false } := by
    have := h_base
    rw [L4YAML.Proofs.IndentStackBase.SentinelBase, Array.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  have h1 := h_mono.le_currentIndent _ (Array.getElem_mem (i := 1) hsz)
  have h2 := h_mono 0 hsz
  rw [h3] at h2
  simp only [Nat.zero_add] at h2
  have hcur := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last (s := s) (by omega)
  obtain ⟨e, -, h_back, h_head⟩ := levelsOf_head h
  have h_ci : s.currentIndent = e.column := by simp [ScannerState.currentIndent, h_back]
  have hw : e.column.toNat = l.width := by
    unfold frameOf at h_head
    split at h_head
    · exact congrArg FrameLevel.width (Option.some.inj h_head)
    · exact congrArg FrameLevel.width (Option.some.inj h_head)
  omega

/-- The ceiling behind an indicator: the scanner's top level is the trace's top frame. -/
lemma indentCeil_of_levels {s : ScannerState} {l : FrameLevel} {ks : List FrameLevel} {k : Nat}
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase s)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono s)
    (h : levelsOf s = l :: ks) (hw : l.width = k) :
    L4YAML.Proofs.PreprocessIndentStable.IndentCeil s (k + 1) := by
  have := levelsOf_head_width h_base h_mono h
  exact .succ_of_int_le (by omega)

/-- A `-` last at column `c`: the scanner's walk reads a sequence open at `c` (item 741). -/
lemma walk_of_dash_last {tokens : Array (Positioned YamlToken)} {t : Positioned YamlToken} {c : Nat}
    (hb : tokens.back? = some t) (hv : t.val = .blockEntry) (hc : t.pos.col = c) :
    sameIndentSequenceOpen tokens (c : Int) = true := by
  have hsz : 0 < tokens.size := by
    rcases Nat.eq_zero_or_pos tokens.size with h | h
    · rw [Array.back?, Array.getElem?_eq_none (by omega)] at hb; cases hb
    · exact h
  obtain ⟨j, hj⟩ : ∃ j, tokens.size = j + 1 := ⟨tokens.size - 1, by omega⟩
  have ht : tokens[j]! = t := by
    rw [Array.back?, hj, Nat.add_sub_cancel, Array.getElem?_eq_getElem (by omega)] at hb
    rw [getElem!_pos tokens j (by omega)]
    exact Option.some.inj hb
  unfold sameIndentSequenceOpen
  rw [hj]
  unfold sameIndentSequenceOpenLoop
  simp [ht, hv, hc]

/-- The top level is a sequence's where the scanner's walk reads one open at the top column (item 741). -/
lemma levelsOf_head_seq {s : ScannerState} {l : FrameLevel} {ks : List FrameLevel}
    (h : levelsOf s = l :: ks) (hw : sameIndentSequenceOpen s.tokens s.currentIndent = true) :
    l.isSeq = true := by
  obtain ⟨e, -, h_back, h_head⟩ := levelsOf_head h
  have h_ci : s.currentIndent = e.column := by simp [ScannerState.currentIndent, h_back]
  rw [h_ci] at hw
  unfold frameOf at h_head
  split at h_head
  · rw [← Option.some.inj h_head]
  · rename_i hn
    rw [← Option.some.inj h_head]
    simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_true] at hn
    cases hs : e.isSequence with
    | true => simp [FrameLevel.ofEntry, hs]
    | false => rw [hn hs] at hw; cases hw

/-- **The `---` / `...` step off the frames' depth-0 state**: the open levels close with the park
(`TResumeFrames.close`), the marker is read at the line start and leaves no level; the rest is a
pending directive run (`marker_of_depth0`'s, which reads the S side's park). -/
lemma marker_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_m : MarkerStep s_prep s')
    (h_nd : s_prep.simpleKeyAllowed = true → ParkClear sc) :
    TFrames0 sp_start s' ∨ sc.directivesPresent = true := by
  obtain ⟨b, sp_block, sp_scan, ev_c, ev_o, p, hS, hP, hcorr, hb, -, h_base, h_mono, h_ls⟩ := hT
  cases b with
  | true => exact .inr (hb rfl)
  | false =>
    have h_base' := L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base
    have h_mono' := L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono
    refine .inl (TFrames0.of_depth0
      (marker_of_park hS (hP.imp (fun _ _ x => x.close)) hcorr h0 h_pre h_m h_base
        (by by_cases hz : sp_scan.col = 0
            · exact .inl (h_ls (by rw [← hcorr.col_eq]; exact hz))
            · exact .inr (by omega)) h_nd)
      (levelsOf_marker h_m h_base' h_mono') ?_ ?_ ?_)
    · rcases h_m with ⟨-, rfl⟩ | ⟨-, hok⟩
      · exact L4YAML.Proofs.IndentStackBase.scanDocumentStart_base _ h_base'
      · exact L4YAML.Proofs.IndentStackBase.scanDocumentEnd_base hok h_base'
    · rcases h_m with ⟨-, rfl⟩ | ⟨-, hok⟩
      · exact L4YAML.Proofs.IndentStackMono.scanDocumentStart_mono _ h_mono'
      · exact L4YAML.Proofs.IndentStackMono.scanDocumentEnd_mono hok h_mono'
    · rcases h_m with ⟨-, rfl⟩ | ⟨-, hok⟩
      · exact fun _ => L4YAML.Proofs.LineOpenGuard.scanDocumentStart_simpleKeyAllowed _
      · exact fun _ => L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_simpleKeyAllowed hok

/-- **The `---` / `...` step off the frames' depth-0 state, behind a directive run as well** (item
722): the fold's own marker step (`marker_of_depth0`, which reads the directive-run invariant) lifted
by `TFrames0.of_depth0`: the marker leaves no level. -/
lemma marker_of_frames0_run {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hD : Depth0 sp_start sc) (hI : L4YAML.Proofs.DirectiveRuns.DirInv sc)
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_m : MarkerStep s_prep s')
    (h_nd : s_prep.simpleKeyAllowed = true → ParkClear sc) : TFrames0 sp_start s' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_base, h_mono, -⟩ := hT
  have h_base' := L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base
  have h_mono' := L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono
  refine TFrames0.of_depth0 (marker_of_depth0 hD hI h0 h_pre h_m h_nd)
    (levelsOf_marker h_m h_base' h_mono') ?_ ?_ ?_
  · rcases h_m with ⟨-, rfl⟩ | ⟨-, hok⟩
    · exact L4YAML.Proofs.IndentStackBase.scanDocumentStart_base _ h_base'
    · exact L4YAML.Proofs.IndentStackBase.scanDocumentEnd_base hok h_base'
  · rcases h_m with ⟨-, rfl⟩ | ⟨-, hok⟩
    · exact L4YAML.Proofs.IndentStackMono.scanDocumentStart_mono _ h_mono'
    · exact L4YAML.Proofs.IndentStackMono.scanDocumentEnd_mono hok h_mono'
  · rcases h_m with ⟨-, rfl⟩ | ⟨-, hok⟩
    · exact fun _ => L4YAML.Proofs.LineOpenGuard.scanDocumentStart_simpleKeyAllowed _
    · exact fun _ => L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_simpleKeyAllowed hok

/-- **The `%` step off the frames' depth-0 state** (item 722): `scanDirective` runs only where
directives are allowed, where no level is open, and it keeps the stack; the fold's own step
(`directive_of_depth0`) lifted by `TFrames0.of_depth0`.  What stays is the state behind it at a
line's start with no key allowed. -/
lemma directive_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState}
    (hD : Depth0 sp_start sc) (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, '%'))) (h_col : s_prep.col = 0)
    (hok : scanDirective s_prep = .ok s') :
    TFrames0 sp_start s' ∨ (s'.col = 0 ∧ s'.simpleKeyAllowed = false) := by
  by_cases h_ls : s'.col = 0 → s'.simpleKeyAllowed = true
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, h_lv, h_base, h_mono, -⟩ := hT
    have hA : sc.allowDirectives = true :=
      (L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives sc s_prep _ h_pre).symm.trans
        (L4YAML.Proofs.ScannerAllowDirectives.scanDirective_allowDirectives hok)
    have h_base' := L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base
    have h_mono' := L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono
    have h_ind := L4YAML.Proofs.IndentStackBase.scanDirective_preserves_indents hok
    have h_lvp : levelsOf s_prep = [] := by
      rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 (fun _ => not_boundary_of_peek (preprocess_some_peek h_pre) (by decide) (by decide))) h_pre with h | h
      · have := levelsOf_eq_nil_iff.mp (h_lv hA)
        exact levelsOf_eq_nil_iff.mpr (by rw [h]; exact this)
      · refine levelsOf_nil_of_top h_base' h_mono' (.inr ?_)
        rcases Nat.lt_or_ge 1 s_prep.indents.size with hgt | hle
        · exfalso
          have hsz : sc.indents.size ≤ 1 := by
            have := levelsOf_eq_nil_iff.mp (h_lv hA)
            have hl := congrArg List.length this
            simp at hl
            omega
          have h_le := L4YAML.Proofs.StreamAccum.preprocess_currentIndent_le h_pre h_mono h_base
          have h1 : sc.currentIndent = -1 := by
            have hp := h_base.size_pos
            have h3 : sc.indents[0]'hp = { column := -1, isSequence := false } := by
              have := h_base
              rw [L4YAML.Proofs.IndentStackBase.SentinelBase, Array.getElem?_eq_getElem hp] at this
              exact Option.some.inj this
            have hb : sc.indents.back? = some (sc.indents[0]'hp) := by
              rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem (by omega)]
              congr 1; congr 1; omega
            unfold ScannerState.currentIndent
            rw [hb, h3]
          omega
        · exact hle
    refine .inl (TFrames0.of_depth0 (directive_of_depth0 hD h0 h_pre h_col hok) ?_ ?_ ?_ h_ls)
    · exact levelsOf_eq_nil_iff.mpr (by rw [h_ind]; exact levelsOf_eq_nil_iff.mp h_lvp)
    · unfold L4YAML.Proofs.IndentStackBase.SentinelBase at h_base' ⊢
      rw [h_ind]; exact h_base'
    · exact L4YAML.Proofs.IndentStackMono.Mono.of_indents_eq h_mono' h_ind
  · obtain ⟨hc, hk⟩ := Classical.not_imp.mp h_ls
    exact .inr ⟨hc, by simpa using hk⟩

/-- The step dispatched a block indicator at the preprocessed cursor: no directive run is pending
(`[209]`'s check stands before the dispatch) and the block-indicator dispatcher took the character. -/
@[expose] def IndicatorStep (s_prep s' : ScannerState) (c : Char) : Prop :=
  s_prep.directivesPresent = false ∧
    scanNextToken_dispatchBlockIndicators (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) c = .ok (some s')

open L4YAML.Proofs.PendingKeySound in
/-- A `-` marks no slot. -/
lemma IndicatorStep.marksLe_dash_prep {s_prep s' : ScannerState} (h_c : IndicatorStep s_prep s' '-')
    (h_nf : s_prep.inFlow = false) : MarksLe s' s_prep :=
  (scanBlockEntry_marksLe (by split <;> exact h_nf)
    (L4YAML.Proofs.StreamAccum.dispatchBlock_dash_scanBlockEntry h_c.2)).trans (marksLe_ad _)

open L4YAML.Proofs.PendingKeySound in
/-- A `-` marks no slot. -/
lemma IndicatorStep.marksLe_dash {sc s_prep s' : ScannerState}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, '-'))) (h_c : IndicatorStep s_prep s' '-')
    (h_nf : s_prep.inFlow = false) : MarksLe s' sc :=
  (h_c.marksLe_dash_prep h_nf).trans (preprocess_marksLe h_pre)

open L4YAML.Proofs.PendingKeySound in
/-- A `:` marks no slot. -/
lemma IndicatorStep.marksLe_colon_prep {s_prep s' : ScannerState} (h_c : IndicatorStep s_prep s' ':') :
    MarksLe s' s_prep :=
  (scanValue_marksLe (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h_c.2)).trans (marksLe_ad _)

open L4YAML.Proofs.PendingKeySound in
/-- A `:` marks no slot. -/
lemma IndicatorStep.marksLe_colon {sc s_prep s' : ScannerState}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':'))) (h_c : IndicatorStep s_prep s' ':') :
    MarksLe s' sc :=
  h_c.marksLe_colon_prep.trans (preprocess_marksLe h_pre)

open L4YAML.Proofs.PendingKeySound in
/-- The frames behind `preprocess`: the levels it closes pop, the rest ride with their pending `?`s. -/
lemma TResumeFrames.popPrep {P : SurfPos → List Event → Prop} {sc s_prep : ScannerState} {c : Char}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) {ks₁ : List FrameLevel}
    (h_sfx : levelsOf sc = ks₁ ++ levelsOf s_prep) {sp : SurfPos} {ev : List Event}
    (h : TResumeFrames P (pendLevels sc) sp ev) : TResumeFrames P (pendLevels s_prep) sp ev := by
  rw [pendLevels_of_eq h_sfx, List.map_append] at h
  exact (TResumeFrames.pop _ h).remark (preprocess_marksLe h_pre) _

open L4YAML.Proofs.PendingKeySound in
/-- **The `:` at the top level's column closes its pending `?`**: no slot stays marked at that column. -/
lemma IndicatorStep.unpend_colon {s_prep s' : ScannerState} (h_c : IndicatorStep s_prep s' ':')
    (hs : Sound s_prep) (hm : L4YAML.Proofs.IndentStackMono.Mono s_prep) (h_nf : s_prep.inFlow = false)
    (h_at : (s_prep.col : Int) ≤ s_prep.currentIndent) (h_pcol : s_prep.simpleKey.pos.col = s_prep.col)
    {k : Nat} (hk : (k : Int) = s_prep.currentIndent) : pendAt s'.indents s'.pendingKeys k = false := by
  have main : ∀ sd : ScannerState, Sound sd → L4YAML.Proofs.IndentStackMono.Mono sd → sd.inFlow = false →
      (sd.col : Int) ≤ sd.currentIndent → sd.simpleKey.pos.col = sd.col →
      sd.currentIndent = s_prep.currentIndent → scanValue sd = .ok s' →
      pendAt s'.indents s'.pendingKeys k = false := by
    intro sd hsd hmd hnf hat hpc hci hok
    cases hp : pendAt s'.indents s'.pendingKeys k
    · rfl
    · obtain ⟨j, e, l, hsz, h1, h2, -, h4⟩ := pendAt_iff.1 hp
      exact absurd (h4.trans (hk.trans hci.symm)) (scanValue_unmarks hok hsd hmd hnf (fun _ => hat)
        (fun hp' => by rw [scanValueClearKey_key _ hp', hpc]; exact hat) (j + 1) e ⟨hsz, h1, l, h2⟩)
  exact main _ (hs.of_eq (by split <;> rfl) (by split <;> rfl) (by split <;> rfl) (by split <;> rfl)
      (by split <;> rfl) (by split <;> rfl)) (hm.of_indents_eq (by split <;> rfl))
    (by split <;> exact h_nf) (by split <;> exact h_at) (by split <;> exact h_pcol) (by split <;> rfl)
    (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h_c.2)

/-- No slot stands at a column right of every level. -/
lemma slots_ne_of_right {s : ScannerState} (hs : L4YAML.Proofs.PendingKeySound.Sound s)
    (hm : L4YAML.Proofs.IndentStackMono.Mono s) (hr : s.currentIndent < (s.col : Int)) (i l : Nat)
    (hi : s.pendingKeys[i]? = some (some l)) : s.indentColumns[i]?.getD (-1) ≠ (s.col : Int) := by
  have hlt : i < s.indents.size := by
    rw [← hs.slots.1]
    refine Nat.lt_of_not_le fun hc => ?_
    rw [Array.getElem?_eq_none hc] at hi; cases hi
  rw [L4YAML.Proofs.PendingKeySound.indentColumns_getElem?, Array.getElem?_eq_getElem hlt]
  have := hm.le_currentIndent _ (Array.getElem_mem hlt)
  simp only [Option.map_some, Option.getD_some]
  omega

/-- No slot stands at the column of a mapping level whose `?` is not pending. -/
lemma slots_ne_of_not_pendAt {s : ScannerState} (hs : L4YAML.Proofs.PendingKeySound.Sound s)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase s) (hm : L4YAML.Proofs.IndentStackMono.Mono s)
    (hl : FrameLevel.map s.col ∈ levelsOf s) (hb : ¬ pendAt s.indents s.pendingKeys s.col = true) (i l : Nat)
    (hi : s.pendingKeys[i]? = some (some l)) : s.indentColumns[i]?.getD (-1) ≠ (s.col : Int) := by
  intro hc
  have hlt : i < s.indents.size := by
    rw [← hs.slots.1]
    refine Nat.lt_of_not_le fun hc => ?_
    rw [Array.getElem?_eq_none hc] at hi; cases hi
  rw [L4YAML.Proofs.PendingKeySound.indentColumns_getElem?, Array.getElem?_eq_getElem hlt] at hc
  simp only [Option.map_some, Option.getD_some] at hc
  unfold levelsOf at hl
  obtain ⟨e, he, hle⟩ := List.mem_flatMap.1 hl
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.1 he)
  rw [List.getElem?_drop, Array.getElem?_toList] at hj
  have hjlt : 1 + j < s.indents.size := by
    refine Nat.lt_of_not_le fun hc => ?_
    rw [Array.getElem?_eq_none hc] at hj; cases hj
  have hje : s.indents[1 + j] = e := by
    rw [Array.getElem?_eq_getElem hjlt] at hj; exact Option.some.inj hj
  have h0 : s.indents[0]'(by omega) = { column := -1, isSequence := false } := by
    have := h_base
    rw [L4YAML.Proofs.IndentStackBase.SentinelBase, Array.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  have hpos : (-1 : Int) < e.column := by
    have := (L4YAML.Proofs.IndentStackMono.MonoArr.le_last hm) (1 + j - 1) (by omega) 0 (by omega) (by omega)
    have h2 := hm (1 + j - 1) (by omega)
    rw [h0] at this
    simp only [show 1 + j - 1 + 1 = 1 + j by omega, hje] at h2
    simp only at this; omega
  have hes : e.isSequence = false ∧ e.column = (s.col : Int) := by
    unfold frameOf at hle
    split at hle
    · rename_i hcnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hle
      rcases hle with h | h
      · exact absurd (congrArg FrameLevel.isSeq h) (by simp [FrameLevel.seq, FrameLevel.map])
      · have := congrArg FrameLevel.width h
        simp only [FrameLevel.ofEntry, FrameLevel.map] at this
        exact ⟨by have h3 := (Bool.and_eq_true _ _ ▸ hcnd).1; simpa using h3, by omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hle
      have h1 := congrArg FrameLevel.width hle
      have h2 := congrArg FrameLevel.isSeq hle
      simp only [FrameLevel.ofEntry, FrameLevel.map] at h1 h2
      exact ⟨h2.symm, by omega⟩
  have hij : i = 1 + j := by
    rcases Nat.lt_trichotomy i (1 + j) with h | h | h
    · have := (L4YAML.Proofs.IndentStackMono.MonoArr.le_last hm) (1 + j - 1) (by omega) i hlt (by omega)
      have h2 := hm (1 + j - 1) (by omega)
      simp only [show 1 + j - 1 + 1 = 1 + j by omega, hje] at h2
      omega
    · exact h
    · have := (L4YAML.Proofs.IndentStackMono.MonoArr.le_last hm) (i - 1) (by omega) (1 + j) hjlt (by omega)
      have h2 := hm (i - 1) (by omega)
      simp only [show i - 1 + 1 = i by omega, hje] at h2 this
      omega
  subst hij
  exact hb (pendAt_iff.2 ⟨j, e, l, hs.slots.1, by rw [Nat.add_comm, Array.getElem?_eq_getElem hjlt, hje],
    by rw [Nat.add_comm]; exact hi, hes.1, hes.2⟩)

open L4YAML.Proofs.PendingKeySound in
/-- **The stamp at the fold's `:` step** (item 896): no slot at the `:`'s column, or a live key, and the
value's line is recorded: the park is not the explicit `:`'s. -/
lemma IndicatorStep.stamp {s_prep s' : ScannerState} (h_c : IndicatorStep s_prep s' ':')
    (hs : Sound s_prep) (h_nf : s_prep.inFlow = false) (hpk : s_prep.peek? = some ':')
    (h : (s_prep.simpleKey.possible = true ∧ KeyKept s_prep) ∨ ∀ (i l : Nat),
      s_prep.pendingKeys[i]? = some (some l) → s_prep.indentColumns[i]?.getD (-1) ≠ (s_prep.col : Int)) :
    s'.implicitValueLine = some s'.line := by
  have main : ∀ sd : ScannerState, Sound sd → sd.inFlow = false → sd.peek? = some ':' →
      ((sd.simpleKey.possible = true ∧ KeyKept sd) ∨ ∀ (i l : Nat),
        sd.pendingKeys[i]? = some (some l) → sd.indentColumns[i]?.getD (-1) ≠ (sd.col : Int)) →
      scanValue sd = .ok s' → s'.implicitValueLine = some s'.line := by
    intro sd hsd hnf hp hd hok
    refine L4YAML.Proofs.ColFloor.scanValue_stamps hp hok hsd hnf fun hf => ?_
    rcases hd with ⟨h1, h2⟩ | hd
    · rw [h2.clearKey, h1] at hf; cases hf
    · exact hd
  exact main _ (hs.of_eq (by split <;> rfl) (by split <;> rfl) (by split <;> rfl) (by split <;> rfl)
      (by split <;> rfl) (by split <;> rfl)) (by split <;> exact h_nf) (by split <;> exact hpk)
    (by split <;> exact h) (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h_c.2)

open L4YAML.Proofs.PendingKeySound in
/-- **The `:` of a key at the top level's column closes the level's pending `?`**. -/
lemma IndicatorStep.unpend_keyColon {s_prep s' : ScannerState} (h_c : IndicatorStep s_prep s' ':')
    (hs : Sound s_prep) (hm : L4YAML.Proofs.IndentStackMono.Mono s_prep) (h_nf : s_prep.inFlow = false)
    (h_poss : s_prep.simpleKey.possible = true) (h_nek : KeyKept s_prep)
    (h_at : (s_prep.simpleKey.pos.col : Int) = s_prep.currentIndent)
    {k : Nat} (hk : (k : Int) = s_prep.currentIndent) : pendAt s'.indents s'.pendingKeys k = false := by
  have main : ∀ sd : ScannerState, Sound sd → L4YAML.Proofs.IndentStackMono.Mono sd → sd.inFlow = false →
      sd.simpleKey = s_prep.simpleKey → sd.line = s_prep.line → sd.explicitKeyLine = s_prep.explicitKeyLine →
      sd.offset = s_prep.offset → sd.currentIndent = s_prep.currentIndent → scanValue sd = .ok s' →
      pendAt s'.indents s'.pendingKeys k = false := by
    intro sd hsd hmd hnf hsk hln hek hoff hci hok
    have h_id : scanValueClearKey sd = sd :=
      KeyKept.clearKey (fun l hl => by rw [hsk, hln, hoff]; exact h_nek l (by rw [← hek]; exact hl))
    cases hp : pendAt s'.indents s'.pendingKeys k
    · rfl
    · obtain ⟨j, e, l, hsz, h1, h2, -, h4⟩ := pendAt_iff.1 hp
      exact absurd (h4.trans (hk.trans hci.symm)) (scanValue_unmarks hok hsd hmd hnf
        (fun hp' => by rw [h_id, hsk, h_poss] at hp'; cases hp')
        (fun _ => by rw [h_id, hsk, hci]; exact Int.le_of_eq h_at) (j + 1) e ⟨hsz, h1, l, h2⟩)
  exact main _ (hs.of_eq (by split <;> rfl) (by split <;> rfl) (by split <;> rfl) (by split <;> rfl)
      (by split <;> rfl) (by split <;> rfl)) (hm.of_indents_eq (by split <;> rfl))
    (by split <;> exact h_nf) (by split <;> rfl) (by split <;> rfl) (by split <;> rfl) (by split <;> rfl)
    (by split <;> rfl) (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h_c.2)

open L4YAML.Proofs.PendingKeySound in
/-- A `?` marks its top slot only. -/
lemma IndicatorStep.marked_question_prep {s_prep s' : ScannerState} (h_c : IndicatorStep s_prep s' '?')
    (h_nf : s_prep.inFlow = false) (i : Nat) (e : IndentEntry) (h : Marked s' i e) :
    Marked s_prep i e ∨ i + 1 = s'.indents.size :=
  (scanKey_marked (by split <;> exact h_nf)
    (L4YAML.Proofs.StreamAccum.dispatchBlock_question_scanKey h_c.2) h).imp_left fun h => marksLe_ad _ i e h

open L4YAML.Proofs.PendingKeySound in
/-- A `?` marks its top slot only. -/
lemma IndicatorStep.marked_question {sc s_prep s' : ScannerState}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, '?'))) (h_c : IndicatorStep s_prep s' '?')
    (h_nf : s_prep.inFlow = false) (i : Nat) (e : IndentEntry) (h : Marked s' i e) :
    Marked sc i e ∨ i + 1 = s'.indents.size :=
  (h_c.marked_question_prep h_nf i e h).imp_left fun h => preprocess_marksLe h_pre i e h

/-- A block indicator's landing is no document marker: `-` before `--` is no entry candidate, and
`.` is no indicator. -/
lemma IndicatorStep.not_boundary {sc s_prep s' : ScannerState} {c : Char}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h : IndicatorStep s_prep s' c) : s_prep.col = 0 → atDocumentBoundary s_prep = false := by
  intro _
  have h_pk := preprocess_some_peek h_pre
  have h := h.2
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s at h
  have h_pk' : s.peek? = some c := by rw [← h_ad]; split <;> exact h_pk
  have h2 : atDocumentBoundary s = atDocumentBoundary s_prep := by
    rw [← h_ad]; split
    · unfold atDocumentBoundary atDocumentStart atDocumentEnd ScannerState.peekAt?; rfl
    · rfl
  rw [← h2]
  cases hb : atDocumentBoundary s with
  | false => rfl
  | true =>
    exfalso
    have h0 : s.peekAt? 0 = s.peek? := rfl
    unfold atDocumentBoundary atDocumentStart atDocumentEnd at hb
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
    unfold scanNextToken_dispatchBlockIndicators at h
    rcases hb with ⟨⟨⟨⟨-, ha⟩, hb1⟩, -⟩, -⟩ | ⟨⟨⟨⟨-, ha⟩, -⟩, -⟩, -⟩
    · rw [h0, h_pk'] at ha
      obtain rfl : c = '-' := Option.some.inj ha
      have : isBlockEntryCandidate s = false := by
        unfold isBlockEntryCandidate; rw [hb1]; rfl
      simp [this, pure, Except.pure] at h
    · rw [h0, h_pk'] at ha
      obtain rfl : c = '.' := Option.some.inj ha
      simp [pure, Except.pure] at h

/-- A block indicator spends a column: the state behind it is off a line's start. -/
lemma lineStart_of_indicator {sc s_prep s' : ScannerState} {c : Char}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : IndicatorStep s_prep s' c) : s'.col = 0 → s'.simpleKeyAllowed = true := by
  intro hz
  have := L4YAML.Proofs.LineOpenGuard.dispatchBlockIndicators_col_pos
    (by have hp := L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre; split <;> exact hp) h_c.2
  omega

/-- A `-` or `?` that lands right of the top level opens one level at its own column: the preprocess
popped nothing and the indicator pushes at the cursor. -/
lemma levelsOf_open_of_right {sc s_prep s' : ScannerState} {c : Char}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?') (h_noflow : s_prep.inFlow = false)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_right : s_prep.currentIndent < (s_prep.col : Int)) :
    levelsOf s' = ⟨s_prep.col, c == '-', false⟩ :: levelsOf sc := by
  have h1 : s_prep.indents = sc.indents := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 (h_c.not_boundary h_pre)) h_pre with h | h
    · exact h
    · omega
  have h_lvp : levelsOf s_prep = levelsOf sc :=
    levelsOf_congr h1 fun k => L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk h_pre
  have h_basep := L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base
  have h_monop := L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono
  rw [← h_lvp]
  obtain ⟨-, h_dispatch⟩ := h_c
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s_ad at h_dispatch
  have h3 : s_ad.indents = s_prep.indents ∧ s_ad.col = s_prep.col ∧ s_ad.inFlow = false ∧
      s_ad.currentIndent = s_prep.currentIndent ∧ s_ad.tokens = s_prep.tokens ∧
      s_ad.currentPos.col = s_prep.col := by
    rw [← h_ad]; split <;> exact ⟨rfl, rfl, h_noflow, rfl, rfl, rfl⟩
  obtain ⟨h_ind, h_col, h_nf, h_ci, h_tk, h_pc⟩ := h3
  have h_le : ∀ e' ∈ s_prep.indents.toList, e'.column < (s_prep.col : Int) := fun e' he' =>
    Int.lt_of_le_of_lt (h_monop.le_currentIndent _ (Array.mem_toList_iff.mp he')) h_right
  rcases hc with rfl | rfl
  · have hd := L4YAML.Proofs.StreamAccum.dispatchBlock_dash_scanBlockEntry h_dispatch
    have hk := L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_indents h_nf hd
    have htk := L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ hd
    unfold pushSequenceIndent at hk htk
    rw [ite_eq_left (by rw [h_ci, h_col]; exact h_right)] at hk
    simp only [h_nf, Bool.not_false, ↓reduceIte, ite_eq_left (show (s_ad.col : Int) > s_ad.currentIndent by
      rw [h_ci, h_col]; exact h_right)] at htk
    rw [levelsOf_push h_basep (hk.trans (by rw [← h_ind]; rfl)) (fun e' he' => by
      rw [htk]
      simp only [ScannerState.emit]
      rw [frameOf_push_right (by simpa [ScannerState.currentPos, h_col] using h_le e' he'),
        frameOf_push_plain _ (by simp), h_tk]), frameOf_seq _ rfl, h_col]
    simp [FrameLevel.ofEntry]
  · have hd := L4YAML.Proofs.StreamAccum.dispatchBlock_question_scanKey h_dispatch
    have hk := L4YAML.Proofs.PreprocessIndentStable.scanKey_indents h_nf hd
    have htk := L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ hd
    unfold pushMappingIndent at hk htk
    rw [ite_eq_left (by rw [h_ci, h_col]; exact h_right)] at hk
    simp only [h_nf, Bool.not_false, ↓reduceIte, ite_eq_left (show (s_ad.col : Int) > s_ad.currentIndent by
      rw [h_ci, h_col]; exact h_right)] at htk
    rw [levelsOf_push h_basep (hk.trans (by rw [← h_ind]; rfl)) (fun e' he' => by
      rw [htk]
      simp only [ScannerState.emit]
      rw [frameOf_push_right (by simpa [ScannerState.currentPos, h_col] using h_le e' he'),
        frameOf_push_plain _ (by simp), h_tk]), htk]
    simp only [ScannerState.emit]
    rw [frameOf_push_key (.inl rfl) (by simp [ScannerState.currentPos, h_col]), h_col]
    simp [FrameLevel.ofEntry]

lemma reverse_eq_getLast_cons {α : Type} (l : List α) (h : l ≠ []) :
    l.reverse = l.getLast h :: l.dropLast.reverse := by
  have := congrArg List.reverse (List.dropLast_concat_getLast h)
  simpa using this.symm

/-- Every entry above the sentinel stands at a column. -/
lemma mono_gt_sentinel {s : ScannerState} (hb : L4YAML.Proofs.IndentStackBase.SentinelBase s)
    (hm : L4YAML.Proofs.IndentStackMono.Mono s) :
    ∀ i (h : i < s.indents.size), 0 < i → -1 < s.indents[i].column
  | 0, _, h0 => absurd h0 (Nat.lt_irrefl 0)
  | i + 1, h, _ => by
    have hlt := hm i h
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have h3 : s.indents[0]'(by omega) = { column := -1, isSequence := false } := by
        have := hb
        rw [L4YAML.Proofs.IndentStackBase.SentinelBase, Array.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      rw [h3] at hlt; exact hlt
    · have := mono_gt_sentinel hb hm i (by omega) hi; omega

/-- The stack above the sentinel, innermost first: its top, and the entries below it, each left of
the top. -/
lemma stack_split {s : ScannerState} (hm : L4YAML.Proofs.IndentStackMono.Mono s) (hsz : 1 < s.indents.size) :
    ∃ top rest, (s.indents.toList.drop 1).reverse = top :: rest ∧ s.indents.back? = some top ∧
      ∀ e ∈ rest, (∃ i, ∃ h : i + 1 < s.indents.size, s.indents[i] = e ∧ 0 < i) ∧
        e.column < s.currentIndent := by
  have hne : s.indents.toList.drop 1 ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  refine ⟨_, _, reverse_eq_getLast_cons _ hne, ?_, ?_⟩
  · rw [Array.back?_eq_getElem?, ← Array.getElem?_toList, List.getLast_eq_getElem]
    simp only [List.getElem_drop, List.length_drop, Array.length_toList]
    rw [List.getElem?_eq_getElem (by simp; omega)]
    congr 2; omega
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp he)
    simp only [List.length_dropLast, List.length_drop, Array.length_toList] at hi
    refine ⟨⟨1 + i, by omega, by
      rw [List.getElem_dropLast, List.getElem_drop, Array.getElem_toList], by omega⟩, ?_⟩
    rw [List.getElem_dropLast, List.getElem_drop, Array.getElem_toList]
    have h1 := hm (1 + i) (by omega)
    have h2 := hm.le_currentIndent _ (Array.getElem_mem (i := 1 + i + 1) (by omega))
    omega

/-- **A `:` behind a saved key at the top level's column shuts the sequence above it** (item 731): the
stack is kept, the top entry stands bare, the entries below read as before. -/
lemma levelsOf_shut {s t : ScannerState} {k : Nat} {ks : List FrameLevel}
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase s)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono s) (hi : t.indents = s.indents) (h : WalkShut s t)
    (h_top : levelsOf s = FrameLevel.map k :: ks ∨
      levelsOf s = FrameLevel.seq k :: FrameLevel.map k :: ks) :
    levelsOf t = FrameLevel.map k :: ks := by
  have hne : levelsOf s ≠ [] := by rcases h_top with h | h <;> rw [h] <;> simp
  obtain ⟨l0, ks0, hl0⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨-, hsz, -, -⟩ := levelsOf_head hl0
  obtain ⟨top, rest, h_rev, h_back, h_rest⟩ := stack_split h_mono hsz
  have h_ci : s.currentIndent = top.column := by simp [ScannerState.currentIndent, h_back]
  have h_lp : levelsOf s = frameOf s.tokens top ++ rest.flatMap (frameOf s.tokens) := by
    unfold levelsOf; rw [h_rev, List.flatMap_cons]
  have h_topi : top = s.indents[s.indents.size - 1]'(by omega) := by
    rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem (by omega)] at h_back
    exact (Option.some.inj h_back).symm
  have h_ft : frameOf t.tokens top = [FrameLevel.ofEntry top] := by
    have := h (s.indents.size - 1) (by rw [hi]; omega)
    simp only [hi] at this
    rw [if_neg (by omega)] at this
    rw [h_topi]; exact this
  have h_fr : ∀ e ∈ rest, frameOf t.tokens e = frameOf s.tokens e := by
    intro e he
    obtain ⟨⟨i, hi', rfl, -⟩, -⟩ := h_rest e he
    have := h i (by rw [hi]; omega)
    simp only [hi] at this
    rw [if_pos hi'] at this
    exact this
  have h_lt : levelsOf t = FrameLevel.ofEntry top :: rest.flatMap (frameOf s.tokens) := by
    unfold levelsOf; rw [hi, h_rev, List.flatMap_cons, h_ft, flatMap_congr_mem rest h_fr]; rfl
  rw [h_lt]
  rw [h_lp] at h_top
  rcases frameOf_cases s.tokens top with hc | hc <;> rw [hc] at h_top
  · simp only [List.cons_append, List.nil_append] at h_top
    rcases h_top with h | h
    · exact absurd (congrArg FrameLevel.isSeq (List.cons.inj h).1) (by simp)
    · rw [(List.cons.inj (List.cons.inj h).2).1, (List.cons.inj (List.cons.inj h).2).2]
  · simp only [List.cons_append, List.nil_append] at h_top
    rcases h_top with h | h
    · rw [(List.cons.inj h).1, (List.cons.inj h).2]
    · exfalso
      have h1 := (List.cons.inj h).1
      have h2 := (List.cons.inj h).2
      cases rest with
      | nil => simp at h2
      | cons e r =>
        obtain ⟨⟨i, hi', hie, hpos⟩, hlt⟩ := h_rest e (List.mem_cons_self ..)
        have hge := mono_gt_sentinel h_base h_mono i (by omega) hpos
        rw [hie] at hge
        have hw : e.column.toNat = k := by
          rw [List.flatMap_cons] at h2
          rcases frameOf_cases s.tokens e with hc' | hc' <;> rw [hc'] at h2
          · simp only [List.cons_append, List.nil_append] at h2
            exact congrArg FrameLevel.width (List.cons.inj h2).1
          · simp only [List.cons_append, List.nil_append] at h2
            exact congrArg FrameLevel.width (List.cons.inj h2).1
        have hw' : top.column.toNat = k := congrArg FrameLevel.width h1
        omega

/-- **A `-` at a mapping level's column opens the sequence level above it** (item 729): the scanner
pushes no entry; its walk reads the sequence open at the column behind the `-`. -/
lemma levelsOf_dash_at_map {s_prep s' : ScannerState} {ks : List FrameLevel}
    (h_c : IndicatorStep s_prep s' '-') (h_noflow : s_prep.inFlow = false)
    (h_at : (s_prep.col : Int) ≤ s_prep.currentIndent)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono s_prep)
    (h_top : levelsOf s_prep = FrameLevel.map s_prep.col :: ks) :
    levelsOf s' = FrameLevel.seq s_prep.col :: levelsOf s_prep := by
  obtain ⟨-, hsz, -, -⟩ := levelsOf_head h_top
  obtain ⟨top, rest, h_rev, h_back, h_rest⟩ := stack_split h_mono hsz
  obtain ⟨-, h_dispatch⟩ := h_c
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s_ad at h_dispatch
  have h3 : s_ad.indents = s_prep.indents ∧ s_ad.col = s_prep.col ∧ s_ad.inFlow = false ∧
      s_ad.currentIndent = s_prep.currentIndent ∧ s_ad.tokens = s_prep.tokens ∧
      s_ad.currentPos.col = s_prep.col := by
    rw [← h_ad]; split <;> exact ⟨rfl, rfl, h_noflow, rfl, rfl, rfl⟩
  obtain ⟨h_ind, h_col, h_nf, h_ci, h_tk, h_pc⟩ := h3
  have hd := L4YAML.Proofs.StreamAccum.dispatchBlock_dash_scanBlockEntry h_dispatch
  have hk := L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_indents h_nf hd
  have htk := L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ hd
  unfold pushSequenceIndent at hk htk
  rw [ite_eq_right (by rw [h_ci, h_col]; intro h; omega)] at hk
  simp only [h_nf, Bool.not_false, ↓reduceIte,
    ite_eq_right (show ¬ ((s_ad.col : Int) > s_ad.currentIndent) by rw [h_ci, h_col]; omega)] at htk
  have h_i : s'.indents = s_prep.indents := hk.trans h_ind
  have h_ci' : s_prep.currentIndent = top.column := by simp [ScannerState.currentIndent, h_back]
  have h_lp : levelsOf s_prep = frameOf s_prep.tokens top ++ rest.flatMap (frameOf s_prep.tokens) := by
    unfold levelsOf; rw [h_rev, List.flatMap_cons]
  have h_ft : frameOf s_prep.tokens top = [FrameLevel.ofEntry top] ∧ top.isSequence = false ∧
      top.column = (s_prep.col : Int) := by
    rw [h_lp] at h_top
    unfold frameOf at h_top ⊢
    split at h_top
    · simp only [List.cons_append, List.cons.injEq] at h_top
      exact absurd (congrArg FrameLevel.isSeq h_top.1) (by simp)
    · rename_i hn
      rw [if_neg hn]
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h_top
      have hw := congrArg FrameLevel.width h_top.1
      have hq := congrArg FrameLevel.isSeq h_top.1
      simp only [FrameLevel.ofEntry, FrameLevel.width_map] at hw hq
      exact ⟨rfl, hq, by omega⟩
  have h_ls : levelsOf s' = frameOf s'.tokens top ++ rest.flatMap (frameOf s'.tokens) := by
    unfold levelsOf; rw [h_i, h_rev, List.flatMap_cons]
  rw [h_ls, h_lp, htk]
  simp only [ScannerState.emit]
  rw [frameOf_push_dash rfl (by
      show ((s_ad.currentPos.col : Nat) : Int) = _
      rw [h_pc, h_ft.2.2]) h_ft.2.1, h_tk, h_ft.1,
    flatMap_congr_mem rest fun e he => frameOf_push_right (by
      show e.column < ((s_ad.currentPos.col : Nat) : Int)
      rw [h_pc]; have := (h_rest e he).2; omega), h_ft.2.2]
  simp

/-- **The push at a landing**: a `-` or `?` at a line's indentation, right of the top level, opens a
level at its own column and parks behind the indicator; the level's frame is `seqOpen` / `mapOpen`
over the routes of the entries read at that column from the line's start. -/
lemma open_of_landing {sp_start sp_block sp_scan sp_mid sp_prep : SurfPos}
    {sc s_prep s' : ScannerState} {c : Char} {ev_c ev : List Event}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?')
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_col : sp_mid.col = 0)
    (h_ws : GStar SSWhite sp_mid sp_prep) (h_suf : sp_mid.chars <:+ sp_scan.chars)
    (h_lv : levelsOf s' = ⟨s_prep.col, c == '-', false⟩ :: levelsOf sc)
    (h_seq : ∀ sp_m ev_n, TBlockSeqEntries s_prep.col sp_mid sp_m ev_n →
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_m (ev_c ++ ev ++ ev_n))
    (h_map : c = '?' → ∀ sp_m ev_n, TBlockMapEntries s_prep.col sp_mid sp_m ev_n →
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_m (ev_c ++ ev ++ ev_n)) :
    TFrames0At sp_start sc s' := by
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  have h_pk := preprocess_some_peek h_pre
  have h_dispatch := h_c.2
  have h_next' := dispatchBlock_next_of_some h_noflow h_pk h_dispatch
  refine (L4YAML.Proofs.StreamAccum.gstar_white_sIndent_or_tab h_ws).elim (fun h_ind => ?_) (fun h_tab =>
    (L4YAML.Proofs.StreamAccum.tab_refutes_dispatch h_noflow h_corr h_suf h_col hcorr_prep h_ws h_tab
      h_pre h_dispatch).elim)
  obtain ⟨k, h_ind⟩ := h_ind
  have hk : sp_prep.col = k := by
    have := L4YAML.Proofs.StreamAccum.SIndent_col h_ind; rw [h_col] at this; omega
  have h_colk : s_prep.col = k := by rw [← hcorr_prep.col_eq]; exact hk
  rw [h_colk] at h_lv h_seq h_map
  have hcorr_ad := corr_of_allowDirectives_update hcorr_prep
  have hpeek_ad : (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).peek? = some c := by
    split <;> exact h_pk
  have h_nd := allowDirectives_update_false s_prep
  have hS_ad : TSLYamlStream sp_start (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) sp_block ev_c ev [] :=
    ⟨hS.stream, by
      rw [show (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).tokens = s_prep.tokens by
          split <;> rfl]
      exact (preprocess_goOut h_pre).trans hS.events⟩
  have h_nd' : s'.allowDirectives = false :=
    (L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h_dispatch).trans h_nd
  have h_base' : L4YAML.Proofs.IndentStackBase.SentinelBase s' :=
    L4YAML.Proofs.IndentStackBase.dispatchBlockIndicators_base h_dispatch
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq (by split <;> rfl))
  have h_mono' : L4YAML.Proofs.IndentStackMono.Mono s' :=
    L4YAML.Proofs.IndentStackMono.dispatchBlockIndicators_mono h_dispatch
      ((L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).of_indents_eq (by split <;> rfl))
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq (by split <;> rfl))
  rcases hc with rfl | rfl
  · obtain ⟨sp', -, -, hcorr', hS', hP'⟩ := dash_step
      (P := TResumeFrames (TDocStream sp_start sc) (FrameLevel.seq k :: pendLevels sc)) (n := k) hS_ad hcorr_ad hpeek_ad
      h_dispatch h_nd
      (fun _ _ _ hl hn he => TResumeFrames.seqOpen (fun sp_end ev' h => h_seq _ _ h) h_ind hl hn he)
      ⟨L4YAML.Proofs.StreamAccum.indicator_floor_dash_at_col hk hcorr_prep h_pre h_dispatch, (indentCeil_of_levels h_base' h_mono' h_lv (by first | rfl | simp [FrameLevel.width] | (simp [FrameLevel.width]; omega)))⟩ h_next' hk
    exact ⟨false, _, sp', _, _, _, hS', hP'.imp fun _ _ x => x.rideSeq (h_c.marksLe_dash h_pre h_noflow) h_lv,
      hcorr', nofun,
      (fun hd => by rw [h_nd'] at hd; cases hd), h_base', h_mono', lineStart_of_indicator h_pre h_c⟩
  · obtain ⟨sp', -, hcorr', hS', hP'⟩ := question_step
      (P := TResumeFrames (TDocStream sp_start sc) (FrameLevel.pending k :: pendLevels sc)) (k := k) hS_ad hcorr_ad hpeek_ad
      h_dispatch h_nd (by split <;> exact h_noflow)
      (fun _ _ _ hl hq hk => TResumeFrames.mapOpenPend (fun sp_end ev' h => h_map rfl _ _ h) h_ind hl hq hk)
      ⟨L4YAML.Proofs.StreamAccum.indicator_floor_question_at_col hk hcorr_prep
        (by split <;> exact h_noflow) h_pre h_dispatch, (indentCeil_of_levels h_base' h_mono' h_lv (by first | rfl | simp [FrameLevel.width] | (simp [FrameLevel.width]; omega)))⟩ h_next' hk
    exact ⟨false, _, sp', _, _, _, hS',
      hP'.imp fun _ _ x => x.ridePend (h_c.marked_question h_pre h_noflow) h_base' h_mono' h_lv, hcorr', nofun,
      (fun hd => by rw [h_nd'] at hd; cases hd), h_base', h_mono', lineStart_of_indicator h_pre h_c⟩

/-- **The root push at a landing**: `open_of_landing` over a node route at index `0` (`[183]` /
`[187]` behind the node's comments). -/
lemma rootOpen_of_landing {sp_start sp_block sp_scan sp_node sp_mid sp_prep : SurfPos}
    {sc s_prep s' : ScannerState} {c : Char} {ev_c ev : List Event}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?')
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_ssl : SSLComments sp_node sp_mid) (h_col : sp_mid.col = 0)
    (h_ws : GStar SSWhite sp_mid sp_prep) (h_suf : sp_mid.chars <:+ sp_scan.chars)
    (h_right : s_prep.currentIndent < (s_prep.col : Int))
    (h_node : ∀ sp_m ev_n, TBlockNode 0 .blockIn sp_node sp_m ev_n →
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_m (ev_c ++ ev ++ ev_n)) :
    TFrames0At sp_start sc s' :=
  open_of_landing hS h_corr h0 h_base h_mono h_pre h_c hc hcorr_prep h_col h_ws h_suf
    (levelsOf_open_of_right h_pre h_c hc (by
      unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl) h_base h_mono h_right)
    (fun sp_m ev_n h => h_node _ _ (by
      simpa [seqSpaces] using TBlockNode.blockSeq 0 .blockIn s_prep.col _ _ _ _ [] ev_n (.none _) h_ssl
        (by simpa [seqSpaces] using h)))
    (fun _ sp_m ev_n h => h_node _ _ (by
      simpa using TBlockNode.blockMap 0 .blockIn s_prep.col _ _ _ _ [] ev_n (.none _) h_ssl
        (by simpa using h)))

/-- **A park's routes over the entries at a column** `k` at or right of its reading index: `[183]` /
`[187]` read behind the park's comments close the park (`- a⏎  - b`, `a:⏎  - b`, `&x⏎- a`). -/
lemma TPendingNode.ContentPark.entriesRoute {P : SurfPos → List Event → Prop} {sp_scan sp_mid : SurfPos}
    {c : Char} {ev_c ev : List Event} {m k : Nat}
    (park : TPendingNode.ContentPark P sp_scan c ev_c m ev)
    (h_ssl : SSLComments sp_scan sp_mid) (hk : m ≤ k) :
    (∀ sp_m ev_n, TBlockSeqEntries k sp_mid sp_m ev_n → P sp_m (ev_c ++ ev ++ ev_n)) ∧
    (∀ sp_m ev_n, TBlockMapEntries k sp_mid sp_m ev_n → P sp_m (ev_c ++ ev ++ ev_n)) := by
  cases park with
  | block n ev_o h_close =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨fun sp_m ev_n h => h_close _ _ (.node _ _ _ _ _ (by
        simpa [seqSpaces] using TBlockNode.blockSeq (n + 1) .blockIn d _ _ _ _ [] ev_n (.none _) h_ssl
          (by simpa [seqSpaces] using h))),
      fun sp_m ev_n h => h_close _ _ (.node _ _ _ _ _ (by
        simpa using TBlockNode.blockMap (n + 1) .blockIn d _ _ _ _ [] ev_n (.none _) h_ssl
          (by simpa using h)))⟩
  | mapValue n ev_o h_close =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨fun sp_m ev_n h => h_close _ _ (by
        simpa [seqSpaces] using TBlockNode.blockSeq (n + 1) .blockOut (d + 1) _ _ _ _ [] ev_n (.none _) h_ssl
          (by have h' := h; rw [show n + 1 + d = n + 1 - 1 + (d + 1) by omega] at h'; exact h')),
      fun sp_m ev_n h => h_close _ _ (by
        simpa using TBlockNode.blockMap (n + 1) .blockOut d _ _ _ _ [] ev_n (.none _) h_ssl
          (by simpa using h))⟩
  | props _ sp_node sp_p ev_o ev_p h_sep h_props h_route h_value =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h_slot : TOpt (TSeq (Lift (SSeparate m .blockIn)) (TCNsProperties m .blockIn)) sp_node sp_scan
        ([] ++ ev_p) :=
      TOpt.some _ _ _ (TSeq.mk sp_node sp_p sp_scan [] ev_p ⟨h_sep, rfl⟩
        (TCNsProperties.blockIn_of_flowOut h_props))
    exact ⟨fun sp_m ev_n h => by
        simpa [List.append_assoc] using h_route _ _
          (TBlockNode.blockSeq m .blockIn d _ _ _ _ _ ev_n h_slot h_ssl (by simpa [seqSpaces] using h)),
      fun sp_m ev_n h => by
        simpa [List.append_assoc] using h_route _ _
          (TBlockNode.blockMap m .blockIn d _ _ _ _ _ ev_n h_slot h_ssl h)⟩
  | docStart ed h_doc_route =>
    exact ⟨fun sp_m ev_n h => h_doc_route _ _ (TAlt.left _ _ _ (by
        simpa [seqSpaces] using TBlockNode.blockSeq 0 .blockIn k _ _ _ _ [] ev_n (.none _) h_ssl
          (by simpa [seqSpaces] using h))),
      fun sp_m ev_n h => h_doc_route _ _ (TAlt.left _ _ _ (by
        simpa using TBlockNode.blockMap 0 .blockIn k _ _ _ _ [] ev_n (.none _) h_ssl
          (by simpa using h)))⟩

/-- **The nested push off a park** (item 609): a `-` or `?` right of the top level, behind a park the
content step is routed off, either lands on a later line — the park's floor puts its column at or
right of the park's reading index, and the level opens over the park's `entriesRoute` — or sits on the
park's own line. -/
lemma nestedOpen_of_park {sp_start sp_block sp_scan : SurfPos}
    {sc s_prep s' : ScannerState} {c : Char} {ev_c ev : List Event} {m : Nat}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?')
    (h_right : s_prep.currentIndent < (s_prep.col : Int))
    (park : TPendingNode.ContentPark (TResumeFrames (TDocStream sp_start sc) (pendLevels sc)) sp_scan c ev_c m ev)
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m)
    (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc) :
    TFrames0At sp_start sc s' ∨
      ∃ sp_prep, ScannerSurfCorr s_prep sp_prep ∧ GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0 := by
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep c h_pre
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
    preprocess_some_ssl_comments_landing sc _ s_prep c h_corr h_pre (GStar.nil _)
      (fun _ _ => h_next.gate)
  obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
  obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [preprocess_some_peek h_pre]; simp)
  rcases h_disj with ⟨h_ssl, h_col', -⟩ | ⟨rfl, h_col, -⟩
  · have h1 : s_prep.indents = sc.indents := by
      rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 (h_c.not_boundary h_pre)) h_pre with h | h
      · exact h
      · omega
    have hk : m ≤ s_prep.col := by
      have h := h_floor.2
      unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf at h
      rw [← L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq h1] at h
      omega
    obtain ⟨h_seq, h_map⟩ := park.entriesRoute h_ssl hk
    exact .inl (open_of_landing hS h_corr h0 h_base h_mono h_pre h_c hc hcorr_prep h_col' h_ws h_suf
      (levelsOf_open_of_right h_pre h_c hc (by
        unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl) h_base h_mono h_right)
      h_seq (fun _ => h_map))
  · exact .inr ⟨_, hcorr_prep, h_ws, h_col⟩

/-- **The sequence at its key's column, off a `:` / `?` park** (item 729): a `-` at the top mapping
level's column on a later line of the park pushes no level; the scanner's walk reads the sequence open
there, and the level opens over the park's value at `seq-spaces`. -/
lemma seqAtOpen_of_park {sp_start sp_block sp_scan : SurfPos}
    {sc s_prep s' : ScannerState} {ev_c ev : List Event} {n : Nat} {ks : List FrameLevel}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, '-')))
    (h_c : IndicatorStep s_prep s' '-')
    (h_at : (s_prep.col : Int) ≤ s_prep.currentIndent)
    (h_keep : sc.currentIndent ≤ s_prep.currentIndent)
    (h_top : levelsOf s_prep = FrameLevel.map s_prep.col :: ks)
    (h_close : ∀ sp_mid ev_n, TBlockNode (n + 1) .blockOut sp_scan sp_mid ev_n →
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev ++ ev_n))
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc (n + 1))
    (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc) :
    TFrames0At sp_start sc s' ∨
      ∃ sp_prep, ScannerSurfCorr s_prep sp_prep ∧ GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0 := by
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep '-' h_pre
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
    preprocess_some_ssl_comments_landing sc _ s_prep '-' h_corr h_pre (GStar.nil _)
      (fun _ _ => h_next.gate)
  obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
  obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [preprocess_some_peek h_pre]; simp)
  rcases h_disj with ⟨h_ssl, h_col', -⟩ | ⟨rfl, h_col, -⟩
  · have h1 : s_prep.indents = sc.indents :=
      L4YAML.Proofs.StreamAccum.preprocess_indents_eq_of_le h_pre h_mono h_keep
    have h_lvp : levelsOf s_prep = levelsOf sc :=
      levelsOf_congr h1 fun k => L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk h_pre
    have h_monop := L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono
    have h_w : (s_prep.col : Int) = s_prep.currentIndent :=
      levelsOf_head_width (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base) h_monop h_top
    have hk : n ≤ s_prep.col := by
      have h := h_floor.2
      unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf at h
      rw [← L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq h1] at h
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have h_noflow : s_prep.inFlow = false := by
      unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl
    exact .inl (open_of_landing hS h_corr h0 h_base h_mono h_pre h_c (.inl rfl) hcorr_prep h_col' h_ws h_suf
      (by rw [← h_lvp]; simpa using levelsOf_dash_at_map h_c h_noflow h_at h_monop h_top)
      (fun sp_m ev_n h => h_close _ _ (by
        simpa [seqSpaces] using TBlockNode.blockSeq (n + 1) .blockOut d _ _ _ _ [] ev_n (.none _) h_ssl
          (by rw [hd] at h; simpa [seqSpaces] using h)))
      (fun h => by cases h))
  · exact .inr ⟨_, hcorr_prep, h_ws, h_col⟩

/-- **The root push off the frames' depth-0 state**: where directives are allowed (the seed, behind
`...`) a `-` or `?` opens the first level, over the bare document's node at the landing. -/
lemma rootOpen_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0) (h_dir : sc.allowDirectives = true)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?') :
    TFrames0At sp_start sc s' := by
  have hnb := h_c.not_boundary h_pre
  obtain ⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, h_bdp, h_e, h_base, h_mono, h_ls⟩ := hT
  have h_lv0 := h_e h_dir
  have h_dpsc : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ h_pre]; exact h_c.1
  cases bT with
  | true => rw [h_bdp rfl] at h_dpsc; cases h_dpsc
  | false =>
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep c h_pre
  have h_pk := preprocess_some_peek h_pre
  have h_nw : ¬(c = ' ' ∨ c = '\t') := by rcases hc with rfl | rfl <;> decide
  have h_nb : L4YAML.CharPredicates.isLineBreakBool c = false := by rcases hc with rfl | rfl <;> decide
  have h_nc : c ≠ '#' := by rcases hc with rfl | rfl <;> decide
  -- no level is open: the preprocess leaves the sentinel alone, and the cursor is right of it
  have h_right : s_prep.currentIndent < (s_prep.col : Int) := by
    have h_sz : sc.indents.size ≤ 1 := by
      have h := congrArg List.length (levelsOf_eq_nil_iff.mp h_lv0)
      simp at h; omega
    have h_ci : s_prep.currentIndent = -1 := by
      rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 (h_c.not_boundary h_pre)) h_pre with h | h
      · exact (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).currentIndent_of_size_le_one (by rw [h]; exact h_sz)
      · unfold ScannerState.currentIndent at h ⊢
        cases hb : s_prep.indents.back? with
        | none => rfl
        | some e =>
          have he := L4YAML.Proofs.StreamAccum.preprocess_indents_subset h_pre e (Array.mem_of_back? hb)
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp he
          have hi0 : i = 0 := by omega
          subst hi0
          have hb0 := h_base
          rw [L4YAML.Proofs.IndentStackBase.SentinelBase, Array.getElem?_eq_getElem hi] at hb0
          rw [Option.some.inj hb0]
    rw [h_ci]; omega
  have hp : p = [] := by cases hP <;> rfl
  subst hp
  -- the landing, and the bare document's node route behind the park
  cases hP with
  | noPending _ _ h_col h_nodoc h_nil _ =>
    subst h_nil
    obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
      preprocess_some_ssl_comments_landing sc _ s_prep c h_corr h_pre (GStar.nil _)
        (fun _ h => absurd (by rw [← h_corr.col_eq]; exact h_col) h)
    obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
    obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [h_pk]; simp)
    rcases h_disj with ⟨h_ssl, h_col', -⟩ | ⟨-, h, -⟩
    · exact rootOpen_of_landing hS h_corr h0 h_base h_mono h_pre h_c hc hcorr_prep h_ssl h_col' h_ws h_suf h_right
        (fun sp_m ev_n h => by
          rw [pendLevels_nil h_lv0]; exact .bottom _ _ (fun hd => by
          simpa using TLYamlStream.bareRoute h_nodoc sp_m ev_n h (hd _ h_corr)))
    · exact absurd h_col h
  | pendingDocEnd _ _ _ h_marker h_line h_next _ =>
    obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
      preprocess_some_ssl_comments_landing sc _ s_prep c h_corr h_pre (GStar.nil _)
        (fun _ _ => h_next.gate)
    obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
    obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [h_pk]; simp)
    rcases h_disj with ⟨h_ssl, h_col', -⟩ | ⟨rfl, -⟩
    · exact rootOpen_of_landing hS h_corr h0 h_base h_mono h_pre h_c hc hcorr_prep
        (L4YAML.Proofs.StreamAccum.sslComments_refl_of_col0 h_col') h_col' h_ws
        (List.suffix_refl _ |>.trans h_suf) h_right
        (fun sp_m ev_n h => by
          rw [pendLevels_nil h_lv0]
          exact .bottom _ _ (fun hd => by
            simpa using TLYamlStream.suffixRoute hS.stream h_marker h_ssl sp_m ev_n h
              (docFree_read h_corr hcorr_prep hnb (sslComments_suffix h_ssl) (whites_shape h_ws) hd)))
    · exact (L4YAML.Proofs.LineOpenGuard.LineTailSuffix.no_content_across_whites h_line h_ws
        (L4YAML.Proofs.LineOpenGuard.head_of_peek hcorr_prep h_pk) h_nw h_nb h_nc).elim
  | pendingDocStart _ _ _ _ _ _ _ h_nodir => rw [h_dir] at h_nodir; cases h_nodir
  | pendingContent _ _ _ _ _ _ _ _ _ h_nodir => rw [h_dir] at h_nodir; cases h_nodir
  | pendingProps _ _ _ _ _ _ _ _ _ _ _ _ _ h_nodir => rw [h_dir] at h_nodir; cases h_nodir
  | pendingBlock _ _ _ _ _ _ _ _ h_nodir => rw [h_dir] at h_nodir; cases h_nodir
  | pendingMapValue _ _ _ _ _ _ _ _ h_nodir => rw [h_dir] at h_nodir; cases h_nodir
  | pendingKey _ _ _ _ _ _ _ _ h_nodir => rw [h_dir] at h_nodir; cases h_nodir
  | pendingBlockContent _ _ _ _ _ _ _ _ _ _ _ h_nodir => rw [h_dir] at h_nodir; cases h_nodir

/-- **The root push behind `---`**: the marker's line refuses the indicator (`dispatch_refutes_sameLine`),
so it lands on a later line and opens its level inside the explicit document, through the park's
route.  `h_doc`, `h_next` and `h_mark` are the `---` park's fields. -/
lemma rootOpen_of_docStart {sp_start sp_block sp_scan : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    {ev_c ed : List Event}
    (hS : TSLYamlStream sp_start sc sp_block ev_c (.beginDocument :: ed) [])
    (h_doc : ∀ sp_end eb, TLExplicitOpen sp_scan sp_end eb →
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_end (ev_c ++ .beginDocument :: ed ++ eb))
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc 0)
    (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc) (h_mark : MarkerLine sc)
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?') :
    TFrames0At sp_start sc s' := by
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep c h_pre
  have h_pk := preprocess_some_peek h_pre
  have h_right : s_prep.currentIndent < (s_prep.col : Int) := by
    have h1 := L4YAML.Proofs.StreamAccum.preprocess_currentIndent_le h_pre h_mono h_base
    have h2 : sc.currentIndent ≤ -1 := by
      rcases h_mark.2.2.1 with h | h
      · exact h
      · rw [h_base.currentIndent_of_size_le_one h]; exact Int.le_refl _
    omega
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
    preprocess_some_ssl_comments_landing sc _ s_prep c h_corr h_pre (GStar.nil _)
      (fun _ _ => h_next.gate)
  obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
  obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [h_pk]; simp)
  rcases h_disj with ⟨h_ssl, h_col', -⟩ | ⟨-, -, h_pay, -⟩
  · exact rootOpen_of_landing hS h_corr h0 h_base h_mono h_pre h_c hc hcorr_prep h_ssl h_col' h_ws h_suf h_right
      (fun sp_m ev_n h => by
        simpa using h_doc sp_m ev_n (TAlt.left _ _ _ h))
  · exact (L4YAML.Proofs.StreamAccum.dispatch_refutes_sameLine h_floor.1 h_mark.1 (Or.inr (Or.inl h_mark.2.1))
      (L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine sc s_prep c h_pre)
      (L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine sc s_prep c h_pre)
      (L4YAML.Proofs.StreamAccum.noflow_disp_of_noflow h_noflow) h_pay h_c.2).elim

/-- **The compact push behind a `-` or a `?`**: a `-` or `?` on the park's own line, right of the top
level, opens a level at its column `n + 1 + m` and parks behind the indicator; the level's frame is
`compactSeqOpen` / `compactMapOpen` over the park's route.  `h_close`, `h_col` and `h_sk` are the
`-` park's fields (`ctx` its `blockIn`) or the `?` park's (`blockOut`). -/
lemma compactOpen_of_block {sp_start sp_block sp_scan sp_prep : SurfPos} {sc s_prep s' : ScannerState}
    {c : Char} {n : Nat} {ctx : YamlContext} {ev_c ev : List Event}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_close : ∀ sp_mid ev_n, TBlockIndented n ctx sp_scan sp_mid ev_n →
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev ++ ev_n))
    (h_col : sp_scan.col = n + 1) (h_sk : sc.simpleKeyAllowed = true)
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?')
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep) (h_ws : GStar SSWhite sp_scan sp_prep)
    (h_right : s_prep.currentIndent < (s_prep.col : Int)) :
    TFrames0At sp_start sc s' := by
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  have h_pk := preprocess_some_peek h_pre
  have h_dispatch := h_c.2
  have h_next' := dispatchBlock_next_of_some h_noflow h_pk h_dispatch
  refine (L4YAML.Proofs.StreamAccum.gstar_white_sIndent_or_tab h_ws).elim (fun h_ind => ?_) (fun h_tab =>
    (L4YAML.Proofs.StreamAccum.tab_refutes_dispatch_inline h_noflow h_sk h_corr hcorr_prep h_tab
      h_pre h_dispatch).elim)
  obtain ⟨m, h_ind⟩ := h_ind
  have hk : sp_prep.col = n + 1 + m := by
    have := L4YAML.Proofs.StreamAccum.SIndent_col h_ind; omega
  have h_colk : s_prep.col = n + 1 + m := by rw [← hcorr_prep.col_eq]; exact hk
  have h_lv := levelsOf_open_of_right h_pre h_c hc h_noflow h_base h_mono h_right
  rw [h_colk] at h_lv
  have hcorr_ad := corr_of_allowDirectives_update hcorr_prep
  have hpeek_ad : (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).peek? = some c := by
    split <;> exact h_pk
  have h_nd := allowDirectives_update_false s_prep
  have hS_ad : TSLYamlStream sp_start (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) sp_block ev_c ev [] :=
    ⟨hS.stream, by
      rw [show (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).tokens = s_prep.tokens by
          split <;> rfl]
      exact (preprocess_goOut h_pre).trans hS.events⟩
  have h_nd' : s'.allowDirectives = false :=
    (L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h_dispatch).trans h_nd
  have h_base' : L4YAML.Proofs.IndentStackBase.SentinelBase s' :=
    L4YAML.Proofs.IndentStackBase.dispatchBlockIndicators_base h_dispatch
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq (by split <;> rfl))
  have h_mono' : L4YAML.Proofs.IndentStackMono.Mono s' :=
    L4YAML.Proofs.IndentStackMono.dispatchBlockIndicators_mono h_dispatch
      ((L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).of_indents_eq (by split <;> rfl))
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq (by split <;> rfl))
  rcases hc with rfl | rfl
  · obtain ⟨sp', -, -, hcorr', hS', hP'⟩ := dash_step
      (P := TResumeFrames (TDocStream sp_start sc) (FrameLevel.seq (n + 1 + m) :: pendLevels sc)) (n := n + 1 + m)
      hS_ad hcorr_ad hpeek_ad h_dispatch h_nd
      (fun _ _ _ hl hn he => TResumeFrames.compactSeqOpen h_close h_ind hl hn he)
      ⟨L4YAML.Proofs.StreamAccum.indicator_floor_dash_at_col hk hcorr_prep h_pre h_dispatch, (indentCeil_of_levels h_base' h_mono' h_lv (by first | rfl | simp [FrameLevel.width] | (simp [FrameLevel.width]; omega)))⟩ h_next' hk
    exact ⟨false, _, sp', _, _, _, hS', hP'.imp fun _ _ x => x.rideSeq (h_c.marksLe_dash h_pre h_noflow) h_lv, hcorr', nofun,
      (fun hd => by rw [h_nd'] at hd; cases hd), h_base', h_mono', lineStart_of_indicator h_pre h_c⟩
  · obtain ⟨sp', -, hcorr', hS', hP'⟩ := question_step
      (P := TResumeFrames (TDocStream sp_start sc) (FrameLevel.pending (n + 1 + m) :: pendLevels sc)) (k := n + 1 + m)
      hS_ad hcorr_ad hpeek_ad h_dispatch h_nd (by split <;> exact h_noflow)
      (fun _ _ _ hl hq hk => TResumeFrames.compactMapOpenPend h_close h_ind hl hq hk)
      ⟨L4YAML.Proofs.StreamAccum.indicator_floor_question_at_col hk hcorr_prep
        (by split <;> exact h_noflow) h_pre h_dispatch, (indentCeil_of_levels h_base' h_mono' h_lv (by first | rfl | simp [FrameLevel.width] | (simp [FrameLevel.width]; omega)))⟩ h_next' hk
    exact ⟨false, _, sp', _, _, _, hS', hP'.imp fun _ _ x => x.ridePend (h_c.marked_question h_pre h_noflow) h_base' h_mono' h_lv, hcorr', nofun,
      (fun hd => by rw [h_nd'] at hd; cases hd), h_base', h_mono', lineStart_of_indicator h_pre h_c⟩

/-- `scanValue`'s indent stack is the prepared state's. -/
lemma scanValue_indents_eq {s s' : ScannerState} (h : scanValue s = .ok s') :
    s'.indents = (scanValuePrepare (scanValueClearKey s)).indents := by
  unfold scanValue at h
  simp only [bind, Except.bind] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Except.ok.injEq] at h; subst h
  simp [L4YAML.Proofs.ScannerLoopInvariant.advance_indents,
    L4YAML.Proofs.PreprocessIndentStable.emit_indents]

/-- **A `:` on a fresh key at the cursor, right of the top level and with no `?` pending on another
line, opens a mapping level at the cursor**: the preprocess pops nothing, `scanValueClearKey` is the identity and
`scanValuePrepare` pushes at the saved key's column. -/
lemma levelsOf_open_colon_of_right {sc s_prep s' : ScannerState}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':') (h_noflow : s_prep.inFlow = false)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_right : s_prep.currentIndent < (s_prep.col : Int))
    (h_poss : s_prep.simpleKey.possible = true) (h_pcol : s_prep.simpleKey.pos.col = s_prep.col)
    (h_nek : ∀ l, s_prep.explicitKeyLine = some l → l = s_prep.line)
    (h_walk : ColonWalk s_prep s') :
    levelsOf s' = FrameLevel.map s_prep.col :: levelsOf sc := by
  have h1 : s_prep.indents = sc.indents := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 (h_c.not_boundary h_pre)) h_pre with h | h
    · exact h
    · omega
  obtain ⟨-, h_dispatch⟩ := h_c
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s_ad at h_dispatch
  have h3 : s_ad.indents = sc.indents ∧ s_ad.inFlow = false ∧
      s_ad.currentIndent = s_prep.currentIndent ∧ s_ad.simpleKey = s_prep.simpleKey ∧
      (∀ l, s_ad.explicitKeyLine = some l → l = s_ad.line) := by
    rw [← h_ad, ← h1]; split <;> exact ⟨rfl, h_noflow, rfl, rfl, h_nek⟩
  obtain ⟨h_ind, h_nf, h_ci, h_sk, h_ek⟩ := h3
  have hk := scanValue_indents_eq (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h_dispatch)
  have h_id : scanValueClearKey s_ad = s_ad := by
    unfold scanValueClearKey
    cases h_e : s_ad.explicitKeyLine with
    | none => rfl
    | some l => simp [h_ek l h_e]
  have h_gt : (s_ad.simpleKey.pos.col : Int) > s_ad.currentIndent := by
    rw [h_sk, h_pcol, h_ci]; exact h_right
  rw [h_id] at hk
  unfold scanValuePrepare at hk
  simp only [h_sk ▸ h_poss, h_nf, h_gt, ite_true, Bool.not_false] at hk
  rw [levelsOf_kept_push (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base)
    (hk.trans (by rw [h_ind, h1])) (h_walk.kept h_right fun _ => by rw [h_pcol]; exact h_right),
    levelsOf_congr h1 fun k => L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk h_pre, h_sk, h_pcol]
  simp [FrameLevel.ofEntry]

/-- The saved key's two slots after the preprocess are `placeholder`s, read at the dispatch state. -/
lemma slots_of_akpi {sc s_prep : ScannerState}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_akpi : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv sc) :
    (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).simpleKey.possible = true →
      ∀ i t, i = (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).simpleKey.tokenIndex ∨
        i = (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).simpleKey.tokenIndex + 1 →
      (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).tokens.toList[i]? = some t →
      t.val = .placeholder := by
    rw [show (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).tokens = s_prep.tokens by
          split <;> rfl,
      show (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).simpleKey = s_prep.simpleKey by
          split <;> rfl]
    intro hp i t hi ht
    obtain ⟨h1, h2, h3, h4⟩ :=
      (L4YAML.Proofs.ScannerPlainScalarValid.preprocess_preserves_AllKeysPlaceholderInv
        sc s_prep ':' h_pre h_akpi).1 hp
    rw [Array.getElem?_toList] at ht
    rcases hi with rfl | rfl
    · rw [Array.getElem?_eq_getElem h1] at ht
      cases ht; exact h3 h1
    · rw [Array.getElem?_eq_getElem h2] at ht
      cases ht; exact h4 h2

/-- **The compact `:` behind a `-`** (`- : a`): a `:` on the park's own line, right of the top level,
with no `?` pending on another line, opens a mapping level at its column `n + 1 + m` on an empty key and parks behind
the indicator; the level's frame is `compactMapOpen` over the park's route at `[195]`'s empty key.
`h_close`, `h_col` and `h_sk` are the `-` park's fields; the saved key's slots are the scanner's
`AllKeysPlaceholderInv`. -/
lemma compactColon_of_block {sp_start sp_block sp_scan sp_prep : SurfPos} {sc s_prep s' : ScannerState}
    {n : Nat} {ctx : YamlContext} {ev_c ev : List Event}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_close : ∀ sp_mid ev_n, TBlockIndented n ctx sp_scan sp_mid ev_n →
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev ++ ev_n))
    (h_col : sp_scan.col = n + 1) (h_sk : sc.simpleKeyAllowed = true)
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_akpi : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':') (h_walk : ColonWalk s_prep s')
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep) (h_ws : GStar SSWhite sp_scan sp_prep)
    (h_right : s_prep.currentIndent < (s_prep.col : Int))
    (h_nek : ∀ l, s_prep.explicitKeyLine = some l → l = s_prep.line)
    (h_sound : L4YAML.Proofs.PendingKeySound.Sound sc) :
    TFrames0At sp_start sc s' := by
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  have h_pk := preprocess_some_peek h_pre
  have h_dispatch := h_c.2
  have h_next' := dispatchBlock_next_of_some h_noflow h_pk h_dispatch
  refine (L4YAML.Proofs.StreamAccum.gstar_white_sIndent_or_tab h_ws).elim (fun h_ind => ?_) (fun h_tab =>
    (L4YAML.Proofs.StreamAccum.tab_refutes_dispatch_inline h_noflow h_sk h_corr hcorr_prep h_tab
      h_pre h_dispatch).elim)
  obtain ⟨m, h_ind⟩ := h_ind
  have hk : sp_prep.col = n + 1 + m := by
    have := L4YAML.Proofs.StreamAccum.SIndent_col h_ind; omega
  have h_colk : s_prep.col = n + 1 + m := by rw [← hcorr_prep.col_eq]; exact hk
  obtain ⟨h_poss, h_pcol⟩ := L4YAML.Proofs.StreamAccum.preprocess_saved_key_col h_sk h_noflow h_pre
  have h_lv := levelsOf_open_colon_of_right h_pre h_c h_noflow h_base h_right h_poss h_pcol h_nek h_walk
  rw [h_colk] at h_lv
  have hcorr_ad := corr_of_allowDirectives_update hcorr_prep
  have hpeek_ad : (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).peek? = some ':' := by
    split <;> exact h_pk
  have h_nd := allowDirectives_update_false s_prep
  have hS_ad : TSLYamlStream sp_start (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) sp_block ev_c ev [] :=
    ⟨hS.stream, by
      rw [show (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).tokens = s_prep.tokens by
          split <;> rfl]
      exact (preprocess_goOut h_pre).trans hS.events⟩
  have h_slots := slots_of_akpi h_pre h_akpi
  have h_nd' : s'.allowDirectives = false :=
    (L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h_dispatch).trans h_nd
  have h_base' : L4YAML.Proofs.IndentStackBase.SentinelBase s' :=
    L4YAML.Proofs.IndentStackBase.dispatchBlockIndicators_base h_dispatch
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq (by split <;> rfl))
  have h_mono' : L4YAML.Proofs.IndentStackMono.Mono s' :=
    L4YAML.Proofs.IndentStackMono.dispatchBlockIndicators_mono h_dispatch
      ((L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).of_indents_eq (by split <;> rfl))
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq (by split <;> rfl))
  obtain ⟨sp', -, hcorr', hS', hP'⟩ := indicator_step_park hS_ad hcorr_ad hpeek_ad h_dispatch h_nd
    (by split <;> exact h_noflow) h_slots
    (TResumeFrames.compactColonEmptyRoute h_close h_ind
      ⟨L4YAML.Proofs.StreamAccum.indicator_floor_colon_at_col hk hcorr_prep
        (by split <;> exact h_noflow) h_sk h_pre h_dispatch, (indentCeil_of_levels h_base' h_mono' h_lv (by first | rfl | simp [FrameLevel.width] | (simp [FrameLevel.width]; omega)))⟩
      (h_c.stamp (L4YAML.Proofs.PendingKeySound.preprocess_sound h_pre h_sound h_mono) h_noflow h_pk (.inr (slots_ne_of_right (L4YAML.Proofs.PendingKeySound.preprocess_sound h_pre h_sound h_mono) (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono) h_right)))) h_next'
  exact ⟨false, _, sp', _, _, _, hS',
    hP'.imp fun _ _ x => x.rideMap (h_c.marksLe_colon h_pre) h_c.marksLe_colon_prep
      (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono) (by rw [← h_colk]; exact h_right) h_lv, hcorr', nofun,
    (fun hd => by rw [h_nd'] at hd; cases hd), h_base', h_mono', lineStart_of_indicator h_pre h_c⟩

/-- **What the frames' state does not give a `-` / `?` that opens a level**: a finished content node
at the cursor (the frames' sibling and dedent steps), or a park the indicator is not compact behind —
a `:` park or a property run, on the park's own line since item 609 (`nestedOpen_of_park` takes the
later line) — with the park's route into the frames, its floor and its separator.  Sides to consume. -/
@[expose] def IndicatorResidue (sp_start : SurfPos) (sc : ScannerState) (c : Char) : Prop :=
  OpenFinished sp_start sc ∨
    ∃ sp_block sp_scan ev_c m ev, TSLYamlStream sp_start sc sp_block ev_c ev [] ∧ ScannerSurfCorr sc sp_scan ∧
      TPendingNode.ContentPark (TResumeFrames (TDocStream sp_start sc) (pendLevels sc)) sp_scan c ev_c m ev ∧
      L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m ∧ L4YAML.Proofs.StreamAccum.NextIsSep sc ∧
      ¬ NodeLast sc

/-- What `indicatorOpen_of_frames0` leaves right of the top level (item 693): `OpenFinished`, or a `:`
park or a property run with the indicator on the park's own line — the park's last token no `-` / `?`,
the white run from the park to the indicator.  Every position is the scanner's. -/
@[expose] def IndicatorOpenResidue (sp_start : SurfPos) (sc s_prep : ScannerState) (c : Char) : Prop :=
  OpenFinished sp_start sc ∨
    ((∃ sp_block sp_scan ev_c m ev, TSLYamlStream sp_start sc sp_block ev_c ev [] ∧ ScannerSurfCorr sc sp_scan ∧
      TPendingNode.ContentPark (TResumeFrames (TDocStream sp_start sc) (pendLevels sc)) sp_scan c ev_c m ev ∧
      L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m ∧ L4YAML.Proofs.StreamAccum.NextIsSep sc ∧
      ¬ NodeLast sc) ∧ ¬ EntryLast sc ∧
    (1 ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf sc ∨ PropLast sc) ∧
    ∃ sp_scan sp_prep, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_prep ∧
      GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0)

/-- **The `-` / `?` that opens a level, off the frames' depth-0 state**: the root push where
directives are allowed and behind `---`, the compact push behind a `-` / `?` on its own line, the
nested push on a later line of a `-`, `?`, `:` park or a property run; the rest is `IndicatorOpenResidue`,
or the indicator landed at or left of the top level. -/
lemma indicatorOpen_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?') :
    TFrames0At sp_start sc s' ∨ IndicatorOpenResidue sp_start sc s_prep c ∨ (s_prep.col : Int) ≤ s_prep.currentIndent := by
  by_cases h_dir : sc.allowDirectives = true
  · exact .inl (rootOpen_of_frames0 hT h0 h_dir h_pre h_c hc)
  by_cases h_left : (s_prep.col : Int) ≤ s_prep.currentIndent
  · exact .inr (.inr h_left)
  have h_right : s_prep.currentIndent < (s_prep.col : Int) := by omega
  obtain ⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, h_bdp, h_e, h_base, h_mono, h_ls⟩ := hT
  have h_dpsc : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ h_pre]; exact h_c.1
  have h_value : c ≠ '&' ∧ c ≠ '!' ∧ c ≠ '*' := by rcases hc with rfl | rfl <;> decide
  cases bT with
  | true => rw [h_bdp rfl] at h_dpsc; cases h_dpsc
  | false =>
  cases hP with
  | noPending _ _ _ _ _ hd => exact absurd hd h_dir
  | pendingDocEnd _ _ _ _ _ _ hd => exact absurd hd h_dir
  | pendingDocStart _ _ _ ed h_doc h_floor h_next _ h_mark =>
    exact .inl (rootOpen_of_docStart hS h_doc h_floor h_next h_mark h_corr h0 h_base h_mono h_pre h_c hc)
  | pendingContent _ _ sp_gram _ _ h_closable h_run _ h_off _ h_last =>
    exact .inr (.inl (.inl ⟨_, sp_gram, h_corr, by rw [hS.events]; exact fun hn sp h => (h_closable hn sp h).close,
      h_run, h_off, h_last⟩))
  | pendingProps _ _ sp_node sp_p n _ ev_o ev_p h_sep h_props h_route h_floor h_next _ _ h_ent h_tab h_nl h_pl =>
    rcases nestedOpen_of_park hS h_corr h0 h_base h_mono h_pre h_c hc h_right
      (.props n sp_node sp_p ev_o ev_p h_sep h_props h_route h_value h_tab) h_floor h_next with
      h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr (.inl (.inr ⟨⟨_, _, _, n, _, hS, h_corr,
        .props n sp_node sp_p ev_o ev_p h_sep h_props h_route h_value h_tab, h_floor, h_next, h_nl⟩, h_ent,
        .inr h_pl, _, _, h_corr, hcp, hw, hcol⟩))
  | pendingBlock _ _ n _ _ h_close h_floor h_next _ h_col h_sk =>
    rcases nestedOpen_of_park hS h_corr h0 h_base h_mono h_pre h_c hc h_right
      (.block n _ h_close) h_floor h_next with h | ⟨sp_prep, hcorr_prep, h_ws, -⟩
    · exact .inl h
    · exact .inl (compactOpen_of_block hS h_close h_col h_sk h_corr h0 h_base h_mono h_pre h_c hc hcorr_prep
        h_ws h_right)
  | pendingMapValue _ _ n _ _ h_close h_floor h_next _ h_ent h_nl =>
    rcases nestedOpen_of_park hS h_corr h0 h_base h_mono h_pre h_c hc h_right
      (.mapValue n _ h_close) h_floor h_next with h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr (.inl (.inr ⟨⟨_, _, _, n + 1, _, hS, h_corr, .mapValue n _ h_close, h_floor, h_next, h_nl⟩,
        h_ent, (.inl (by have := h_floor.2; omega)), _, _, h_corr, hcp, hw, hcol⟩))
  | pendingKey _ _ n _ _ h_close h_floor h_next _ h_col h_sk =>
    rcases nestedOpen_of_park hS h_corr h0 h_base h_mono h_pre h_c hc h_right
      (.mapValue n _ (fun _ _ h => h_close _ _ (.node _ _ _ _ _ h))) h_floor h_next with
      h | ⟨sp_prep, hcorr_prep, h_ws, -⟩
    · exact .inl h
    · exact .inl (compactOpen_of_block hS h_close h_col h_sk h_corr h0 h_base h_mono h_pre h_c hc hcorr_prep
        h_ws h_right)
  | pendingBlockContent _ _ sp_gram _ _ _ h_closable _ h_run _ h_off _ h_last =>
    exact .inr (.inl (.inl ⟨_, sp_gram, h_corr, by rw [hS.events]; exact fun hn sp h => (h_closable hn sp h).close,
      h_run, h_off, .inl h_last⟩))

/-- A `-` at the top mapping level's column, the preprocess having popped nothing (item 729): where the
sequence at its key's column opens.  Decidable on the two states. -/
@[expose] def SeqAt (sc s_prep : ScannerState) (c : Char) : Prop :=
  c = '-' ∧ sc.currentIndent ≤ s_prep.currentIndent ∧
    ∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks

/-- What `seqAt_of_frames0` leaves (item 729): a finished node or a property run before the `-`, a `-`
park whose `-` stands left of it (item 741), or the `-` on the park's own line.  Every position is the
scanner's. -/
@[expose] def SeqAtResidue (sc s_prep : ScannerState) : Prop :=
  NodeLast sc ∨ PropLast sc ∨
    (∃ t, sc.tokens.back? = some t ∧ t.val = .blockEntry ∧ t.pos.col < s_prep.col) ∨
    ∃ sp_scan sp_prep, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_prep ∧
      GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0

/-- **The sequence at its key's column, off the frames' depth-0 state** (item 729): behind a `:` or
`?` park, on a later line, the `-` at the top mapping level's column opens the sequence level over
the park's value; the rest is `SeqAtResidue`. -/
lemma seqAt_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {ks : List FrameLevel}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, '-')))
    (h_c : IndicatorStep s_prep s' '-')
    (h_at : (s_prep.col : Int) ≤ s_prep.currentIndent)
    (h_keep : sc.currentIndent ≤ s_prep.currentIndent)
    (h_top : levelsOf s_prep = FrameLevel.map s_prep.col :: ks) :
    TFrames0At sp_start sc s' ∨ SeqAtResidue sc s_prep := by
  obtain ⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, h_bdp, h_e, h_base, h_mono, h_ls⟩ := hT
  have h_dpsc : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ h_pre]; exact h_c.1
  have h_w : (s_prep.col : Int) = s_prep.currentIndent :=
    levelsOf_head_width (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base)
      (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono) h_top
  have h_le := L4YAML.Proofs.StreamAccum.preprocess_currentIndent_le h_pre h_mono h_base
  cases bT with
  | true => rw [h_bdp rfl] at h_dpsc; cases h_dpsc
  | false =>
  cases hP with
  | noPending _ _ _ _ _ _ _ h_t => omega
  | pendingDocEnd _ _ _ _ _ _ _ _ h_t => omega
  | pendingDocStart _ _ _ _ _ _ _ _ _ h_t => omega
  | pendingContent _ _ _ _ _ _ _ _ _ _ h_last =>
    exact h_last.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h.1)))
  | pendingProps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h_pl => exact .inr (.inr (.inl h_pl))
  | pendingBlock _ _ n _ _ h_close h_floor h_next _ h_col h_sk _ h_dash =>
    -- the `-` stands at the top level's column, so the walk reads a sequence there: no mapping on top
    obtain ⟨t, hb, hv, hc⟩ := h_dash
    have h := h_floor.2
    unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf at h
    by_cases hn : (n : Int) = s_prep.currentIndent
    rotate_left
    · exact .inr (.inr (.inr (.inl ⟨t, hb, hv, by omega⟩)))
    exfalso
    have hwalk : sameIndentSequenceOpen s_prep.tokens s_prep.currentIndent = true := by
      rw [L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk h_pre, ← hn]
      exact walk_of_dash_last hb hv hc
    have := levelsOf_head_seq h_top hwalk
    simp [FrameLevel.map] at this
  | pendingMapValue _ _ n _ _ h_close h_floor h_next _ h_ent h_nl =>
    rcases seqAtOpen_of_park hS h_corr h0 h_base h_mono h_pre h_c h_at h_keep h_top h_close h_floor h_next with
      h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr (.inr (.inr (.inr ⟨_, _, h_corr, hcp, hw, hcol⟩)))
  | pendingKey _ _ n _ _ h_close h_floor h_next _ h_col h_sk =>
    rcases seqAtOpen_of_park hS h_corr h0 h_base h_mono h_pre h_c h_at h_keep h_top
      (fun _ _ h => h_close _ _ (.node _ _ _ _ _ h)) h_floor h_next with h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr (.inr (.inr (.inr ⟨_, _, h_corr, hcp, hw, hcol⟩)))
  | pendingBlockContent _ _ _ _ _ _ _ _ _ _ _ _ h_last => exact .inr (.inl h_last)

/-- A popped indentation entry was the innermost level. -/
lemma levelsOf_pop {s t : ScannerState} (hsz : 1 < s.indents.size) (ht : t.indents = s.indents.pop)
    (hw : ∀ k, sameIndentSequenceOpen t.tokens k = sameIndentSequenceOpen s.tokens k) :
    ∃ ks₁, levelsOf s = ks₁ ++ levelsOf t := by
  have hsz' : 1 < s.indents.toList.length := by simpa using hsz
  have hf : frameOf t.tokens = frameOf s.tokens := by funext e; unfold frameOf; rw [hw]
  unfold levelsOf
  rw [ht, Array.toList_pop, hf]
  generalize s.indents.toList = l at hsz'
  match l, hsz' with
  | a :: l', hsz' =>
    have hne : l' ≠ [] := by rintro rfl; simp at hsz'
    rw [List.dropLast_cons_of_ne_nil hne]
    refine ⟨frameOf s.tokens (l'.getLast hne), ?_⟩
    have h1 : (a :: l').drop 1 = l'.dropLast ++ [l'.getLast hne] := by
      simp [List.dropLast_concat_getLast]
    rw [h1]
    simp

/-- An unwind only pops and emits block ends: the levels after it are a suffix of the levels before,
and the scanner's walk reads the same. -/
lemma levelsOf_unwindLoop_suffix : ∀ (fuel : Nat) (s : ScannerState) (col : Int),
    (∃ ks₁, levelsOf s = ks₁ ++ levelsOf (unwindIndentsLoop s col fuel)) ∧
      ∀ k, sameIndentSequenceOpen (unwindIndentsLoop s col fuel).tokens k = sameIndentSequenceOpen s.tokens k := by
  intro fuel
  induction fuel with
  | zero => intro s col; exact ⟨⟨[], by simp [unwindIndentsLoop]⟩, fun _ => by simp [unwindIndentsLoop]⟩
  | succ fuel ih =>
    intro s col
    unfold unwindIndentsLoop
    split
    · rename_i hguard
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      have step : ∀ t : ScannerState, t.indents = s.indents.pop →
          (∀ k, sameIndentSequenceOpen t.tokens k = sameIndentSequenceOpen s.tokens k) →
          (∃ ks₁, levelsOf s = ks₁ ++ levelsOf (unwindIndentsLoop t col fuel)) ∧
            ∀ k, sameIndentSequenceOpen (unwindIndentsLoop t col fuel).tokens k =
              sameIndentSequenceOpen s.tokens k := fun t ht hw => by
        obtain ⟨e, he⟩ := levelsOf_pop hguard.2 ht hw
        obtain ⟨⟨ks₁, h⟩, hw'⟩ := ih t col
        exact ⟨⟨e ++ ks₁, he.trans (by rw [List.append_assoc, ← h])⟩, fun k => (hw' k).trans (hw k)⟩
      exact step _ (by
        show (s.emit .blockEnd).indents.pop = _
        rw [L4YAML.Proofs.PreprocessIndentStable.emit_indents]) (fun k => by
        show sameIndentSequenceOpen (s.emit .blockEnd).tokens k = _
        simp only [ScannerState.emit]
        rw [walk_push]; simp)
    · exact ⟨⟨[], by simp⟩, fun _ => rfl⟩

/-- The preprocess only pops: the levels after it are a suffix of the levels before. -/
lemma levelsOf_preprocess_suffix {sc s_prep : ScannerState} {c : Char}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    ∃ ks₁, levelsOf sc = ks₁ ++ levelsOf s_prep := by
  obtain ⟨s_u, s_skip, hsk, h_save, h_cases⟩ :=
    L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h_pre
  have h_skip : s_skip.indents = sc.indents :=
    L4YAML.Proofs.PreprocessIndentStable.skipToContent_preserves_indents sc s_skip hsk
  have h_tk : s_skip.tokens = sc.tokens :=
    L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_tokens _ _ hsk
  have h2 : levelsOf sc = levelsOf s_skip := (levelsOf_congr h_skip fun k => by rw [h_tk]).symm
  have h_u : (∃ ks₁, levelsOf s_skip = ks₁ ++ levelsOf s_u) ∧
      ∀ k, sameIndentSequenceOpen s_u.tokens k = sameIndentSequenceOpen s_skip.tokens k := by
    rcases h_cases with rfl | rfl
    · exact ⟨⟨[], rfl⟩, fun _ => rfl⟩
    · exact levelsOf_unwindLoop_suffix _ s_skip _
  have h1 : levelsOf s_prep = levelsOf s_u :=
    levelsOf_congr (by
      rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_indents,
        L4YAML.Proofs.PreprocessIndentStable.saveSimpleKey_preserves_indents]) fun k => by
      rw [L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk h_pre, h_u.2 k, h_tk]
  rw [h1, h2]
  exact h_u.1

/-- A `-` or `?` at or left of the top level pushes no level: the levels after the step are the
levels after the preprocess. -/
lemma levelsOf_stay {s_prep s' : ScannerState} {c : Char}
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?') (h_noflow : s_prep.inFlow = false)
    (h_at : (s_prep.col : Int) ≤ s_prep.currentIndent)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono s_prep) {ks : List FrameLevel}
    (h_top : levelsOf s_prep = ⟨s_prep.col, c == '-', false⟩ :: ks) : levelsOf s' = levelsOf s_prep := by
  obtain ⟨top, -, h_back, h_head⟩ := levelsOf_head h_top
  obtain ⟨-, h_dispatch⟩ := h_c
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s_ad at h_dispatch
  have h3 : s_ad.indents = s_prep.indents ∧ s_ad.col = s_prep.col ∧ s_ad.inFlow = false ∧
      s_ad.currentIndent = s_prep.currentIndent ∧ s_ad.tokens = s_prep.tokens ∧
      s_ad.currentPos.col = s_prep.col := by
    rw [← h_ad]; split <;> exact ⟨rfl, rfl, h_noflow, rfl, rfl, rfl⟩
  obtain ⟨h_ind, h_col, h_nf, h_ci, h_tk, h_pc⟩ := h3
  have h_frames : ∀ e ∈ s_prep.indents.toList, frameOf s'.tokens e = frameOf s_prep.tokens e := by
    intro e he
    have h_tok : ∃ p : Positioned YamlToken, s'.tokens = s_prep.tokens.push p ∧ p.pos.col = s_prep.col ∧
        p.val = (if c = '-' then YamlToken.blockEntry else YamlToken.key) := by
      rcases hc with rfl | rfl
      · have htk := L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _
          (L4YAML.Proofs.StreamAccum.dispatchBlock_dash_scanBlockEntry h_dispatch)
        unfold pushSequenceIndent at htk
        simp only [h_nf, Bool.not_false, ↓reduceIte,
          ite_eq_right (show ¬ ((s_ad.col : Int) > s_ad.currentIndent) by rw [h_ci, h_col]; omega)] at htk
        exact ⟨_, by rw [htk, ← h_tk]; rfl, h_pc, rfl⟩
      · have htk := L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _
          (L4YAML.Proofs.StreamAccum.dispatchBlock_question_scanKey h_dispatch)
        unfold pushMappingIndent at htk
        simp only [h_nf, Bool.not_false, ↓reduceIte,
          ite_eq_right (show ¬ ((s_ad.col : Int) > s_ad.currentIndent) by rw [h_ci, h_col]; omega)] at htk
        exact ⟨_, by rw [htk, ← h_tk]; rfl, h_pc, by simp⟩
    obtain ⟨p, hp, hpc, hpv⟩ := h_tok
    rw [hp]
    have h_ci' : s_prep.currentIndent = top.column := by simp [ScannerState.currentIndent, h_back]
    have h_tc : top.column = (s_prep.col : Int) := by
      have hw : top.column.toNat = s_prep.col := by
        unfold frameOf at h_head
        split at h_head
        · exact congrArg FrameLevel.width (Option.some.inj h_head)
        · exact congrArg FrameLevel.width (Option.some.inj h_head)
      omega
    rcases mono_lt_or_back h_mono he with hlt | hb
    · exact frameOf_push_right (by rw [hpc]; omega)
    · obtain rfl : top = e := Option.some.inj (h_back.symm.trans hb)
      rcases hc with rfl | rfl
      · cases hseq : top.isSequence with
        | true => rw [frameOf_seq _ hseq, frameOf_seq _ hseq]
        | false =>
          rw [frameOf_push_dash (by simpa using hpv) (by rw [hpc, h_tc]) hseq]
          unfold frameOf at h_head ⊢
          split
          · rfl
          · rw [if_neg (by assumption)] at h_head
            have hq := congrArg FrameLevel.isSeq (Option.some.inj h_head)
            simp [FrameLevel.ofEntry, hseq] at hq
      · rw [frameOf_push_key (.inl (by simpa using hpv)) (by rw [hpc, h_tc]; exact Int.le_refl _)]
        unfold frameOf at h_head ⊢
        split
        · rw [if_pos (by assumption)] at h_head
          exact absurd (congrArg FrameLevel.isSeq (Option.some.inj h_head)) (by simp)
        · rfl
  have : s'.indents = s_prep.indents := by
    rcases hc with rfl | rfl
    · have hk := L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_indents h_nf
        (L4YAML.Proofs.StreamAccum.dispatchBlock_dash_scanBlockEntry h_dispatch)
      unfold pushSequenceIndent at hk
      rw [ite_eq_right (by rw [h_ci, h_col]; intro h; omega)] at hk
      exact hk.trans h_ind
    · have hk := L4YAML.Proofs.PreprocessIndentStable.scanKey_indents h_nf
        (L4YAML.Proofs.StreamAccum.dispatchBlock_question_scanKey h_dispatch)
      unfold pushMappingIndent at hk
      rw [ite_eq_right (by rw [h_ci, h_col]; intro h; omega)] at hk
      exact hk.trans h_ind
  exact levelsOf_of_frames this h_frames

/-- The top level a `-` / `?` stays at (item 745): one of its kind at its column, or for a `?` the
mapping level under the sequence at its key's column. -/
@[expose] def StayTop (s_prep : ScannerState) (c : Char) (ks : List FrameLevel) : Prop :=
  levelsOf s_prep = ⟨s_prep.col, c == '-', false⟩ :: ks ∨
    (c = '?' ∧ levelsOf s_prep = FrameLevel.seq s_prep.col :: FrameLevel.map s_prep.col :: ks)

/-- A `?` at the top level's column pushes no level and shuts the scanner's walk there (item 745):
its key token stands at that column. -/
lemma walkShut_question {s_prep s' : ScannerState}
    (h_c : IndicatorStep s_prep s' '?') (h_noflow : s_prep.inFlow = false)
    (h_eq : (s_prep.col : Int) = s_prep.currentIndent)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono s_prep) :
    s'.indents = s_prep.indents ∧ WalkShut s_prep s' := by
  obtain ⟨-, h_dispatch⟩ := h_c
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s_ad at h_dispatch
  have h3 : s_ad.indents = s_prep.indents ∧ s_ad.col = s_prep.col ∧ s_ad.inFlow = false ∧
      s_ad.currentIndent = s_prep.currentIndent ∧ s_ad.tokens = s_prep.tokens ∧
      s_ad.currentPos.col = s_prep.col := by
    rw [← h_ad]; split <;> exact ⟨rfl, rfl, h_noflow, rfl, rfl, rfl⟩
  obtain ⟨h_ind, h_col, h_nf, h_ci, h_tk, h_pc⟩ := h3
  obtain ⟨p, hp, hpc, hpv⟩ : ∃ p : Positioned YamlToken, s'.tokens = s_prep.tokens.push p ∧
      p.pos.col = s_prep.col ∧ p.val = YamlToken.key := by
    have htk := L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _
      (L4YAML.Proofs.StreamAccum.dispatchBlock_question_scanKey h_dispatch)
    unfold pushMappingIndent at htk
    simp only [h_nf, Bool.not_false, ↓reduceIte,
      ite_eq_right (show ¬ ((s_ad.col : Int) > s_ad.currentIndent) by rw [h_ci, h_col]; omega)] at htk
    exact ⟨_, by rw [htk, ← h_tk]; rfl, h_pc, rfl⟩
  have h_i : s'.indents = s_prep.indents := by
    have hk := L4YAML.Proofs.PreprocessIndentStable.scanKey_indents h_nf
      (L4YAML.Proofs.StreamAccum.dispatchBlock_question_scanKey h_dispatch)
    unfold pushMappingIndent at hk
    rw [ite_eq_right (by rw [h_ci, h_col]; intro h; omega)] at hk
    exact hk.trans h_ind
  refine ⟨h_i, fun i hi => ?_⟩
  have hi' : i < s_prep.indents.size := h_i ▸ hi
  have he : s'.indents[i] = s_prep.indents[i] := by simp only [h_i]
  rw [he, hp]
  split
  · rename_i hl
    have hlt := h_mono i hl
    have hle := h_mono.le_currentIndent _ (Array.getElem_mem hl)
    exact frameOf_push_right (by rw [hpc]; omega)
  · rename_i hl
    refine frameOf_push_key (.inl hpv) ?_
    have : s_prep.currentIndent = s_prep.indents[i].column := by
      simp [ScannerState.currentIndent, Array.back?_eq_getElem?, show s_prep.indents.size - 1 = i by omega,
        Array.getElem?_eq_getElem hi']
    rw [hpc]; omega

/-- The levels behind a `-` / `?` that stays (item 745): the level of its kind at its column on top. -/
lemma levelsOf_stayTop {s_prep s' : ScannerState} {c : Char}
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?') (h_noflow : s_prep.inFlow = false)
    (h_at : (s_prep.col : Int) ≤ s_prep.currentIndent)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase s_prep)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono s_prep) {ks : List FrameLevel}
    (h_top : StayTop s_prep c ks) : levelsOf s' = ⟨s_prep.col, c == '-', false⟩ :: ks := by
  rcases h_top with h_top | ⟨rfl, h_top⟩
  · exact (levelsOf_stay h_c hc h_noflow h_at h_mono h_top).trans h_top
  · have h_w := levelsOf_head_width h_base h_mono h_top
    obtain ⟨h_i, h_shut⟩ := walkShut_question h_c h_noflow (by simpa using h_w) h_mono
    exact levelsOf_shut h_base h_mono h_i h_shut (.inr h_top)

/-- **The resume stay at a landing**: a `-` at the top sequence level's column, or a `?` at the top
mapping level's, behind a node closed at the line's start, pushes no level and parks behind the
indicator; the level goes on with the entry (`TResumeFrames.seqNext` / `mapNext`). -/
lemma stay_of_landing {sp_start sp_block sp_scan sp_mid sp_prep : SurfPos}
    {sc s_prep s' : ScannerState} {c : Char} {ev_c ev : List Event} {ks : List FrameLevel}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?')
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_col : sp_mid.col = 0)
    (h_ws : GStar SSWhite sp_mid sp_prep) (h_suf : sp_mid.chars <:+ sp_scan.chars)
    (h_at : (s_prep.col : Int) ≤ s_prep.currentIndent)
    (h_top : StayTop s_prep c ks)
    (h_frames : TResumeFrames (TDocStream sp_start sc) (pendLevels s_prep) sp_mid (ev_c ++ ev)) :
    TFrames0At sp_start sc s' := by
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  have h_pk := preprocess_some_peek h_pre
  have h_dispatch := h_c.2
  have h_next' := dispatchBlock_next_of_some h_noflow h_pk h_dispatch
  refine (L4YAML.Proofs.StreamAccum.gstar_white_sIndent_or_tab h_ws).elim (fun h_ind => ?_) (fun h_tab =>
    (L4YAML.Proofs.StreamAccum.tab_refutes_dispatch h_noflow h_corr h_suf h_col hcorr_prep h_ws h_tab
      h_pre h_dispatch).elim)
  obtain ⟨k, h_ind⟩ := h_ind
  have hk : sp_prep.col = k := by
    have := L4YAML.Proofs.StreamAccum.SIndent_col h_ind; rw [h_col] at this; omega
  have h_colk : s_prep.col = k := by rw [← hcorr_prep.col_eq]; exact hk
  have h_lv := levelsOf_stayTop h_c hc h_noflow h_at (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base)
    (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono) h_top
  -- item 745: the sequence level at the key's column closes with no further entry
  replace h_frames : TResumeFrames (TDocStream sp_start sc) (⟨s_prep.col, c == '-', false⟩ ::
      ks.map (markPend s_prep.indents s_prep.pendingKeys)) sp_mid (ev_c ++ ev) := by
    rcases h_top with h_top | ⟨rfl, h_top⟩
    · rw [pendLevels_of_eq h_top, List.map_cons] at h_frames; exact h_frames.unmark rfl
    · rw [pendLevels_of_eq h_top, List.map_cons, List.map_cons] at h_frames
      exact (TResumeFrames.pop [_] h_frames).unmark rfl
  rw [h_colk] at h_lv h_frames
  have hcorr_ad := corr_of_allowDirectives_update hcorr_prep
  have hpeek_ad : (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).peek? = some c := by
    split <;> exact h_pk
  have h_nd := allowDirectives_update_false s_prep
  have hS_ad : TSLYamlStream sp_start (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) sp_block ev_c ev [] :=
    ⟨hS.stream, by
      rw [show (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).tokens = s_prep.tokens by
          split <;> rfl]
      exact (preprocess_goOut h_pre).trans hS.events⟩
  have h_nd' : s'.allowDirectives = false :=
    (L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h_dispatch).trans h_nd
  have h_base' : L4YAML.Proofs.IndentStackBase.SentinelBase s' :=
    L4YAML.Proofs.IndentStackBase.dispatchBlockIndicators_base h_dispatch
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq (by split <;> rfl))
  have h_mono' : L4YAML.Proofs.IndentStackMono.Mono s' :=
    L4YAML.Proofs.IndentStackMono.dispatchBlockIndicators_mono h_dispatch
      ((L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).of_indents_eq (by split <;> rfl))
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq (by split <;> rfl))
  rcases hc with rfl | rfl
  · obtain ⟨sp', -, -, hcorr', hS', hP'⟩ := dash_step
      (P := TResumeFrames (TDocStream sp_start sc) (FrameLevel.seq k ::
        ks.map (markPend s_prep.indents s_prep.pendingKeys))) (n := k) hS_ad hcorr_ad hpeek_ad
      h_dispatch h_nd
      (fun _ _ _ hl hn he => TResumeFrames.seqNext h_frames h_ind hl hn he)
      ⟨L4YAML.Proofs.StreamAccum.indicator_floor_dash_at_col hk hcorr_prep h_pre h_dispatch, (indentCeil_of_levels h_base' h_mono' h_lv (by first | rfl | simp [FrameLevel.width] | (simp [FrameLevel.width]; omega)))⟩ h_next' hk
    exact ⟨false, _, sp', _, _, _, hS', hP'.imp fun _ _ x => x.rideSeq (h_c.marksLe_dash_prep h_noflow) h_lv, hcorr', nofun,
      (fun hd => by rw [h_nd'] at hd; cases hd), h_base', h_mono', lineStart_of_indicator h_pre h_c⟩
  · obtain ⟨sp', -, hcorr', hS', hP'⟩ := question_step
      (P := TResumeFrames (TDocStream sp_start sc) (FrameLevel.pending k ::
        ks.map (markPend s_prep.indents s_prep.pendingKeys))) (k := k) hS_ad hcorr_ad hpeek_ad
      h_dispatch h_nd (by split <;> exact h_noflow)
      (fun _ _ _ hl hq hk => TResumeFrames.mapPend h_frames h_ind (LaterColonOk.of_peek hcorr_prep h_pk (by decide))
        hl hq hk)
      ⟨L4YAML.Proofs.StreamAccum.indicator_floor_question_at_col hk hcorr_prep
        (by split <;> exact h_noflow) h_pre h_dispatch, (indentCeil_of_levels h_base' h_mono' h_lv (by first | rfl | simp [FrameLevel.width] | (simp [FrameLevel.width]; omega)))⟩ h_next' hk
    exact ⟨false, _, sp', _, _, _, hS', hP'.imp fun _ _ x => x.ridePend (h_c.marked_question_prep h_noflow) h_base' h_mono' h_lv, hcorr', nofun,
      (fun hd => by rw [h_nd'] at hd; cases hd), h_base', h_mono', lineStart_of_indicator h_pre h_c⟩

/-- **The resume stay behind a finished node**: the node closes over the landing into the levels
before the preprocess, the popped levels close with no further entry (`TResumeFrames.pop`), and the
indicator goes on with the level left on top (`stay_of_landing`); or the indicator stands on the
node's own line. -/
lemma resumeStay_of_finished {sp_start sp_block sp_scan sp_gram : SurfPos}
    {sc s_prep s' : ScannerState} {c : Char} {ev_c ev : List Event} {ks : List FrameLevel}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?')
    (h_at : (s_prep.col : Int) ≤ s_prep.currentIndent)
    (h_top : StayTop s_prep c ks)
    (h_closable : ParkClear sc → ∀ sp_mid, SSLComments sp_gram sp_mid →
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev))
    (h_run : GStar SSWhite sp_gram sp_scan)
    (h_gate : sp_gram = sp_scan → sc.col ≠ 0 →
      ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk sc ∧ sc.peek? = some '#'))
    (h_ls : sc.col = 0 → sc.simpleKeyAllowed = true)
    (h_nd : s_prep.simpleKeyAllowed = true → ParkClear sc) :
    TFrames0At sp_start sc s' ∨
      ∃ sp_prep, ScannerSurfCorr s_prep sp_prep ∧ GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0 := by
  have h_noflow : s_prep.inFlow = false := by
    unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep c h_pre
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
    preprocess_some_ssl_comments_landing sc _ s_prep c h_corr h_pre h_run h_gate
  obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
  obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [preprocess_some_peek h_pre]; simp)
  rcases h_disj with ⟨h_ssl, h_col', h_save⟩ | ⟨rfl, h_col, -⟩
  · obtain ⟨ks₁, h_sfx⟩ := levelsOf_preprocess_suffix h_pre
    have h_fr := h_closable (h_nd (L4YAML.Proofs.StreamAccum.landing_or_park_ska h_noflow h_save
      (by by_cases hz : sp_scan.col = 0
          · exact .inl (h_ls (by rw [← h_corr.col_eq]; exact hz))
          · exact .inr (by omega)) h_pre)) _ h_ssl
    exact .inl (stay_of_landing hS h_corr h0 h_base h_mono h_pre h_c hc hcorr_prep h_col' h_ws h_suf h_at
      h_top (h_fr.popPrep h_pre h_sfx))
  · exact .inr ⟨_, hcorr_prep, h_ws, h_col⟩

/-- **What the frames' state does not give a `-` / `?` at its level's column** (item 689): the
indicator across white space from a finished node or a park, on its line (item 739: every park
closes on an empty node, and none is open at a level behind `---`).  Every position is the scanner's. -/
@[expose] def StayResidue (sp_start : SurfPos) (sc s_prep : ScannerState) (c : Char) : Prop :=
  (∃ sp_scan sp_prep, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_prep ∧
      GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0)

/-- **The `-` / `?` that resumes a level, off the frames' depth-0 state**: at the top level's column
(a sequence level for `-`, a mapping level for `?`) behind a finished node the level goes on with the
indicator's entry, a `-` / `?` park closing on an empty node (item 700); the rest is `StayResidue` (a
`---`, property or `:` park is open, or the indicator stands on the
node's line). -/
lemma resumeStay_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    {ks : List FrameLevel}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?')
    (h_at : (s_prep.col : Int) ≤ s_prep.currentIndent)
    (h_top : StayTop s_prep c ks)
    (h_nd : s_prep.simpleKeyAllowed = true → ParkClear sc) :
    TFrames0At sp_start sc s' ∨ StayResidue sp_start sc s_prep c := by
  obtain ⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, h_bdp, h_e, h_base, h_mono, h_ls⟩ := hT
  have h_dpsc : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ h_pre]; exact h_c.1
  have h_value : c ≠ '&' ∧ c ≠ '!' ∧ c ≠ '*' := by rcases hc with rfl | rfl <;> decide
  have h_dir : sc.allowDirectives = false := by
    cases hd : sc.allowDirectives with
    | false => rfl
    | true =>
      obtain ⟨ks₁, h_sfx⟩ := levelsOf_preprocess_suffix h_pre
      rw [h_e hd] at h_sfx
      rcases h_top with h_top | ⟨-, h_top⟩ <;> (rw [h_top] at h_sfx; simp at h_sfx)
  cases bT with
  | true => rw [h_bdp rfl] at h_dpsc; cases h_dpsc
  | false =>
  cases hP with
  | noPending _ _ _ _ _ hd => rw [h_dir] at hd; cases hd
  | pendingDocEnd _ _ _ _ _ _ hd => rw [h_dir] at hd; cases hd
  | pendingDocStart _ _ _ ed h_doc h_floor h_next _ h_mark h_neg =>
    obtain ⟨ks₁, h_sfx⟩ := levelsOf_preprocess_suffix h_pre
    rw [levelsOf_nil_of_top h_base h_mono (.inl (by omega))] at h_sfx
    rcases h_top with h_top | ⟨-, h_top⟩ <;> (rw [h_top] at h_sfx; simp at h_sfx)
  | pendingContent _ _ sp_gram _ _ h_closable h_run h_gate h_off _ h_last =>
    rcases resumeStay_of_finished hS h_corr h0 h_base h_mono h_pre h_c hc h_at h_top h_closable h_run
      h_gate h_ls h_nd with h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr ⟨_, _, h_corr, hcp, hw, hcol⟩
  | pendingProps _ _ sp_node sp_p n _ ev_o ev_p h_sep h_props h_route h_floor h_next _ _ h_ent h_tab h_nl =>
    rcases resumeStay_of_finished hS h_corr h0 h_base h_mono h_pre h_c hc h_at h_top
      (fun _ sp_mid h => by
        simpa using h_route sp_mid ev_p (TBlockNode.flowInBlock n .blockIn _ _ _ _ ev_p h_sep h_tab
          (TFlowNode.propsEmpty n .flowOut _ _ ev_p h_props) h))
      (GStar.nil _) (fun _ _ => h_next.gate) h_ls h_nd with h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr ⟨_, _, h_corr, hcp, hw, hcol⟩
  | pendingBlock _ _ n _ _ h_close h_floor h_next _ _ _ h_nl =>
    rcases resumeStay_of_finished hS h_corr h0 h_base h_mono h_pre h_c hc h_at h_top
      (fun _ sp_mid h => by simpa using h_close sp_mid [] (.empty _ _ _ _ h))
      (GStar.nil _) (fun _ _ => h_next.gate) h_ls h_nd with h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr ⟨_, _, h_corr, hcp, hw, hcol⟩
  | pendingMapValue _ _ n _ _ h_close h_floor h_next _ h_ent h_nl h_npl =>
    rcases resumeStay_of_finished hS h_corr h0 h_base h_mono h_pre h_c hc h_at h_top
      (fun _ sp_mid h => by simpa using h_close sp_mid [] (TBlockNode.emptyNode (n + 1) .blockOut _ _ h))
      (GStar.nil _) (fun _ _ => h_next.gate) h_ls h_nd with h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr ⟨_, _, h_corr, hcp, hw, hcol⟩
  | pendingKey _ _ n _ _ h_close h_floor h_next _ _ _ h_nl =>
    rcases resumeStay_of_finished hS h_corr h0 h_base h_mono h_pre h_c hc h_at h_top
      (fun _ sp_mid h => by simpa using h_close sp_mid [] (.empty _ _ _ _ h))
      (GStar.nil _) (fun _ _ => h_next.gate) h_ls h_nd with h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr ⟨_, _, h_corr, hcp, hw, hcol⟩
  | pendingBlockContent _ _ sp_gram _ _ _ h_closable _ h_run h_gate h_off _ h_last =>
    rcases resumeStay_of_finished hS h_corr h0 h_base h_mono h_pre h_c hc h_at h_top h_closable h_run
      h_gate h_ls h_nd with h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr ⟨_, _, h_corr, hcp, hw, hcol⟩

/-- A `:` at or left of the top level, its saved key (if any) at the cursor, pushes no level:
`scanValuePrepare` pushes only right of the top (item 618). -/
lemma levelsOf_stay_colon {s_prep s' : ScannerState}
    (h_c : IndicatorStep s_prep s' ':') (h_noflow : s_prep.inFlow = false)
    (h_at : (s_prep.col : Int) ≤ s_prep.currentIndent)
    (h_pcol : s_prep.simpleKey.pos.col = s_prep.col) (h_walk : ColonWalk s_prep s')
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase s_prep)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono s_prep) {k : Nat} {ks : List FrameLevel}
    (h_top : levelsOf s_prep = FrameLevel.map k :: ks ∨
      levelsOf s_prep = FrameLevel.seq k :: FrameLevel.map k :: ks) :
    levelsOf s' = FrameLevel.map k :: ks := by
  have h_shut := h_walk.shut_at h_at
  obtain ⟨-, h_dispatch⟩ := h_c
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s_ad at h_dispatch
  have h3 : s_ad.indents = s_prep.indents ∧ s_ad.inFlow = false ∧
      (s_ad.col : Int) ≤ s_ad.currentIndent ∧ (s_ad.simpleKey.pos.col : Int) ≤ s_ad.currentIndent := by
    rw [← h_ad]; split <;> exact ⟨rfl, h_noflow, h_at, by rw [h_pcol]; exact h_at⟩
  obtain ⟨h_ind, h_nf, h_c1, h_c2⟩ := h3
  have hk := scanValue_indents_eq (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h_dispatch)
  have h_keep : (scanValuePrepare (scanValueClearKey s_ad)).indents = s_ad.indents := by
    rcases L4YAML.Proofs.IndentStackCover.scanValueClearKey_id_or_clear s_ad with h | h <;> rw [h]
    · unfold scanValuePrepare pushMappingIndent
      simp only [h_nf]
      repeat' split
      all_goals first | rfl | (exfalso; simp_all; done) | (exfalso; simp_all; omega)
    · unfold scanValuePrepare pushMappingIndent
      have h_ci : ({ s_ad with simpleKey := { possible := false } } : ScannerState).currentIndent =
          s_ad.currentIndent := rfl
      have h_fl : ({ s_ad with simpleKey := { possible := false } } : ScannerState).inFlow = false := h_nf
      simp only [h_fl, h_ci]
      repeat' split
      all_goals first | rfl | (exfalso; simp_all; done) | (exfalso; simp_all; omega)
  exact levelsOf_shut h_base h_mono (by rw [hk, h_keep, h_ind]) h_shut h_top

/-- **The `:` of a pending `?`, T side** (item 879): the twin of `colon_step` at the level's column; the
scanner parks in `pendingKey` behind the indicator, closed by `[197]`'s block-indented value. -/
lemma explicit_colon_step {P : SurfPos → List Event → Prop} {n : Nat} {sp_start sp_block sp_ind : SurfPos}
    {s_ad s' : ScannerState} {ev_c ev_o : List Event}
    (hS : TSLYamlStream sp_start s_ad sp_block ev_c ev_o [])
    (hcorr : ScannerSurfCorr s_ad sp_ind) (hpeek : s_ad.peek? = some ':')
    (h_dispatch : scanNextToken_dispatchBlockIndicators s_ad ':' = .ok (some s'))
    (h_nd : s_ad.allowDirectives = false)
    (h_slots : s_ad.simpleKey.possible = true → ∀ i t,
      i = s_ad.simpleKey.tokenIndex ∨ i = s_ad.simpleKey.tokenIndex + 1 →
      s_ad.tokens.toList[i]? = some t → t.val = .placeholder)
    (h_nf : s_ad.inFlow = false) (h_lvl : (s_ad.col : Int) ≤ s_ad.currentIndent)
    (h_route : ∀ sp' sp_k ev, GLit ':' sp_ind sp' → BlockExplicitValueAt sp' →
      TBlockIndented n .blockOut sp' sp_k ev → P sp_k (ev_c ++ ev_o ++ ev))
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentAt s' (n + 1))
    (h_next : L4YAML.Proofs.StreamAccum.NextIsSep s') (h_col : sp_ind.col = n) :
    ∃ sp', GLit ':' sp_ind sp' ∧ ScannerSurfCorr s' sp' ∧
      TSLYamlStream sp_start s' sp_block ev_c ev_o [] ∧
      TPendingNodeF P sp_start s' false sp_block sp' ev_c ev_o [] := by
  obtain ⟨sp', h_lit, hcorr', hS'⟩ := colon_step_stream hS hcorr hpeek h_dispatch h_slots
  have hk := L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h_dispatch
  exact ⟨sp', h_lit, hcorr', hS',
    .pendingKey _ _ n _ _ (fun sp_mid ev_n h => h_route _ _ _ h_lit
        (blockExplicitValueAt_of_dispatch h_nf h_lvl h_dispatch hcorr h_lit hcorr') h)
      h_floor.1 h_next
      ((L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h_dispatch).trans h_nd)
      (by have := L4YAML.Proofs.StreamAccum.glit_col h_lit; omega)
      (L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hk) (not_nodeLast_scanValue hk) h_floor.2⟩

/-- **The `:` resume stay at a landing** (item 618): a `:` at the top mapping level's column behind a
node closed at the line's start pushes no level and parks behind the indicator; the level goes on with
an entry on an empty key (`[195]`'s `e-node`, `TResumeFrames.mapNext`). -/
lemma colonStay_of_landing {sp_start sp_block sp_scan sp_mid sp_prep : SurfPos}
    {sc s_prep s' : ScannerState} {ev_c ev : List Event} {ks : List FrameLevel}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_akpi : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv sc)
    (h_sound : L4YAML.Proofs.PendingKeySound.Sound sc)
    (h_pcol : s_prep.simpleKey.pos.col = s_prep.col)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':') (h_walk : ColonWalk s_prep s')
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_col : sp_mid.col = 0)
    (h_ws : GStar SSWhite sp_mid sp_prep) (h_suf : sp_mid.chars <:+ sp_scan.chars)
    (h_at : (s_prep.col : Int) ≤ s_prep.currentIndent)
    (h_top : levelsOf s_prep = FrameLevel.map s_prep.col :: ks ∨
      levelsOf s_prep = FrameLevel.seq s_prep.col :: FrameLevel.map s_prep.col :: ks)
    (h_frames : TResumeFrames (TDocStream sp_start sc) (pendLevels s_prep) sp_mid (ev_c ++ ev)) :
    TFrames0At sp_start sc s' := by
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  have h_pk := preprocess_some_peek h_pre
  have h_dispatch := h_c.2
  have h_next' := dispatchBlock_next_of_some h_noflow h_pk h_dispatch
  refine (L4YAML.Proofs.StreamAccum.gstar_white_sIndent_or_tab h_ws).elim (fun h_ind => ?_) (fun h_tab =>
    (L4YAML.Proofs.StreamAccum.tab_refutes_dispatch h_noflow h_corr h_suf h_col hcorr_prep h_ws h_tab
      h_pre h_dispatch).elim)
  obtain ⟨k, h_ind⟩ := h_ind
  have hk : sp_prep.col = k := by
    have := L4YAML.Proofs.StreamAccum.SIndent_col h_ind; rw [h_col] at this; omega
  have h_colk : s_prep.col = k := by rw [← hcorr_prep.col_eq]; exact hk
  have h_lv := levelsOf_stay_colon h_c h_noflow h_at h_pcol h_walk
    (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base)
    (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono) h_top
  -- item 745: the sequence level at the key's column closes with no further entry
  have h_un : pendAt s'.indents s'.pendingKeys k = false :=
    h_c.unpend_colon (L4YAML.Proofs.PendingKeySound.preprocess_sound h_pre h_sound h_mono)
      (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono) h_noflow h_at h_pcol (by
        rw [← h_colk]
        rcases h_top with h_top | h_top
        · exact levelsOf_head_width (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base)
            (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono) h_top
        · exact levelsOf_head_width (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base)
            (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono) h_top)
  have h_framesP : pendAt s_prep.indents s_prep.pendingKeys s_prep.col = true →
      TResumeFrames (TDocStream sp_start sc) (FrameLevel.pending s_prep.col ::
        ks.map (markPend s_prep.indents s_prep.pendingKeys)) sp_mid (ev_c ++ ev) := fun hb => by
    have e : markPend s_prep.indents s_prep.pendingKeys (FrameLevel.map s_prep.col) =
        FrameLevel.pending s_prep.col := by simp [markPend, hb]
    rcases h_top with h_top | h_top
    · rw [pendLevels_of_eq h_top, List.map_cons, e] at h_frames; exact h_frames
    · rw [pendLevels_of_eq h_top] at h_frames
      have h2 : TResumeFrames (TDocStream sp_start sc)
          (markPend s_prep.indents s_prep.pendingKeys (FrameLevel.map s_prep.col) ::
            ks.map (markPend s_prep.indents s_prep.pendingKeys)) sp_mid (ev_c ++ ev) :=
        TResumeFrames.pop [FrameLevel.seq s_prep.col] h_frames
      rw [e] at h2; exact h2
  replace h_frames : TResumeFrames (TDocStream sp_start sc)
      (FrameLevel.map s_prep.col :: ks.map (markPend s_prep.indents s_prep.pendingKeys)) sp_mid (ev_c ++ ev) := by
    rcases h_top with h_top | h_top
    · rw [pendLevels_of_eq h_top] at h_frames; exact h_frames.unmark rfl
    · rw [pendLevels_of_eq h_top] at h_frames
      exact (TResumeFrames.pop [FrameLevel.seq s_prep.col] h_frames).unmark rfl
  rw [h_colk] at h_lv h_frames h_framesP
  have hcorr_ad := corr_of_allowDirectives_update hcorr_prep
  have hpeek_ad : (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).peek? = some ':' := by
    split <;> exact h_pk
  have h_nd := allowDirectives_update_false s_prep
  have hS_ad : TSLYamlStream sp_start (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) sp_block ev_c ev [] :=
    ⟨hS.stream, by
      rw [show (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).tokens = s_prep.tokens by
          split <;> rfl]
      exact (preprocess_goOut h_pre).trans hS.events⟩
  have h_slots := slots_of_akpi h_pre h_akpi
  have h_nd' : s'.allowDirectives = false :=
    (L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h_dispatch).trans h_nd
  have h_base' : L4YAML.Proofs.IndentStackBase.SentinelBase s' :=
    L4YAML.Proofs.IndentStackBase.dispatchBlockIndicators_base h_dispatch
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq (by split <;> rfl))
  have h_mono' : L4YAML.Proofs.IndentStackMono.Mono s' :=
    L4YAML.Proofs.IndentStackMono.dispatchBlockIndicators_mono h_dispatch
      ((L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).of_indents_eq (by split <;> rfl))
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq (by split <;> rfl))
  have h_later : LaterColonOk sp_prep :=
    laterColonOk_of_scanValue (by split <;> exact h_noflow) (by split <;> exact h_at) hcorr_ad hpeek_ad
      h_dispatch
  obtain ⟨sp', hcorr', hS', hP'⟩ : ∃ sp', ScannerSurfCorr s' sp' ∧
      TSLYamlStream sp_start s' sp_block ev_c ev [] ∧
      TPendingNodeF (TResumeFrames (TDocStream sp_start sc)
        (FrameLevel.map k :: ks.map (markPend s_prep.indents s_prep.pendingKeys))) sp_start s' false sp_block sp'
        ev_c ev [] := by
    -- item 879: the level's `?` pending, the `:` is `[197]`'s and its value is block-indented
    by_cases hb : pendAt s_prep.indents s_prep.pendingKeys k = true
    · obtain ⟨sp', -, h1, h2, h3⟩ := explicit_colon_step
        (P := TResumeFrames (TDocStream sp_start sc)
      (FrameLevel.map k :: ks.map (markPend s_prep.indents s_prep.pendingKeys))) (n := k) hS_ad hcorr_ad hpeek_ad
        h_dispatch h_nd h_slots (by split <;> exact h_noflow) (by split <;> exact h_at)
        (fun _ _ ev' hl hq hv => TResumeFrames.explicitValueNext (h_framesP hb) h_ind hl hq hv)
        ⟨L4YAML.Proofs.StreamAccum.indicator_floor_colon_at_col_of_save hk hcorr_prep
      (by split <;> exact h_noflow) h_pcol h_pre h_dispatch, (indentCeil_of_levels h_base' h_mono' h_lv (by first | rfl | simp [FrameLevel.width] | (simp [FrameLevel.width]; omega)))⟩ h_next' hk
      exact ⟨sp', h1, h2, h3⟩
    · obtain ⟨sp', -, h1, h2, h3⟩ := colon_step
        (P := TResumeFrames (TDocStream sp_start sc)
      (FrameLevel.map k :: ks.map (markPend s_prep.indents s_prep.pendingKeys))) (n := k) hS_ad hcorr_ad hpeek_ad
        h_dispatch h_nd h_slots
        (fun _ _ ev' hl hv => TResumeFrames.mapNext h_frames h_ind h_later (.emptyKeyNode k _ _ _ ev' hl hv))
        ⟨L4YAML.Proofs.StreamAccum.indicator_floor_colon_at_col_of_save hk hcorr_prep
      (by split <;> exact h_noflow) h_pcol h_pre h_dispatch, (indentCeil_of_levels h_base' h_mono' h_lv (by first | rfl | simp [FrameLevel.width] | (simp [FrameLevel.width]; omega)))⟩ h_next'
        (h_c.stamp (L4YAML.Proofs.PendingKeySound.preprocess_sound h_pre h_sound h_mono) h_noflow h_pk (.inr (slots_ne_of_not_pendAt (L4YAML.Proofs.PendingKeySound.preprocess_sound h_pre h_sound h_mono) (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base) (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono)
          (by rcases h_top with h | h <;> rw [h] <;> simp) (h_colk ▸ hb))))
      exact ⟨sp', h1, h2, h3⟩
  exact ⟨false, _, sp', _, _, _, hS',
    hP'.imp fun _ _ x => TResumeFrames.rideStay h_c.marksLe_colon_prep h_lv x (.inr h_un), hcorr', nofun,
    (fun hd => by rw [h_nd'] at hd; cases hd), h_base', h_mono', lineStart_of_indicator h_pre h_c⟩

/-- **The `:` resume stay behind a finished node** (item 618): the node closes over the landing, the
popped levels close with no further entry (`TResumeFrames.pop`), and the `:` goes on with the mapping
level left on top; or the `:` stands on the node's own line.  Behind a node ended at a line's start
the landing gives no saved key: `h_key` is owed there. -/
lemma colonStay_of_finished {sp_start sp_block sp_scan sp_gram : SurfPos}
    {sc s_prep s' : ScannerState} {ev_c ev : List Event} {ks : List FrameLevel}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_akpi : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv sc)
    (h_sound : L4YAML.Proofs.PendingKeySound.Sound sc)
    (h_key : sc.col = 0 → s_prep.simpleKey.pos.col = s_prep.col)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':') (h_walk : ColonWalk s_prep s')
    (h_at : (s_prep.col : Int) ≤ s_prep.currentIndent)
    (h_top : levelsOf s_prep = FrameLevel.map s_prep.col :: ks ∨
      levelsOf s_prep = FrameLevel.seq s_prep.col :: FrameLevel.map s_prep.col :: ks)
    (h_closable : ParkClear sc → ∀ sp_mid, SSLComments sp_gram sp_mid →
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev))
    (h_run : GStar SSWhite sp_gram sp_scan)
    (h_gate : sp_gram = sp_scan → sc.col ≠ 0 →
      ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk sc ∧ sc.peek? = some '#'))
    (h_ls : sc.col = 0 → sc.simpleKeyAllowed = true)
    (h_nd : s_prep.simpleKeyAllowed = true → ParkClear sc) :
    TFrames0At sp_start sc s' ∨
      ∃ sp_prep, ScannerSurfCorr s_prep sp_prep ∧ GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0 := by
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep ':' h_pre
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
    preprocess_some_ssl_comments_landing sc _ s_prep ':' h_corr h_pre h_run h_gate
  obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
  obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [preprocess_some_peek h_pre]; simp)
  rcases h_disj with ⟨h_ssl, h_col', h_save⟩ | ⟨rfl, h_col, -⟩
  · obtain ⟨ks₁, h_sfx⟩ := levelsOf_preprocess_suffix h_pre
    have h_fr := h_closable (h_nd (L4YAML.Proofs.StreamAccum.landing_or_park_ska h_noflow h_save
      (by by_cases hz : sp_scan.col = 0
          · exact .inl (h_ls (by rw [← h_corr.col_eq]; exact hz))
          · exact .inr (by omega)) h_pre)) _ h_ssl
    have h_pcol : s_prep.simpleKey.pos.col = s_prep.col := by
      by_cases hz : sp_scan.col = 0
      · exact h_key (by rw [← h_corr.col_eq]; exact hz)
      · exact (h_save hz h_noflow).2.1
    exact .inl (colonStay_of_landing hS h_corr h0 h_base h_mono h_akpi h_sound h_pcol h_pre h_c h_walk hcorr_prep h_col'
      h_ws h_suf h_at h_top (h_fr.popPrep h_pre h_sfx))
  · exact .inr ⟨_, hcorr_prep, h_ws, h_col⟩

/-- **The `:` that resumes a mapping level, off the frames' depth-0 state** (item 618): at the top
mapping level's column behind a finished node the level goes on with an entry on an empty key, an
explicit value included (`? a⏎: b` read as `explicitEmpty` then `emptyKeyNode`); the rest is
`StayResidue` (the `:` stands on the node's line; item 696) off a `?` / `-` park, which closes on an
empty node across a line start (item 699). -/
lemma colonStay_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {ks : List FrameLevel}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_akpi : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv sc)
    (h_sound : L4YAML.Proofs.PendingKeySound.Sound sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':') (h_walk : ColonWalk s_prep s')
    (h_at : (s_prep.col : Int) ≤ s_prep.currentIndent)
    (h_top : levelsOf s_prep = FrameLevel.map s_prep.col :: ks ∨
      levelsOf s_prep = FrameLevel.seq s_prep.col :: FrameLevel.map s_prep.col :: ks)
    (h_nd : s_prep.simpleKeyAllowed = true → ParkClear sc) :
    TFrames0At sp_start sc s' ∨ StayResidue sp_start sc s_prep ':' := by
  obtain ⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, h_bdp, h_e, h_base, h_mono, h_ls⟩ := hT
  have h_noflow' : s_prep.inFlow = false := by
    unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl
  have h_key : sc.col = 0 → s_prep.simpleKey.pos.col = s_prep.col :=
    fun hz => (L4YAML.Proofs.StreamAccum.preprocess_saved_key_col (h_ls hz) h_noflow' h_pre).2
  have h_dpsc : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ h_pre]; exact h_c.1
  have h_dir : sc.allowDirectives = false := by
    cases hd : sc.allowDirectives with
    | false => rfl
    | true =>
      obtain ⟨ks₁, h_sfx⟩ := levelsOf_preprocess_suffix h_pre
      rw [h_e hd] at h_sfx
      rcases h_top with h_top | h_top <;> (rw [h_top] at h_sfx; simp at h_sfx)
  cases bT with
  | true => rw [h_bdp rfl] at h_dpsc; cases h_dpsc
  | false =>
  cases hP with
  | noPending _ _ _ _ _ hd => rw [h_dir] at hd; cases hd
  | pendingDocEnd _ _ _ _ _ _ hd => rw [h_dir] at hd; cases hd
  | pendingDocStart _ _ _ ed h_doc h_floor h_next _ h_mark h_neg =>
    obtain ⟨ks₁, h_sfx⟩ := levelsOf_preprocess_suffix h_pre
    rw [levelsOf_nil_of_top h_base h_mono (.inl (by omega))] at h_sfx
    rcases h_top with h_top | h_top <;> (rw [h_top] at h_sfx; simp at h_sfx)
  | pendingContent _ _ sp_gram _ _ h_closable h_run h_gate h_off _ h_last =>
    rcases colonStay_of_finished hS h_corr h0 h_base h_mono h_akpi h_sound h_key h_pre h_c h_walk h_at h_top h_closable
      h_run h_gate h_ls h_nd with h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr ⟨_, _, h_corr, hcp, hw, hcol⟩
  | pendingProps _ _ sp_node sp_p n _ ev_o ev_p h_sep h_props h_route h_floor h_next _ _ h_ent h_tab h_nl =>
    rcases colonStay_of_finished hS h_corr h0 h_base h_mono h_akpi h_sound h_key h_pre h_c h_walk h_at h_top
      (fun _ sp_mid h => by
        simpa using h_route sp_mid ev_p (TBlockNode.flowInBlock n .blockIn _ _ _ _ ev_p h_sep h_tab
          (TFlowNode.propsEmpty n .flowOut _ _ ev_p h_props) h))
      (GStar.nil _) (fun _ _ => h_next.gate) h_ls h_nd with h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr ⟨_, _, h_corr, hcp, hw, hcol⟩
  | pendingBlock _ _ n _ _ h_close h_floor h_next _ _ _ h_nl =>
    rcases colonStay_of_finished hS h_corr h0 h_base h_mono h_akpi h_sound h_key h_pre h_c h_walk h_at h_top
      (fun _ sp_mid h => by simpa using h_close sp_mid [] (.empty _ _ _ _ h))
      (GStar.nil _) (fun _ _ => h_next.gate) h_ls h_nd with h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr ⟨_, _, h_corr, hcp, hw, hcol⟩
  | pendingMapValue _ _ n _ _ h_close h_floor h_next _ h_ent h_nl h_npl =>
    rcases colonStay_of_finished hS h_corr h0 h_base h_mono h_akpi h_sound h_key h_pre h_c h_walk h_at h_top
      (fun _ sp_mid h => by simpa using h_close sp_mid [] (TBlockNode.emptyNode (n + 1) .blockOut _ _ h))
      (GStar.nil _) (fun _ _ => h_next.gate) h_ls h_nd with h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr ⟨_, _, h_corr, hcp, hw, hcol⟩
  | pendingKey _ _ n _ _ h_close h_floor h_next _ _ _ h_nl =>
    rcases colonStay_of_finished hS h_corr h0 h_base h_mono h_akpi h_sound h_key h_pre h_c h_walk h_at h_top
      (fun _ sp_mid h => by simpa using h_close sp_mid [] (.empty _ _ _ _ h))
      (GStar.nil _) (fun _ _ => h_next.gate) h_ls h_nd with h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr ⟨_, _, h_corr, hcp, hw, hcol⟩
  | pendingBlockContent _ _ sp_gram _ _ _ h_closable _ h_run h_gate h_off _ h_last =>
    rcases colonStay_of_finished hS h_corr h0 h_base h_mono h_akpi h_sound h_key h_pre h_c h_walk h_at h_top h_closable
      h_run h_gate h_ls h_nd with h | ⟨sp_prep, hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr ⟨_, _, h_corr, hcp, hw, hcol⟩

/-- **The `:` at a landing** (item 743 generalizes the root's): a `:` on a fresh key at a line's
indentation, right of the top level and with no `?` pending on another line, opens a mapping level at
its column on an empty key (`[195]`'s `e-node`) and parks behind the indicator; the level's frame is
`mapOpen` over the route of the entries at that column.  The saved key's slots are the scanner's
`AllKeysPlaceholderInv`. -/
lemma colon_of_landing {sp_start sp_block sp_scan sp_mid sp_prep : SurfPos}
    {sc s_prep s' : ScannerState} {ev_c ev : List Event}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_akpi : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv sc)
    (h_poss : s_prep.simpleKey.possible = true) (h_pcol : s_prep.simpleKey.pos.col = s_prep.col)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':') (h_walk : ColonWalk s_prep s')
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_col : sp_mid.col = 0)
    (h_ws : GStar SSWhite sp_mid sp_prep) (h_suf : sp_mid.chars <:+ sp_scan.chars)
    (h_right : s_prep.currentIndent < (s_prep.col : Int))
    (h_nek : ∀ l, s_prep.explicitKeyLine = some l → l = s_prep.line)
    (h_map : ∀ sp_m ev_n, TBlockMapEntries s_prep.col sp_mid sp_m ev_n →
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_m (ev_c ++ ev ++ ev_n))
    (h_sound : L4YAML.Proofs.PendingKeySound.Sound sc) :
    TFrames0At sp_start sc s' := by
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  have h_pk := preprocess_some_peek h_pre
  have h_dispatch := h_c.2
  have h_next' := dispatchBlock_next_of_some h_noflow h_pk h_dispatch
  refine (L4YAML.Proofs.StreamAccum.gstar_white_sIndent_or_tab h_ws).elim (fun h_ind => ?_) (fun h_tab =>
    (L4YAML.Proofs.StreamAccum.tab_refutes_dispatch h_noflow h_corr h_suf h_col hcorr_prep h_ws h_tab
      h_pre h_dispatch).elim)
  obtain ⟨k, h_ind⟩ := h_ind
  have hk : sp_prep.col = k := by
    have := L4YAML.Proofs.StreamAccum.SIndent_col h_ind; rw [h_col] at this; omega
  have h_colk : s_prep.col = k := by rw [← hcorr_prep.col_eq]; exact hk
  have h_lv := levelsOf_open_colon_of_right h_pre h_c h_noflow h_base h_right h_poss h_pcol h_nek h_walk
  rw [h_colk] at h_lv
  have hcorr_ad := corr_of_allowDirectives_update hcorr_prep
  have hpeek_ad : (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).peek? = some ':' := by
    split <;> exact h_pk
  have h_nd := allowDirectives_update_false s_prep
  have hS_ad : TSLYamlStream sp_start (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) sp_block ev_c ev [] :=
    ⟨hS.stream, by
      rw [show (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).tokens = s_prep.tokens by
          split <;> rfl]
      exact (preprocess_goOut h_pre).trans hS.events⟩
  have h_slots := slots_of_akpi h_pre h_akpi
  have h_nd' : s'.allowDirectives = false :=
    (L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h_dispatch).trans h_nd
  have h_base' : L4YAML.Proofs.IndentStackBase.SentinelBase s' :=
    L4YAML.Proofs.IndentStackBase.dispatchBlockIndicators_base h_dispatch
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq (by split <;> rfl))
  have h_mono' : L4YAML.Proofs.IndentStackMono.Mono s' :=
    L4YAML.Proofs.IndentStackMono.dispatchBlockIndicators_mono h_dispatch
      ((L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).of_indents_eq (by split <;> rfl))
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq (by split <;> rfl))
  obtain ⟨sp', -, hcorr', hS', hP'⟩ := colon_step
    (P := TResumeFrames (TDocStream sp_start sc) (FrameLevel.map k :: pendLevels sc)) (n := k) hS_ad hcorr_ad hpeek_ad
    h_dispatch h_nd h_slots
    (fun _ _ ev' hl hv => TResumeFrames.mapOpen (fun sp_end ev'' h => h_map _ _ (by
      rw [h_colk]; exact h)) h_ind (.emptyKeyNode k _ _ _ ev' hl hv))
    ⟨L4YAML.Proofs.StreamAccum.indicator_floor_colon_at_col_of_save hk hcorr_prep
      (by split <;> exact h_noflow) h_pcol h_pre h_dispatch, (indentCeil_of_levels h_base' h_mono' h_lv (by first | rfl | simp [FrameLevel.width] | (simp [FrameLevel.width]; omega)))⟩ h_next'
    (h_c.stamp (L4YAML.Proofs.PendingKeySound.preprocess_sound h_pre h_sound h_mono) h_noflow h_pk (.inr (slots_ne_of_right (L4YAML.Proofs.PendingKeySound.preprocess_sound h_pre h_sound h_mono) (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono) h_right)))
  exact ⟨false, _, sp', _, _, _, hS',
    hP'.imp fun _ _ x => x.rideMap (h_c.marksLe_colon h_pre) h_c.marksLe_colon_prep
      (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono) (by rw [← h_colk]; exact h_right) h_lv, hcorr', nofun,
    (fun hd => by rw [h_nd'] at hd; cases hd), h_base', h_mono', lineStart_of_indicator h_pre h_c⟩

/-- **The root `:` at a landing**: `colon_of_landing` over the document's node route (`[196]` at
`n = 0`). -/
lemma rootColon_of_landing {sp_start sp_block sp_scan sp_node sp_mid sp_prep : SurfPos}
    {sc s_prep s' : ScannerState} {ev_c ev : List Event}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_akpi : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv sc)
    (h_sound : L4YAML.Proofs.PendingKeySound.Sound sc)
    (h_poss : s_prep.simpleKey.possible = true) (h_pcol : s_prep.simpleKey.pos.col = s_prep.col)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':') (h_walk : ColonWalk s_prep s')
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_ssl : SSLComments sp_node sp_mid) (h_col : sp_mid.col = 0)
    (h_ws : GStar SSWhite sp_mid sp_prep) (h_suf : sp_mid.chars <:+ sp_scan.chars)
    (h_right : s_prep.currentIndent < (s_prep.col : Int))
    (h_nek : ∀ l, s_prep.explicitKeyLine = some l → l = s_prep.line)
    (h_node : ∀ sp_m ev_n, TBlockNode 0 .blockIn sp_node sp_m ev_n →
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_m (ev_c ++ ev ++ ev_n)) :
    TFrames0At sp_start sc s' :=
  colon_of_landing hS h_corr h0 h_base h_mono h_akpi h_poss h_pcol h_pre h_c h_walk hcorr_prep h_col h_ws h_suf
    h_right h_nek (fun _ _ h => h_node _ _ (by
      simpa using TBlockNode.blockMap 0 .blockIn s_prep.col _ _ _ _ [] _ (.none _) h_ssl (by simpa using h))) h_sound

/-- **The `:` on its line's indentation, past the park** (item 663): a line start at or behind the
park's cursor with only white space up to the landing.  Both cursors are the scanner's, and the line
start is a suffix of the park's input, so the side is false wherever a non-white character stands
between the two on the landing's line (`a: b`'s `:`). -/
@[expose] def LineStartLanding (sc s_prep : ScannerState) : Prop :=
  ∃ sp_scan sp_prep sp_l, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_prep ∧ sp_l.col = 0 ∧
    sp_l.chars <:+ sp_scan.chars ∧ GStar SSWhite sp_l sp_prep

/-- What `colonOpen_of_frames0` leaves right of the top level (items 694, 743): `OpenFinished`, or
the `:` across white space from a park that is no `-` / `?` park, on the park's line.  Every position
is the scanner's. -/
@[expose] def ColonOpenResidue (sp_start : SurfPos) (sc s_prep : ScannerState) : Prop :=
  OpenFinished sp_start sc ∨
    (¬ EntryLast sc ∧ ∃ sp_scan sp_prep, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_prep ∧
      GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0)

/-- **The `:` on an empty key right of the top level, off a park** (item 743, the twin of
`nestedOpen_of_park`): across a line start the level opens over the park's `entriesRoute` at the
landing's column; the rest is the `:` on the park's own line. -/
lemma colonOpen_of_park {sp_start sp_block sp_scan : SurfPos}
    {sc s_prep s' : ScannerState} {ev_c ev : List Event} {m : Nat}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_akpi : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv sc)
    (h_sound : L4YAML.Proofs.PendingKeySound.Sound sc)
    (h_ls : sc.col = 0 → sc.simpleKeyAllowed = true)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':') (h_walk : ColonWalk s_prep s')
    (h_right : s_prep.currentIndent < (s_prep.col : Int))
    (h_nek : ∀ l, s_prep.explicitKeyLine = some l → l = s_prep.line)
    (park : TPendingNode.ContentPark (TResumeFrames (TDocStream sp_start sc) (pendLevels sc)) sp_scan ':' ev_c m ev)
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m)
    (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc) :
    TFrames0At sp_start sc s' ∨
      ∃ sp_prep, ScannerSurfCorr s_prep sp_prep ∧ GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0 := by
  have h_noflow : s_prep.inFlow = false := by
    unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep ':' h_pre
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
    preprocess_some_ssl_comments_landing sc _ s_prep ':' h_corr h_pre (GStar.nil _)
      (fun _ _ => h_next.gate)
  obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
  obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [preprocess_some_peek h_pre]; simp)
  rcases h_disj with ⟨h_ssl, h_col', h_save⟩ | ⟨rfl, h_col, -⟩
  · have h1 : s_prep.indents = sc.indents := by
      rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 (h_c.not_boundary h_pre)) h_pre with h | h
      · exact h
      · omega
    have hk : m ≤ s_prep.col := by
      have h := h_floor.2
      unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf at h
      rw [← L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq h1] at h
      omega
    have h_key : s_prep.simpleKey.possible = true ∧ s_prep.simpleKey.pos.col = s_prep.col := by
      by_cases hz : sp_scan.col = 0
      · exact L4YAML.Proofs.StreamAccum.preprocess_saved_key_col (h_ls (by rw [← h_corr.col_eq]; exact hz))
          h_noflow h_pre
      · exact ⟨(h_save hz h_noflow).1, (h_save hz h_noflow).2.1⟩
    exact .inl (colon_of_landing hS h_corr h0 h_base h_mono h_akpi h_key.1 h_key.2 h_pre h_c h_walk hcorr_prep
      h_col' h_ws h_suf h_right h_nek (park.entriesRoute h_ssl hk).2 h_sound)
  · exact .inr ⟨_, hcorr_prep, h_ws, h_col⟩

/-- **The `:` that opens a level on an empty key, off the frames' depth-0 state**: the root push
where directives are allowed and behind `---`, the compact push behind a `-` or a `?` on its own line; the rest is
`ColonOpenResidue`, the indicator at or left of the top level, or a `?` pending on another line.
A simple key is allowed where directives are (the seed, behind `...`: the parks' `h_key`), and the cursor
behind `---` is off column 0 (`MarkerLine`); `h_akpi` is the fold's own (`Depth0`'s `akpi`). -/
lemma colonOpen_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_akpi : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv sc)
    (h_sound : L4YAML.Proofs.PendingKeySound.Sound sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':') (h_walk : ColonWalk s_prep s') :
    TFrames0At sp_start sc s' ∨ ColonOpenResidue sp_start sc s_prep ∨ (s_prep.col : Int) ≤ s_prep.currentIndent ∨
      ∃ l, s_prep.explicitKeyLine = some l ∧ l ≠ s_prep.line := by
  have hnb := h_c.not_boundary h_pre
  by_cases h_left : (s_prep.col : Int) ≤ s_prep.currentIndent
  · exact .inr (.inr (.inl h_left))
  have h_right : s_prep.currentIndent < (s_prep.col : Int) := by omega
  by_cases h_ek : ∃ l, s_prep.explicitKeyLine = some l ∧ l ≠ s_prep.line
  · exact .inr (.inr (.inr h_ek))
  have h_nek : ∀ l, s_prep.explicitKeyLine = some l → l = s_prep.line := fun l hl =>
    Classical.byContradiction fun hne => h_ek ⟨l, hl, hne⟩
  obtain ⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, h_bdp, h_e, h_base, h_mono, h_ls⟩ := hT
  have h_dpsc : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ h_pre]; exact h_c.1
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep ':' h_pre
  have h_pk := preprocess_some_peek h_pre
  cases bT with
  | true => rw [h_bdp rfl] at h_dpsc; cases h_dpsc
  | false =>
  cases hP with
  | noPending _ _ h_col h_nodoc h_nil hd hk =>
    subst h_nil
    have h_lv0 := h_e hd
    obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
      preprocess_some_ssl_comments_landing sc _ s_prep ':' h_corr h_pre (GStar.nil _)
        (fun _ h => absurd (by rw [← h_corr.col_eq]; exact h_col) h)
    obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
    obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [h_pk]; simp)
    rcases h_disj with ⟨h_ssl, h_col', -⟩ | ⟨-, h, -⟩
    · exact .inl (rootColon_of_landing hS h_corr h0 h_base h_mono h_akpi h_sound (L4YAML.Proofs.StreamAccum.preprocess_saved_key_col hk h_noflow h_pre).1
        (L4YAML.Proofs.StreamAccum.preprocess_saved_key_col hk h_noflow h_pre).2 h_pre h_c h_walk
        hcorr_prep h_ssl h_col' h_ws h_suf h_right h_nek
        (fun sp_m ev_n h => by
          rw [pendLevels_nil h_lv0]; exact .bottom _ _ (fun hd => by
          simpa using TLYamlStream.bareRoute h_nodoc sp_m ev_n h (hd _ h_corr))))
    · exact absurd h_col h
  | pendingDocEnd _ _ _ h_marker h_line h_next hd hk =>
    have h_lv0 := h_e hd
    obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
      preprocess_some_ssl_comments_landing sc _ s_prep ':' h_corr h_pre (GStar.nil _)
        (fun _ _ => h_next.gate)
    obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
    obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [h_pk]; simp)
    rcases h_disj with ⟨h_ssl, h_col', -⟩ | ⟨rfl, -⟩
    · exact .inl (rootColon_of_landing hS h_corr h0 h_base h_mono h_akpi h_sound (L4YAML.Proofs.StreamAccum.preprocess_saved_key_col hk h_noflow h_pre).1
        (L4YAML.Proofs.StreamAccum.preprocess_saved_key_col hk h_noflow h_pre).2 h_pre h_c h_walk
        hcorr_prep (L4YAML.Proofs.StreamAccum.sslComments_refl_of_col0 h_col') h_col' h_ws
        (List.suffix_refl _ |>.trans h_suf) h_right h_nek
        (fun sp_m ev_n h => by
          rw [pendLevels_nil h_lv0]
          exact .bottom _ _ (fun hd => by
            simpa using TLYamlStream.suffixRoute hS.stream h_marker h_ssl sp_m ev_n h
              (docFree_read h_corr hcorr_prep hnb (sslComments_suffix h_ssl) (whites_shape h_ws) hd))))
    · exact (L4YAML.Proofs.LineOpenGuard.LineTailSuffix.no_content_across_whites h_line h_ws
        (L4YAML.Proofs.LineOpenGuard.head_of_peek hcorr_prep h_pk) (by decide) (by decide) (by decide)).elim
  | pendingDocStart _ _ _ ed h_doc h_floor h_next _ h_mark =>
    obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
      preprocess_some_ssl_comments_landing sc _ s_prep ':' h_corr h_pre (GStar.nil _)
        (fun _ _ => h_next.gate)
    obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
    obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [h_pk]; simp)
    rcases h_disj with ⟨h_ssl, h_col', h_save⟩ | ⟨-, -, h_pay, -⟩
    · have h_sv := h_save (by rw [h_corr.col_eq]; exact h_mark.2.2.2) h_noflow
      exact .inl (rootColon_of_landing hS h_corr h0 h_base h_mono h_akpi h_sound h_sv.1 h_sv.2.1 h_pre h_c h_walk hcorr_prep
        h_ssl h_col' h_ws h_suf h_right h_nek
        (fun sp_m ev_n h => by
          simpa using h_doc sp_m ev_n (TAlt.left _ _ _ h)))
    · exact (L4YAML.Proofs.StreamAccum.dispatch_refutes_sameLine h_floor.1 h_mark.1 (Or.inr (Or.inl h_mark.2.1))
        (L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine sc s_prep ':' h_pre)
        (L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine sc s_prep ':' h_pre)
        (L4YAML.Proofs.StreamAccum.noflow_disp_of_noflow h_noflow) h_pay h_c.2).elim
  | pendingContent _ _ sp_gram _ _ h_closable h_run _ h_off _ h_last =>
    exact .inr (.inl (.inl ⟨_, sp_gram, h_corr, by rw [hS.events]; exact fun hn sp h => (h_closable hn sp h).close,
      h_run, h_off, h_last⟩))
  | pendingProps _ _ sp_node sp_p n _ ev_o ev_p h_sep h_props h_route h_floor h_next h_nd _ h_ent h_tab h_nl h_pl =>
    rcases colonOpen_of_park hS h_corr h0 h_base h_mono h_akpi h_sound h_ls h_pre h_c h_walk h_right h_nek
      (.props n sp_node sp_p ev_o ev_p h_sep h_props h_route (by decide) h_tab) h_floor h_next with
      h | ⟨sp_p', hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr (.inl (.inr ⟨h_ent, _, _, h_corr, hcp, hw, hcol⟩))
  | pendingBlock _ _ n _ _ h_close h_floor h_next h_nd h_col h_sk h_nl =>
    rcases colonOpen_of_park hS h_corr h0 h_base h_mono h_akpi h_sound h_ls h_pre h_c h_walk h_right h_nek
      (.block n _ h_close) h_floor h_next with h | ⟨sp_p', hcp, hw, -⟩
    · exact .inl h
    · exact .inl (compactColon_of_block hS h_close h_col h_sk h_corr h0 h_base h_mono h_akpi h_pre h_c h_walk
        hcp hw h_right h_nek h_sound)
  | pendingMapValue _ _ n _ _ h_close h_floor h_next h_nd h_ent h_nl =>
    rcases colonOpen_of_park hS h_corr h0 h_base h_mono h_akpi h_sound h_ls h_pre h_c h_walk h_right h_nek
      (.mapValue n _ h_close) h_floor h_next with h | ⟨sp_p', hcp, hw, hcol⟩
    · exact .inl h
    · exact .inr (.inl (.inr ⟨h_ent, _, _, h_corr, hcp, hw, hcol⟩))
  | pendingKey _ _ n _ _ h_close h_floor h_next h_nd h_col h_sk h_nl =>
    rcases colonOpen_of_park hS h_corr h0 h_base h_mono h_akpi h_sound h_ls h_pre h_c h_walk h_right h_nek
      (.mapValue n _ (fun _ _ h => h_close _ _ (.node _ _ _ _ _ h))) h_floor h_next with h | ⟨sp_p', hcp, hw, -⟩
    · exact .inl h
    · exact .inl (compactColon_of_block hS h_close h_col h_sk h_corr h0 h_base h_mono h_akpi h_pre h_c h_walk
        hcp hw h_right h_nek h_sound)
  | pendingBlockContent _ _ sp_gram _ _ _ h_closable _ h_run _ h_off _ h_last =>
    exact .inr (.inl (.inl ⟨_, sp_gram, h_corr, by rw [hS.events]; exact fun hn sp h => (h_closable hn sp h).close,
      h_run, h_off, .inl h_last⟩))

/-- The key's state over the levels `ks` (item 625): the plain scalar the content step parked, read as
`[193]`'s key at column `k`, with the route of the entry it opens into the mapping level over `ks`
(item 630: the entry's route, which a line's indentation and a compact `-` / `?` both give).  `pr`
(item 635) says the key so far is `[96]`'s property run with its content still to come: the cursor
stands at the run's end, no simple key allowed. -/
@[expose] def TKeyFramesOn (pr : Bool) (ks : List FrameLevel) (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ sp_block sp_scan sp_key sp_gram k ev_c ev_b ev_k,
    TSLYamlStream sp_start sc sp_block ev_c (ev_b ++ ev_k) [] ∧ ScannerSurfCorr sc sp_scan ∧
    (∀ sp_ind, GStar SSWhite sp_gram sp_ind → TImplicitKey sp_key sp_ind ev_k) ∧
    GStar SSWhite sp_gram sp_scan ∧
    (sp_gram = sp_scan → sc.col ≠ 0 →
      ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk sc ∧ sc.peek? = some '#')) ∧
    (∀ sp_e ev_e, TBlockMapEntry k sp_key sp_e ev_e →
      TResumeFrames (TFreeStream sp_start sp_key) (FrameLevel.map k :: ks) sp_e (ev_c ++ ev_b ++ ev_e)) ∧
    (∀ e, ForbiddenFree.DocFree sc e → SForbiddenFree sp_key e) ∧
    sc.simpleKey.possible = true ∧ sc.simpleKey.pos.col = k ∧ sc.allowDirectives = false ∧
    L4YAML.Proofs.IndentStackBase.SentinelBase sc ∧ L4YAML.Proofs.IndentStackMono.Mono sc ∧
    (pr = true → TCNsProperties 0 .blockKey sp_key sp_gram ev_k ∧ sp_gram = sp_scan ∧
      L4YAML.Proofs.StreamAccum.NextIsSep sc ∧ sc.needIndentCheck = false ∧ sc.simpleKeyAllowed = false ∧ PropLast sc ∧
      PropsShape sc sp_key sp_gram ev_k)

/-- The key's state stands over its levels with pending `?`s dropped. -/
lemma TKeyFramesOn.unpend {pr : Bool} {ks ks' : List FrameLevel} {sp_start : SurfPos} {sc : ScannerState}
    (hu : Unpend ks ks') (h : TKeyFramesOn pr ks sp_start sc) : TKeyFramesOn pr ks' sp_start sc := by
  obtain ⟨sp_block, sp_scan, sp_key, sp_gram, k, ev_c, ev_b, ev_k, hS, h_corr, h_head, h_run, h_gate, h_ent,
    rest⟩ := h
  exact ⟨sp_block, sp_scan, sp_key, sp_gram, k, ev_c, ev_b, ev_k, hS, h_corr, h_head, h_run, h_gate,
    fun sp_e ev_e he => (h_ent sp_e ev_e he).unpend (.cons (.inl rfl) hu), rest⟩

open L4YAML.Proofs.PendingKeySound in
/-- The key's state rides a change of marks that only drops pending `?`s. -/
lemma TKeyFramesOn.remark {pr : Bool} {s' s : ScannerState} (hm : MarksLe s' s) (L : List FrameLevel)
    {sp_start : SurfPos} {sc : ScannerState}
    (h : TKeyFramesOn pr (L.map (markPend s.indents s.pendingKeys)) sp_start sc) :
    TKeyFramesOn pr (L.map (markPend s'.indents s'.pendingKeys)) sp_start sc :=
  h.unpend (unpend_map (pendAt_of_marksLe hm) L)

/-- The frames' state behind an implicit key right of the top level: the key's state over the
scanner's levels (its `:` opens the mapping level). -/
@[expose] def TKeyFrames0 (pr : Bool) (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  TKeyFramesOn pr (pendLevels sc) sp_start sc ∧
    ∀ l ks, levelsOf sc = l :: ks → l.width < sc.simpleKey.pos.col

/-- The key's state right of the top level, over the scanner's levels (item 709). -/
lemma keyFrames0_of_right {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char} {pr : Bool}
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_right : s_prep.currentIndent < (s_prep.col : Int))
    (hK : TKeyFramesOn pr (pendLevels sc) sp_start s') (hcol : s'.simpleKey.pos.col = s_prep.col) :
    TKeyFrames0 pr sp_start s' := by
  have h_lv := levelsOf_content_of_right h_pre h_c h_right
  refine ⟨hK.unpend (by
    rw [pendLevels_of_eq h_lv]; exact unpend_map (pendAt_of_marksLe (h_c.marksLe h_pre)) _), fun l ks hl => ?_⟩
  rw [h_lv] at hl
  have hw := levelsOf_head_width h_base h_mono hl
  have h_ind : s_prep.indents = sc.indents := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 h_c.not_boundary) h_pre with h | h
    · exact h
    · omega
  have := L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq h_ind
  rw [hcol]; omega

/-- The frames' state behind the implicit key of a later entry (item 625): the key's state over the
levels below the top mapping level, which stands at the key's column (its `:` keeps the levels). -/
@[expose] def TKeyStay0 (pr : Bool) (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ ks, TKeyFramesOn pr (ks.map (markPend sc.indents sc.pendingKeys)) sp_start sc ∧
    (levelsOf sc = FrameLevel.map sc.simpleKey.pos.col :: ks ∨
      levelsOf sc = FrameLevel.seq sc.simpleKey.pos.col :: FrameLevel.map sc.simpleKey.pos.col :: ks)

/-- `[187]`'s entries are a level's compact tail. -/
lemma mapTail_of_entries {n : Nat} : ∀ {s b : SurfPos} {ev : List Event},
    TBlockMapEntries n s b ev → LaterColonAt n s → TCompactMapTail n s b ev
  | _, _, _, .single _ s s₁ s' ev1 hi he, hl => by
    simpa using TCompactMapTail.cons n s s₁ s' s' ev1 [] hi (hl _ hi) he (.nil _ _)
  | _, _, _, .cons _ s s₁ s₂ s' ev1 ev2 hi he hl' ht, hl =>
    .cons n s s₁ s₂ s' ev1 ev2 hi (hl _ hi) he (mapTail_of_entries ht hl')

/-- A `:` behind a saved key at the top level's column pushes no level (item 625) and shuts the
sequence above it (item 731): the preprocess pops nothing, `scanValueClearKey` is the identity,
`scanValuePrepare` pushes only right of the top, and the step is `WalkShut`. -/
lemma levelsOf_shut_keyColon {sc s_prep s' : ScannerState} {k : Nat} {ks : List FrameLevel}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':') (h_noflow : s_prep.inFlow = false)
    (h_rightc : s_prep.currentIndent < (s_prep.col : Int))
    (h_poss : s_prep.simpleKey.possible = true)
    (h_at : (s_prep.simpleKey.pos.col : Int) = s_prep.currentIndent)
    (h_nek : KeyKept s_prep)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_walk : ColonWalk s_prep s')
    (h_top : levelsOf sc = FrameLevel.map k :: ks ∨
      levelsOf sc = FrameLevel.seq k :: FrameLevel.map k :: ks) :
    levelsOf s' = FrameLevel.map k :: ks := by
  have h1 : s_prep.indents = sc.indents := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 (h_c.not_boundary h_pre)) h_pre with h | h
    · exact h
    · omega
  obtain ⟨-, h_dispatch⟩ := h_c
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s_ad at h_dispatch
  have h3 : s_ad.indents = sc.indents ∧ s_ad.inFlow = false ∧
      (s_ad.simpleKey.pos.col : Int) = s_ad.currentIndent ∧ s_ad.simpleKey.possible = true ∧
      KeyKept s_ad := by
    rw [← h_ad, ← h1]; split <;> exact ⟨rfl, h_noflow, h_at, h_poss, h_nek⟩
  obtain ⟨h_ind, h_nf, h_ci, hp, h_ek⟩ := h3
  have hk := scanValue_indents_eq (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h_dispatch)
  have h_id : scanValueClearKey s_ad = s_ad := h_ek.clearKey
  rw [h_id] at hk
  have h_keep : (scanValuePrepare s_ad).indents = s_ad.indents := by
    have h_ngt : ¬ ((s_ad.simpleKey.pos.col : Int) > s_ad.currentIndent) := by omega
    unfold scanValuePrepare
    simp [hp, h_nf, h_ngt]
  exact levelsOf_shut (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base)
    (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono) (by rw [hk, h_keep, h_ind, h1])
    (h_walk.shut_key h_poss h_at h_nek)
    (by rw [levelsOf_congr h1 fun _ => L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk h_pre]; exact h_top)

/-- **A `:` behind a saved key right of the top level opens a mapping level at the key's column**:
the preprocess pops nothing, `scanValueClearKey` is the identity and `scanValuePrepare` pushes at
the saved key's column. -/
lemma levelsOf_open_keyColon {sc s_prep s' : ScannerState}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':') (h_noflow : s_prep.inFlow = false)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_rightc : s_prep.currentIndent < (s_prep.col : Int))
    (h_right : s_prep.currentIndent < (s_prep.simpleKey.pos.col : Int))
    (h_poss : s_prep.simpleKey.possible = true)
    (h_nek : KeyKept s_prep)
    (h_walk : ColonWalk s_prep s') :
    levelsOf s' = FrameLevel.map s_prep.simpleKey.pos.col :: levelsOf sc := by
  have h1 : s_prep.indents = sc.indents := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 (h_c.not_boundary h_pre)) h_pre with h | h
    · exact h
    · omega
  obtain ⟨-, h_dispatch⟩ := h_c
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s_ad at h_dispatch
  have h3 : s_ad.indents = sc.indents ∧ s_ad.inFlow = false ∧
      s_ad.currentIndent = s_prep.currentIndent ∧ s_ad.simpleKey = s_prep.simpleKey ∧
      KeyKept s_ad := by
    rw [← h_ad, ← h1]; split <;> exact ⟨rfl, h_noflow, rfl, rfl, h_nek⟩
  obtain ⟨h_ind, h_nf, h_ci, h_sk, h_ek⟩ := h3
  have hk := scanValue_indents_eq (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h_dispatch)
  have h_id : scanValueClearKey s_ad = s_ad := h_ek.clearKey
  have h_gt : (s_ad.simpleKey.pos.col : Int) > s_ad.currentIndent := by
    rw [h_sk, h_ci]; exact h_right
  rw [h_id] at hk
  unfold scanValuePrepare at hk
  simp only [h_sk ▸ h_poss, h_nf, h_gt, ite_true, Bool.not_false] at hk
  rw [levelsOf_kept_push (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base)
    (hk.trans (by rw [h_ind, h1])) (h_walk.kept h_rightc fun _ => h_right),
    levelsOf_congr h1 fun k => L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk h_pre, h_sk]
  simp [FrameLevel.ofEntry]

lemma whites_chars_col {a b : SurfPos} (h : GStar SSWhite a b) :
    ∃ ws : List Char, a.chars = ws ++ b.chars ∧ b.col = a.col + ws.length := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons s₁ s₂ s₃ h1 _ ih =>
    obtain ⟨ws, hw, hc⟩ := ih
    cases h1 with
    | space rest col => exact ⟨' ' :: ws, by simp only at hw; simp [hw], by simp only at hc; simp [hc]; omega⟩
    | tab rest col => exact ⟨'\t' :: ws, by simp only at hw; simp [hw], by simp only at hc; simp [hc]; omega⟩

/-- **`LineStartLanding` is the scanner's to refute** (item 663): on it, the landing stands at least its
own column past the park's cursor.  A `:` on its key's line, the key behind the cursor, is off it. -/
lemma LineStartLanding.offset_le {sc s_prep : ScannerState} (h : LineStartLanding sc s_prep)
    (h_in : s_prep.input = sc.input) : sc.offset + s_prep.col ≤ s_prep.offset := by
  obtain ⟨sp_scan, sp_prep, sp_l, h₁, h₂, h0, ⟨t, ht⟩, hw⟩ := h
  obtain ⟨ws, hws, hcol⟩ := whites_chars_col hw
  obtain ⟨pre, hpre, hb⟩ := h₁.input_prefix
  obtain ⟨pre', hpre', hb'⟩ := h₂.input_prefix
  have : pre' = pre ++ t ++ ws := by
    apply List.append_cancel_right (bs := sp_prep.chars)
    rw [← hpre', h_in, hpre, ← ht, hws]; simp
  have hlen := L4YAML.Proofs.TabIndentBridge.listByteSize_length_le ws
  rw [← hb, ← hb', this, listByteSize_append, listByteSize_append, ← h₂.col_eq, hcol, h0]
  omega

/-- The implicit key's `:` off the key's state over `ks`, the levels after it given (item 625): the
level at the key's column stands on `[193]`'s entry (`TResumeFrames.mapOpen` over the key's route). -/
lemma keyColon_of_keyFramesOn {sp_start : SurfPos} {sc s_prep s' : ScannerState} {ks L : List FrameLevel}
    {pr : Bool}
    (hK : TKeyFramesOn pr ks sp_start sc) (h0 : sc.flowLevel = 0)
    (h_akpi : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':')
    (h_kline : s_prep.simpleKey.pos.line = s_prep.line)
    (h_behind : s_prep.simpleKey.pos.offset ≠ s_prep.offset)
    (h_lv : levelsOf s' = FrameLevel.map s_prep.simpleKey.pos.col :: L)
    (h_ride : Unpend (FrameLevel.map s_prep.simpleKey.pos.col :: ks) (pendLevels s'))
    (h_sound : L4YAML.Proofs.PendingKeySound.Sound sc) :
    TFrames0At sp_start sc s' ∨ LineStartLanding sc s_prep := by
  have h_inh : s_prep.simpleKey = sc.simpleKey :=
    (L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape h_pre).resolve_left
      (fun h => h_behind (by rw [h.2]; rfl))
  obtain ⟨sp_block, sp_scan, sp_key, sp_gram, k, ev_c, ev_b, ev_k, hS, h_corr,
    h_head, h_run, h_gate, h_ent, h_link, h_poss, h_kcol, h_nd0, h_base, h_mono, -⟩ := hK
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  have h_pk := preprocess_some_peek h_pre
  have h_dispatch := h_c.2
  have h_next' := dispatchBlock_next_of_some h_noflow h_pk h_dispatch
  obtain ⟨sp_mid, sp_ws, sp_prep, h_disj, h_ws, -, hcorr_prep, h_pk', h_suf⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_landing sc _ s_prep ':' h_corr h_pre h_run h_gate
  obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [h_pk]; simp)
  rcases h_disj with ⟨-, h_col', -⟩ | ⟨rfl, -⟩
  · exact .inr ⟨_, _, sp_mid, h_corr, hcorr_prep, h_col', h_suf, h_ws⟩
  refine .inl ?_
  have h_poss' : s_prep.simpleKey.possible = true := by rw [h_inh]; exact h_poss
  rw [h_inh, h_kcol] at h_lv h_ride
  have hcorr_ad := corr_of_allowDirectives_update hcorr_prep
  have hpeek_ad : (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).peek? = some ':' := by
    split <;> exact h_pk
  have h_nd := allowDirectives_update_false s_prep
  have hS_ad : TSLYamlStream sp_start (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) sp_block ev_c
      (ev_b ++ ev_k) [] :=
    ⟨hS.stream, by
      rw [show (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).tokens = s_prep.tokens by
          split <;> rfl]
      exact (preprocess_goOut h_pre).trans hS.events⟩
  have h_slots := slots_of_akpi h_pre h_akpi
  have h_nd' : s'.allowDirectives = false :=
    (L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h_dispatch).trans h_nd
  have h_base' : L4YAML.Proofs.IndentStackBase.SentinelBase s' :=
    L4YAML.Proofs.IndentStackBase.dispatchBlockIndicators_base h_dispatch
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq (by split <;> rfl))
  have h_mono' : L4YAML.Proofs.IndentStackMono.Mono s' :=
    L4YAML.Proofs.IndentStackMono.dispatchBlockIndicators_mono h_dispatch
      ((L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).of_indents_eq (by split <;> rfl))
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq (by split <;> rfl))
  have h_key := h_head _ (GStar_trans h_run h_ws)
  obtain ⟨sp', -, hcorr', hS', hP'⟩ := colon_step
    (P := TResumeFrames (TDocStream sp_start sc) (FrameLevel.map k :: ks)) (n := k) hS_ad hcorr_ad hpeek_ad
    h_dispatch h_nd h_slots
    (fun _ _ ev' hl hv => by
      simpa [List.append_assoc] using (h_ent _ _ (.implicitKeyNode k _ _ _ _ ev_k ev' h_key hl hv)).imp
        (fun _ _ y hd => y (h_link _ hd)))
    ⟨L4YAML.Proofs.StreamAccum.implicit_key_floor h_poss h_kcol h_inh h_kline h_behind h_noflow h_pre h_dispatch, (indentCeil_of_levels h_base' h_mono' h_lv (by first | rfl | simp [FrameLevel.width] | (simp [FrameLevel.width]; omega)))⟩
    h_next' (h_c.stamp (L4YAML.Proofs.PendingKeySound.preprocess_sound h_pre h_sound h_mono) h_noflow h_pk (.inl ⟨h_poss', fun l _ =>
      (Classical.em (l = s_prep.line)).imp_right fun hne => ⟨h_behind, by rw [h_kline]; exact fun h => hne h.symm⟩⟩))
  exact ⟨false, _, sp', _, _, _, hS', hP'.imp fun _ _ x => x.unpend h_ride, hcorr', nofun,
    (fun hd => by rw [h_nd'] at hd; cases hd), h_base', h_mono', lineStart_of_indicator h_pre h_c⟩

/-- **The `:`'s own confirmation puts its key on the cursor's line** (item 650): outside flow, with no
`?` pending on another line, `scanValueClearKey` leaves the saved key and §7.4's check in
`scanValueValidate` refuses a key on another line. -/
lemma colon_key_line {s_prep s' : ScannerState}
    (h_c : IndicatorStep s_prep s' ':') (h_noflow : s_prep.inFlow = false)
    (h_poss : s_prep.simpleKey.possible = true)
    (h_nek : KeyKept s_prep) :
    s_prep.simpleKey.pos.line = s_prep.line := by
  have hmain : ∀ sd : ScannerState, sd.simpleKey = s_prep.simpleKey → sd.line = s_prep.line →
      sd.explicitKeyLine = s_prep.explicitKeyLine → sd.inFlow = false → sd.offset = s_prep.offset →
      scanNextToken_dispatchBlockIndicators sd ':' = .ok (some s') →
      s_prep.simpleKey.pos.line = s_prep.line := by
    intro sd hsk hln hek hfl hoff hdd
    have h := L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue hdd
    have h_id : scanValueClearKey sd = sd :=
      KeyKept.clearKey (fun l hl => by rw [hsk, hln, hoff]; exact h_nek l (by rw [← hek]; exact hl))
    unfold scanValue at h
    simp only [bind, Except.bind] at h
    split at h
    case h_1 => cases h
    case h_2 u hval =>
      rw [h_id] at hval
      have := L4YAML.Proofs.StreamAccum.scanValueValidate_ok_keyLine (s := sd) (by cases u; exact hval) hfl
        (by rw [hsk]; exact h_poss)
      rw [← hsk, ← hln]; exact this
  exact hmain _ (by split <;> rfl) (by split <;> rfl) (by split <;> rfl)
    (by unfold ScannerState.inFlow at h_noflow ⊢; split <;> exact h_noflow) (by split <;> rfl) h_c.2

/-- **The implicit key's `:` off its key's state**: the `:` on the key's line, the key right of the
top level and no `?` pending on another line, opens a mapping level at the key's column on `[193]`'s
entry and parks behind the indicator; the rest is the cursor crossing to a line's start. -/
lemma keyColon_of_keyFrames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState}
    {pr : Bool}
    (hK' : TKeyFrames0 pr sp_start sc) (h0 : sc.flowLevel = 0)
    (h_akpi : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv sc)
    (h_sound : L4YAML.Proofs.PendingKeySound.Sound sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':') (h_walk : ColonWalk s_prep s')
    (h_behind : s_prep.simpleKey.pos.offset ≠ s_prep.offset)
    (h_rightc : s_prep.currentIndent < (s_prep.col : Int))
    (h_right : s_prep.currentIndent < (s_prep.simpleKey.pos.col : Int))
    (h_nek : KeyKept s_prep) :
    TFrames0At sp_start sc s' ∨ LineStartLanding sc s_prep := by
  have hK := hK'.1
  have h_inh : s_prep.simpleKey = sc.simpleKey :=
    (L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape h_pre).resolve_left
      (fun h => h_behind (by rw [h.2]; rfl))
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  have h_poss' : s_prep.simpleKey.possible = true := by
    rw [h_inh]; obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, h_poss, -⟩ := hK; exact h_poss
  have h_bm : L4YAML.Proofs.IndentStackBase.SentinelBase sc ∧ L4YAML.Proofs.IndentStackMono.Mono sc := by
    obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, h_base, h_mono, -⟩ := hK
    exact ⟨h_base, h_mono⟩
  have h_lv := levelsOf_open_keyColon h_pre h_c h_noflow h_bm.1 h_rightc h_right h_poss' h_nek h_walk
  exact keyColon_of_keyFramesOn hK h0 h_akpi h_pre h_c (colon_key_line h_c h_noflow h_poss' h_nek) h_behind
    h_lv (Unpend.openMap (h_c.marksLe_colon h_pre) h_c.marksLe_colon_prep
      (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_bm.2) h_right h_lv) h_sound

/-- **The `:` behind the key of a later entry** (item 625): the `:` on the key's line, the key at the
top mapping level's column, keeps the levels; the level goes on with `[193]`'s entry
(`TResumeFrames.mapOpen` over the key's route into the levels below). -/
lemma keyColon_of_keyStay0 {sp_start : SurfPos} {sc s_prep s' : ScannerState}
    {pr : Bool}
    (hK : TKeyStay0 pr sp_start sc) (h0 : sc.flowLevel = 0)
    (h_akpi : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv sc)
    (h_sound : L4YAML.Proofs.PendingKeySound.Sound sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':') (h_walk : ColonWalk s_prep s')
    (h_behind : s_prep.simpleKey.pos.offset ≠ s_prep.offset)
    (h_rightc : s_prep.currentIndent < (s_prep.col : Int))
    (h_at : (s_prep.simpleKey.pos.col : Int) = s_prep.currentIndent)
    (h_nek : KeyKept s_prep) :
    TFrames0At sp_start sc s' ∨ LineStartLanding sc s_prep := by
  obtain ⟨ks, hK, h_top⟩ := hK
  have h_inh : s_prep.simpleKey = sc.simpleKey :=
    (L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape h_pre).resolve_left
      (fun h => h_behind (by rw [h.2]; rfl))
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  have h_poss' : s_prep.simpleKey.possible = true := by
    rw [h_inh]; obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, h_poss, -⟩ := hK; exact h_poss
  have h_bm : L4YAML.Proofs.IndentStackBase.SentinelBase sc ∧ L4YAML.Proofs.IndentStackMono.Mono sc := by
    obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, h_base, h_mono, -⟩ := hK
    exact ⟨h_base, h_mono⟩
  have h_lv := levelsOf_shut_keyColon h_pre h_c h_noflow h_rightc h_poss' h_at h_nek h_bm.1 h_bm.2 h_walk
    (k := s_prep.simpleKey.pos.col) (ks := ks) (by rw [h_inh]; exact h_top)
  exact keyColon_of_keyFramesOn hK h0 h_akpi h_pre h_c (colon_key_line h_c h_noflow h_poss' h_nek) h_behind
    h_lv (Unpend.stay (h_c.marksLe_colon h_pre) h_lv (h_c.unpend_keyColon
      (L4YAML.Proofs.PendingKeySound.preprocess_sound h_pre h_sound h_bm.2)
      (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_bm.2) h_noflow h_poss' h_nek h_at h_at)) h_sound

section FlowKeyT

open L4YAML.Proofs.FlowKeyLift L4YAML.Proofs.SurfaceSpan

/-- The T twin of `props_toKey`: a property run re-reads at the key context with its own events,
unless its interior separation crossed a line (item 637). -/
lemma tprops_toKey {n : Nat} {c tc : L4YAML.YamlContext} (hp : KeyPair c tc)
    {s s' : SurfPos} {ev : List Event} (h : TCNsProperties n c s s' ev) :
    TCNsProperties 0 tc s s' ev ∨ SepResidue s s' := by
  cases h with
  | tagFirst _ _ _ _ _ ht ho =>
    cases ho with
    | none => exact .inl (.tagFirst _ _ _ _ _ ht (.none _))
    | some _ _ _ hq =>
      cases hq with
      | mk _ _ _ _ _ hs ha =>
        rcases sep_toKey hp hs.1 with hs' | hres
        · exact .inl (.tagFirst _ _ _ _ _ ht (.some _ _ _ (.mk _ _ _ _ _ ⟨hs', hs.2⟩ ha)))
        · exact .inr (breakOrEnd_extend_right (scNsAnchorProperty_suffix ha.1)
            (breakOrEnd_extend_left (scNsTagProperty_suffix ht.1) hres))
  | anchorFirst _ _ _ _ _ ha ho =>
    cases ho with
    | none => exact .inl (.anchorFirst _ _ _ _ _ ha (.none _))
    | some _ _ _ hq =>
      cases hq with
      | mk _ _ _ _ _ hs ht =>
        rcases sep_toKey hp hs.1 with hs' | hres
        · exact .inl (.anchorFirst _ _ _ _ _ ha (.some _ _ _ (.mk _ _ _ _ _ ⟨hs', hs.2⟩ ht)))
        · exact .inr (breakOrEnd_extend_right (scNsTagProperty_suffix ht.1)
            (breakOrEnd_extend_left (scNsAnchorProperty_suffix ha.1) hres))

/-! The T twin of `FlowKeyLift` §3 (item 637): the same arms, the events carried unchanged. -/

mutual

lemma tFlowNode_toKey {ev : List Event} {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    (h : TFlowNode n c s s' ev) (hp : KeyPair c tc) :
    TFlowNode 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .alias _ _ _ _ _ ha =>
    exact Or.inl (TFlowNode.alias 0 tc _ _ _ ha)
  | .content _ _ _ _ _ hc =>
    rcases tFlowContent_toKey hc hp with hc2 | hres
    · exact Or.inl (TFlowNode.content 0 tc _ _ _ hc2)
    · exact Or.inr hres
  | .propsContent _ _ _ _ _ _ _ _ hprops hsep _ hc =>
    have qprops := tprops_suffix hprops
    have qsep := sSeparate_suffix hsep
    have qc := tFlowContent_suffix hc
    rcases tprops_toKey hp hprops with hprops2 | hres
    · rcases sep_toKey hp hsep with hsep2 | hres
      · rcases tFlowContent_toKey hc hp with hc2 | hres
        · exact Or.inl (TFlowNode.propsContent 0 tc _ _ _ _ _ _ hprops2 hsep2
            (fun h => by rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases h) hc2)
        · exact Or.inr (sepResidue_widen (qsep.trans qprops) (List.suffix_refl _) hres)
      · exact Or.inr (sepResidue_widen qprops qc hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qc.trans qsep) hres)
  | .propsEmpty _ _ _ _ _ hprops =>
    rcases tprops_toKey hp hprops with hprops2 | hres
    · exact Or.inl (TFlowNode.propsEmpty 0 tc _ _ _ hprops2)
    · exact Or.inr hres
termination_by structural h

lemma tFlowContent_toKey {ev : List Event} {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    (h : TFlowContent n c s s' ev) (hp : KeyPair c tc) :
    TFlowContent 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .plain _ _ _ _ hpl =>
    rcases plain_toKey hp hpl with hpl2 | hres
    · exact Or.inl (TFlowContent.plain 0 tc _ _ hpl2)
    · exact Or.inr (Or.inl (plainResidue_break hres))
  | .flowSeq _ _ _ _ _ hfs =>
    rcases tFlowSequence_toKey hfs hp with hfs2 | hres
    · exact Or.inl (TFlowContent.flowSeq 0 tc _ _ _ hfs2)
    · exact Or.inr hres
  | .flowMap _ _ _ _ _ hfm =>
    rcases tFlowMapping_toKey hfm hp with hfm2 | hres
    · exact Or.inl (TFlowContent.flowMap 0 tc _ _ _ hfm2)
    · exact Or.inr hres
  | .singleQ _ _ _ _ hsq =>
    rcases singleQuoted_toKey hp hsq with hsq2 | hres
    · exact Or.inl (TFlowContent.singleQ 0 tc _ _ hsq2)
    · exact Or.inr (Or.inl (singleResidue_break hres))
  | .doubleQ _ _ _ _ hdq =>
    rcases doubleQuoted_toKey hp hdq with hdq2 | hres
    · exact Or.inl (TFlowContent.doubleQ 0 tc _ _ hdq2)
    · exact Or.inr (Or.inl (doubleResidue_break hres))
termination_by structural h

lemma tCFlowJsonContent_toKey {ev : List Event} {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    (h : TCFlowJsonContent n c s s' ev) (hp : KeyPair c tc) :
    TCFlowJsonContent 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .flowSeq _ _ _ _ _ hfs =>
    rcases tFlowSequence_toKey hfs hp with hfs2 | hres
    · exact Or.inl (TCFlowJsonContent.flowSeq 0 tc _ _ _ hfs2)
    · exact Or.inr hres
  | .flowMap _ _ _ _ _ hfm =>
    rcases tFlowMapping_toKey hfm hp with hfm2 | hres
    · exact Or.inl (TCFlowJsonContent.flowMap 0 tc _ _ _ hfm2)
    · exact Or.inr hres
  | .singleQ _ _ _ _ hsq =>
    rcases singleQuoted_toKey hp hsq with hsq2 | hres
    · exact Or.inl (TCFlowJsonContent.singleQ 0 tc _ _ hsq2)
    · exact Or.inr (Or.inl (singleResidue_break hres))
  | .doubleQ _ _ _ _ hdq =>
    rcases doubleQuoted_toKey hp hdq with hdq2 | hres
    · exact Or.inl (TCFlowJsonContent.doubleQ 0 tc _ _ hdq2)
    · exact Or.inr (Or.inl (doubleResidue_break hres))
termination_by structural h

lemma tCFlowJsonNode_toKey {ev : List Event} {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    (h : TCFlowJsonNode n c s s' ev) (hp : KeyPair c tc) :
    TCFlowJsonNode 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .content _ _ _ _ _ hc =>
    rcases tCFlowJsonContent_toKey hc hp with hc2 | hres
    · exact Or.inl (TCFlowJsonNode.content 0 tc _ _ _ hc2)
    · exact Or.inr hres
  | .propsContent _ _ _ _ _ _ _ _ hprops hsep hc =>
    have qprops := tprops_suffix hprops
    have qsep := sSeparate_suffix hsep
    have qc := tCFlowJsonContent_suffix hc
    rcases tprops_toKey hp hprops with hprops2 | hres
    · rcases sep_toKey hp hsep with hsep2 | hres
      · rcases tCFlowJsonContent_toKey hc hp with hc2 | hres
        · exact Or.inl (TCFlowJsonNode.propsContent 0 tc _ _ _ _ _ _ hprops2 hsep2 hc2)
        · exact Or.inr (sepResidue_widen (qsep.trans qprops) (List.suffix_refl _) hres)
      · exact Or.inr (sepResidue_widen qprops qc hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qc.trans qsep) hres)
termination_by structural h

lemma tFlowSequence_toKey {ev : List Event} {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    (h : TFlowSequence n c s s' ev) (hp : KeyPair c tc) :
    TFlowSequence 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .empty _ _ _ _ _ _ hl1 hsep hl2 =>
    have ql1 := glit_suffix hl1
    have ql2 := glit_suffix hl2
    rcases sepOpt_toKey hp hsep with hsep2 | hres
    · exact Or.inl (TFlowSequence.empty 0 tc _ _ _ _ hl1 hsep2 hl2)
    · exact Or.inr (sepResidue_widen ql1 ql2 hres)
  | .nonempty _ _ _ _ _ _ _ _ hl1 hsep hent hl2 =>
    have ql1 := glit_suffix hl1
    have qsep := gopt_suffix (fun _ _ => sSeparate_suffix) hsep
    have qent := tFlowSeqEntries_suffix hent
    have ql2 := glit_suffix hl2
    rcases sepOpt_toKey hp hsep with hsep2 | hres
    · rcases tFlowSeqEntries_toKey hent hp.inFlow with hent2 | hres
      · exact Or.inl (TFlowSequence.nonempty 0 tc _ _ _ _ _ _ hl1 hsep2 hent2 hl2)
      · exact Or.inr (sepResidue_widen (qsep.trans ql1) ql2 hres)
    · exact Or.inr (sepResidue_widen ql1 (ql2.trans qent) hres)
termination_by structural h

lemma tFlowSeqEntries_toKey {ev : List Event} {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    (h : TFlowSeqEntries n c s s' ev) (hp : KeyPair c tc) :
    TFlowSeqEntries 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .single _ _ _ _ _ _ hent hsep =>
    have qent := tFlowSeqEntry_suffix hent
    have qsep := gopt_suffix (fun _ _ => sSeparate_suffix) hsep
    rcases tFlowSeqEntry_toKey hent hp with hent2 | hres
    · rcases sepOpt_toKey hp hsep with hsep2 | hres
      · exact Or.inl (TFlowSeqEntries.single 0 tc _ _ _ _ hent2 hsep2)
      · exact Or.inr (sepResidue_widen qent (List.suffix_refl _) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) qsep hres)
  | .consMore _ _ _ _ _ _ _ _ _ _ hent hsep1 hcomma hsep2 hrest =>
    have qent := tFlowSeqEntry_suffix hent
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcomma := glit_suffix hcomma
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qrest := tFlowSeqEntries_suffix hrest
    rcases tFlowSeqEntry_toKey hent hp with hent2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases tFlowSeqEntries_toKey hrest hp with hrest2 | hres
          · exact Or.inl (TFlowSeqEntries.consMore 0 tc _ _ _ _ _ _ _ _ hent2 hsep1b hcomma hsep2b hrest2)
          · exact Or.inr (sepResidue_widen (qsep2.trans (qcomma.trans (qsep1.trans qent))) (List.suffix_refl _) hres)
        · exact Or.inr (sepResidue_widen (qcomma.trans (qsep1.trans qent)) qrest hres)
      · exact Or.inr (sepResidue_widen qent (qrest.trans (qsep2.trans qcomma)) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qrest.trans (qsep2.trans (qcomma.trans qsep1))) hres)
  | .consEnd _ _ _ _ _ _ _ _ hent hsep1 hcomma hsep2 =>
    have qent := tFlowSeqEntry_suffix hent
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcomma := glit_suffix hcomma
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    rcases tFlowSeqEntry_toKey hent hp with hent2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · exact Or.inl (TFlowSeqEntries.consEnd 0 tc _ _ _ _ _ _ hent2 hsep1b hcomma hsep2b)
        · exact Or.inr (sepResidue_widen (qcomma.trans (qsep1.trans qent)) (List.suffix_refl _) hres)
      · exact Or.inr (sepResidue_widen qent (qsep2.trans qcomma) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qsep2.trans (qcomma.trans qsep1)) hres)
termination_by structural h

lemma tFlowSeqEntry_toKey {ev : List Event} {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    (h : TFlowSeqEntry n c s s' ev) (hp : KeyPair c tc) :
    TFlowSeqEntry 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .node _ _ _ _ _ hn =>
    rcases tFlowNode_toKey hn hp with hn2 | hres
    · exact Or.inl (TFlowSeqEntry.node 0 tc _ _ _ hn2)
    · exact Or.inr hres
  | .pairValue _ _ _ _ _ _ _ _ _ _ hk hsep1 hline hcolon hsep2 hv =>
    have qk := tFlowNode_suffix hk
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcolon := glit_suffix hcolon
    have qsep2 := sSeparate_suffix hsep2
    have qv := tFlowNode_suffix hv
    rcases tFlowNode_toKey hk hp with hk2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sep_toKey hp hsep2 with hsep2b | hres
        · rcases tFlowNode_toKey hv hp with hv2 | hres
          · exact Or.inl (TFlowSeqEntry.pairValue 0 tc _ _ _ _ _ _ _ _ hk2 hsep1b hline hcolon hsep2b hv2)
          · exact Or.inr (sepResidue_widen (qsep2.trans (qcolon.trans (qsep1.trans qk))) (List.suffix_refl _) hres)
        · exact Or.inr (sepResidue_widen (qcolon.trans (qsep1.trans qk)) qv hres)
      · exact Or.inr (sepResidue_widen qk (qv.trans (qsep2.trans qcolon)) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qv.trans (qsep2.trans (qcolon.trans qsep1))) hres)
  | .pairEmpty _ _ _ _ _ _ _ hk hsep hline hcolon =>
    have qk := tFlowNode_suffix hk
    have qsep := gopt_suffix (fun _ _ => sSeparate_suffix) hsep
    have qcolon := glit_suffix hcolon
    rcases tFlowNode_toKey hk hp with hk2 | hres
    · rcases sepOpt_toKey hp hsep with hsep2 | hres
      · exact Or.inl (TFlowSeqEntry.pairEmpty 0 tc _ _ _ _ _ hk2 hsep2 hline hcolon)
      · exact Or.inr (sepResidue_widen qk qcolon hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qcolon.trans qsep) hres)
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ hk hsep1 hline hcolon hsep2 hv =>
    have qk := tCFlowJsonNode_suffix hk
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcolon := glit_suffix hcolon
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qv := tFlowNode_suffix hv
    rcases tCFlowJsonNode_toKey hk hp with hk2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases tFlowNode_toKey hv hp with hv2 | hres
          · exact Or.inl (TFlowSeqEntry.pairJsonAdjacentValue 0 tc _ _ _ _ _ _ _ _ hk2 hsep1b hline hcolon hsep2b hv2)
          · exact Or.inr (sepResidue_widen (qsep2.trans (qcolon.trans (qsep1.trans qk))) (List.suffix_refl _) hres)
        · exact Or.inr (sepResidue_widen (qcolon.trans (qsep1.trans qk)) qv hres)
      · exact Or.inr (sepResidue_widen qk (qv.trans (qsep2.trans qcolon)) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qv.trans (qsep2.trans (qcolon.trans qsep1))) hres)
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ hq hsep1 hk hsep2 hcolon hsep3 hv =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qk := tCFlowJsonNode_suffix hk
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qcolon := glit_suffix hcolon
    have qsep3 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep3
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases tCFlowJsonNode_toKey hk hp with hk2 | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases sepOpt_toKey hp hsep3 with hsep3b | hres
          · rcases tFlowNode_toKey hv hp with hv2 | hres
            · exact Or.inl (TFlowSeqEntry.explicitPairJsonAdjacentValue 0 tc _ _ _ _ _ _ _ _ _ _ hq hsep1b hk2 hsep2b hcolon hsep3b hv2)
            · exact Or.inr (sepResidue_widen (qsep3.trans (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq))))) (List.suffix_refl _) hres)
          · exact Or.inr (sepResidue_widen (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq)))) qv hres)
        · exact Or.inr (sepResidue_widen (qk.trans (qsep1.trans qq)) (qv.trans (qsep3.trans qcolon)) hres)
      · exact Or.inr (sepResidue_widen (qsep1.trans qq) (qv.trans (qsep3.trans (qcolon.trans qsep2))) hres)
    · exact Or.inr (sepResidue_widen qq (qv.trans (qsep3.trans (qcolon.trans (qsep2.trans qk)))) hres)
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ hq hsep1 hk hsep2 hcolon hsep3 hv =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qk := tFlowNode_suffix hk
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qcolon := glit_suffix hcolon
    have qsep3 := sSeparate_suffix hsep3
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases tFlowNode_toKey hk hp with hk2 | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases sep_toKey hp hsep3 with hsep3b | hres
          · rcases tFlowNode_toKey hv hp with hv2 | hres
            · exact Or.inl (TFlowSeqEntry.explicitPairValue 0 tc _ _ _ _ _ _ _ _ _ _ hq hsep1b hk2 hsep2b hcolon hsep3b hv2)
            · exact Or.inr (sepResidue_widen (qsep3.trans (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq))))) (List.suffix_refl _) hres)
          · exact Or.inr (sepResidue_widen (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq)))) qv hres)
        · exact Or.inr (sepResidue_widen (qk.trans (qsep1.trans qq)) (qv.trans (qsep3.trans qcolon)) hres)
      · exact Or.inr (sepResidue_widen (qsep1.trans qq) (qv.trans (qsep3.trans (qcolon.trans qsep2))) hres)
    · exact Or.inr (sepResidue_widen qq (qv.trans (qsep3.trans (qcolon.trans (qsep2.trans qk)))) hres)
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ hq hsep1 hk hsep2 hcolon =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qk := tFlowNode_suffix hk
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qcolon := glit_suffix hcolon
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases tFlowNode_toKey hk hp with hk2 | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · exact Or.inl (TFlowSeqEntry.explicitPairEmpty 0 tc _ _ _ _ _ _ _ hq hsep1b hk2 hsep2b hcolon)
        · exact Or.inr (sepResidue_widen (qk.trans (qsep1.trans qq)) qcolon hres)
      · exact Or.inr (sepResidue_widen (qsep1.trans qq) (qcolon.trans qsep2) hres)
    · exact Or.inr (sepResidue_widen qq (qcolon.trans (qsep2.trans qk)) hres)
  | .explicitPairKeyOnly _ _ _ _ _ _ _ hq hsep hk =>
    have qq := glit_suffix hq
    have qsep := sSeparate_suffix hsep
    have qk := tFlowNode_suffix hk
    rcases sep_toKey hp hsep with hsep2 | hres
    · rcases tFlowNode_toKey hk hp with hk2 | hres
      · exact Or.inl (TFlowSeqEntry.explicitPairKeyOnly 0 tc _ _ _ _ _ hq hsep2 hk2)
      · exact Or.inr (sepResidue_widen (qsep.trans qq) (List.suffix_refl _) hres)
    · exact Or.inr (sepResidue_widen qq qk hres)
  | .explicitPairEmptyNodes _ _ _ _ _ hq hsep =>
    have qq := glit_suffix hq
    rcases sep_toKey hp hsep with hsep2 | hres
    · exact Or.inl (TFlowSeqEntry.explicitPairEmptyNodes 0 tc _ _ _ hq hsep2)
    · exact Or.inr (sepResidue_widen qq (List.suffix_refl _) hres)
  | .emptyKeyValue _ _ _ _ _ _ _ hcolon hsep hv =>
    have qcolon := glit_suffix hcolon
    have qsep := sSeparate_suffix hsep
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep with hsep2 | hres
    · rcases tFlowNode_toKey hv hp with hv2 | hres
      · exact Or.inl (TFlowSeqEntry.emptyKeyValue 0 tc _ _ _ _ _ hcolon hsep2 hv2)
      · exact Or.inr (sepResidue_widen (qsep.trans qcolon) (List.suffix_refl _) hres)
    · exact Or.inr (sepResidue_widen qcolon qv hres)
  | .emptyKeyEmpty _ _ _ _ hcolon =>
    exact Or.inl (TFlowSeqEntry.emptyKeyEmpty 0 tc _ _ hcolon)
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ hq hsep1 hcolon hsep2 hv =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qcolon := glit_suffix hcolon
    have qsep2 := sSeparate_suffix hsep2
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases sep_toKey hp hsep2 with hsep2b | hres
      · rcases tFlowNode_toKey hv hp with hv2 | hres
        · exact Or.inl (TFlowSeqEntry.explicitEmptyKeyValue 0 tc _ _ _ _ _ _ _ hq hsep1b hcolon hsep2b hv2)
        · exact Or.inr (sepResidue_widen (qsep2.trans (qcolon.trans (qsep1.trans qq))) (List.suffix_refl _) hres)
      · exact Or.inr (sepResidue_widen (qcolon.trans (qsep1.trans qq)) qv hres)
    · exact Or.inr (sepResidue_widen qq (qv.trans (qsep2.trans qcolon)) hres)
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ hq hsep hcolon =>
    have qq := glit_suffix hq
    have qcolon := glit_suffix hcolon
    rcases sep_toKey hp hsep with hsep2 | hres
    · exact Or.inl (TFlowSeqEntry.explicitEmptyKeyEmpty 0 tc _ _ _ _ hq hsep2 hcolon)
    · exact Or.inr (sepResidue_widen qq qcolon hres)
termination_by structural h

lemma tFlowMapping_toKey {ev : List Event} {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    (h : TFlowMapping n c s s' ev) (hp : KeyPair c tc) :
    TFlowMapping 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .empty _ _ _ _ _ _ hl1 hsep hl2 =>
    have ql1 := glit_suffix hl1
    have ql2 := glit_suffix hl2
    rcases sepOpt_toKey hp hsep with hsep2 | hres
    · exact Or.inl (TFlowMapping.empty 0 tc _ _ _ _ hl1 hsep2 hl2)
    · exact Or.inr (sepResidue_widen ql1 ql2 hres)
  | .nonempty _ _ _ _ _ _ _ _ hl1 hsep hent hl2 =>
    have ql1 := glit_suffix hl1
    have qsep := gopt_suffix (fun _ _ => sSeparate_suffix) hsep
    have qent := tFlowMapEntries_suffix hent
    have ql2 := glit_suffix hl2
    rcases sepOpt_toKey hp hsep with hsep2 | hres
    · rcases tFlowMapEntries_toKey hent hp.inFlow with hent2 | hres
      · exact Or.inl (TFlowMapping.nonempty 0 tc _ _ _ _ _ _ hl1 hsep2 hent2 hl2)
      · exact Or.inr (sepResidue_widen (qsep.trans ql1) ql2 hres)
    · exact Or.inr (sepResidue_widen ql1 (ql2.trans qent) hres)
termination_by structural h

lemma tFlowMapEntries_toKey {ev : List Event} {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    (h : TFlowMapEntries n c s s' ev) (hp : KeyPair c tc) :
    TFlowMapEntries 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .single _ _ _ _ _ _ hent hsep =>
    have qent := tFlowMapEntry_suffix hent
    have qsep := gopt_suffix (fun _ _ => sSeparate_suffix) hsep
    rcases tFlowMapEntry_toKey hent hp with hent2 | hres
    · rcases sepOpt_toKey hp hsep with hsep2 | hres
      · exact Or.inl (TFlowMapEntries.single 0 tc _ _ _ _ hent2 hsep2)
      · exact Or.inr (sepResidue_widen qent (List.suffix_refl _) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) qsep hres)
  | .consMore _ _ _ _ _ _ _ _ _ _ hent hsep1 hcomma hsep2 hrest =>
    have qent := tFlowMapEntry_suffix hent
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcomma := glit_suffix hcomma
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qrest := tFlowMapEntries_suffix hrest
    rcases tFlowMapEntry_toKey hent hp with hent2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases tFlowMapEntries_toKey hrest hp with hrest2 | hres
          · exact Or.inl (TFlowMapEntries.consMore 0 tc _ _ _ _ _ _ _ _ hent2 hsep1b hcomma hsep2b hrest2)
          · exact Or.inr (sepResidue_widen (qsep2.trans (qcomma.trans (qsep1.trans qent))) (List.suffix_refl _) hres)
        · exact Or.inr (sepResidue_widen (qcomma.trans (qsep1.trans qent)) qrest hres)
      · exact Or.inr (sepResidue_widen qent (qrest.trans (qsep2.trans qcomma)) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qrest.trans (qsep2.trans (qcomma.trans qsep1))) hres)
  | .consEnd _ _ _ _ _ _ _ _ hent hsep1 hcomma hsep2 =>
    have qent := tFlowMapEntry_suffix hent
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcomma := glit_suffix hcomma
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    rcases tFlowMapEntry_toKey hent hp with hent2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · exact Or.inl (TFlowMapEntries.consEnd 0 tc _ _ _ _ _ _ hent2 hsep1b hcomma hsep2b)
        · exact Or.inr (sepResidue_widen (qcomma.trans (qsep1.trans qent)) (List.suffix_refl _) hres)
      · exact Or.inr (sepResidue_widen qent (qsep2.trans qcomma) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qsep2.trans (qcomma.trans qsep1)) hres)
termination_by structural h

lemma tFlowMapEntry_toKey {ev : List Event} {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    (h : TFlowMapEntry n c s s' ev) (hp : KeyPair c tc) :
    TFlowMapEntry 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ hq hsep1 hk hsep2 hcolon hsep3 hv =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qk := tFlowNode_suffix hk
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qcolon := glit_suffix hcolon
    have qsep3 := sSeparate_suffix hsep3
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases tFlowNode_toKey hk hp with hk2 | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases sep_toKey hp hsep3 with hsep3b | hres
          · rcases tFlowNode_toKey hv hp with hv2 | hres
            · exact Or.inl (TFlowMapEntry.explicitValue 0 tc _ _ _ _ _ _ _ _ _ _ hq hsep1b hk2 hsep2b hcolon hsep3b hv2)
            · exact Or.inr (sepResidue_widen (qsep3.trans (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq))))) (List.suffix_refl _) hres)
          · exact Or.inr (sepResidue_widen (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq)))) qv hres)
        · exact Or.inr (sepResidue_widen (qk.trans (qsep1.trans qq)) (qv.trans (qsep3.trans qcolon)) hres)
      · exact Or.inr (sepResidue_widen (qsep1.trans qq) (qv.trans (qsep3.trans (qcolon.trans qsep2))) hres)
    · exact Or.inr (sepResidue_widen qq (qv.trans (qsep3.trans (qcolon.trans (qsep2.trans qk)))) hres)
  | .explicitEmpty _ _ _ _ _ _ _ _ _ hq hsep1 hk hsep2 hcolon =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qk := tFlowNode_suffix hk
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qcolon := glit_suffix hcolon
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases tFlowNode_toKey hk hp with hk2 | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · exact Or.inl (TFlowMapEntry.explicitEmpty 0 tc _ _ _ _ _ _ _ hq hsep1b hk2 hsep2b hcolon)
        · exact Or.inr (sepResidue_widen (qk.trans (qsep1.trans qq)) qcolon hres)
      · exact Or.inr (sepResidue_widen (qsep1.trans qq) (qcolon.trans qsep2) hres)
    · exact Or.inr (sepResidue_widen qq (qcolon.trans (qsep2.trans qk)) hres)
  | .explicitKeyOnly _ _ _ _ _ _ _ hq hsep hk =>
    have qq := glit_suffix hq
    have qsep := sSeparate_suffix hsep
    have qk := tFlowNode_suffix hk
    rcases sep_toKey hp hsep with hsep2 | hres
    · rcases tFlowNode_toKey hk hp with hk2 | hres
      · exact Or.inl (TFlowMapEntry.explicitKeyOnly 0 tc _ _ _ _ _ hq hsep2 hk2)
      · exact Or.inr (sepResidue_widen (qsep.trans qq) (List.suffix_refl _) hres)
    · exact Or.inr (sepResidue_widen qq qk hres)
  | .implicitValue _ _ _ _ _ _ _ _ _ _ hk hsep1 hcolon hsep2 hv =>
    have qk := tFlowNode_suffix hk
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcolon := glit_suffix hcolon
    have qsep2 := sSeparate_suffix hsep2
    have qv := tFlowNode_suffix hv
    rcases tFlowNode_toKey hk hp with hk2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sep_toKey hp hsep2 with hsep2b | hres
        · rcases tFlowNode_toKey hv hp with hv2 | hres
          · exact Or.inl (TFlowMapEntry.implicitValue 0 tc _ _ _ _ _ _ _ _ hk2 hsep1b hcolon hsep2b hv2)
          · exact Or.inr (sepResidue_widen (qsep2.trans (qcolon.trans (qsep1.trans qk))) (List.suffix_refl _) hres)
        · exact Or.inr (sepResidue_widen (qcolon.trans (qsep1.trans qk)) qv hres)
      · exact Or.inr (sepResidue_widen qk (qv.trans (qsep2.trans qcolon)) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qv.trans (qsep2.trans (qcolon.trans qsep1))) hres)
  | .implicitEmpty _ _ _ _ _ _ _ hk hsep hcolon =>
    have qk := tFlowNode_suffix hk
    have qsep := gopt_suffix (fun _ _ => sSeparate_suffix) hsep
    have qcolon := glit_suffix hcolon
    rcases tFlowNode_toKey hk hp with hk2 | hres
    · rcases sepOpt_toKey hp hsep with hsep2 | hres
      · exact Or.inl (TFlowMapEntry.implicitEmpty 0 tc _ _ _ _ _ hk2 hsep2 hcolon)
      · exact Or.inr (sepResidue_widen qk qcolon hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qcolon.trans qsep) hres)
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ hk hsep1 hcolon hsep2 hv =>
    have qk := tCFlowJsonNode_suffix hk
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcolon := glit_suffix hcolon
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qv := tFlowNode_suffix hv
    rcases tCFlowJsonNode_toKey hk hp with hk2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases tFlowNode_toKey hv hp with hv2 | hres
          · exact Or.inl (TFlowMapEntry.jsonKeyAdjacentValue 0 tc _ _ _ _ _ _ _ _ hk2 hsep1b hcolon hsep2b hv2)
          · exact Or.inr (sepResidue_widen (qsep2.trans (qcolon.trans (qsep1.trans qk))) (List.suffix_refl _) hres)
        · exact Or.inr (sepResidue_widen (qcolon.trans (qsep1.trans qk)) qv hres)
      · exact Or.inr (sepResidue_widen qk (qv.trans (qsep2.trans qcolon)) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qv.trans (qsep2.trans (qcolon.trans qsep1))) hres)
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ hq hsep1 hk hsep2 hcolon hsep3 hv =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qk := tCFlowJsonNode_suffix hk
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qcolon := glit_suffix hcolon
    have qsep3 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep3
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases tCFlowJsonNode_toKey hk hp with hk2 | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases sepOpt_toKey hp hsep3 with hsep3b | hres
          · rcases tFlowNode_toKey hv hp with hv2 | hres
            · exact Or.inl (TFlowMapEntry.explicitJsonKeyAdjacentValue 0 tc _ _ _ _ _ _ _ _ _ _ hq hsep1b hk2 hsep2b hcolon hsep3b hv2)
            · exact Or.inr (sepResidue_widen (qsep3.trans (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq))))) (List.suffix_refl _) hres)
          · exact Or.inr (sepResidue_widen (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq)))) qv hres)
        · exact Or.inr (sepResidue_widen (qk.trans (qsep1.trans qq)) (qv.trans (qsep3.trans qcolon)) hres)
      · exact Or.inr (sepResidue_widen (qsep1.trans qq) (qv.trans (qsep3.trans (qcolon.trans qsep2))) hres)
    · exact Or.inr (sepResidue_widen qq (qv.trans (qsep3.trans (qcolon.trans (qsep2.trans qk)))) hres)
  | .bareKey _ _ _ _ _ hk =>
    rcases tFlowNode_toKey hk hp with hk2 | hres
    · exact Or.inl (TFlowMapEntry.bareKey 0 tc _ _ _ hk2)
    · exact Or.inr hres
  | .emptyKeyValue _ _ _ _ _ _ _ hcolon hsep hv =>
    have qcolon := glit_suffix hcolon
    have qsep := sSeparate_suffix hsep
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep with hsep2 | hres
    · rcases tFlowNode_toKey hv hp with hv2 | hres
      · exact Or.inl (TFlowMapEntry.emptyKeyValue 0 tc _ _ _ _ _ hcolon hsep2 hv2)
      · exact Or.inr (sepResidue_widen (qsep.trans qcolon) (List.suffix_refl _) hres)
    · exact Or.inr (sepResidue_widen qcolon qv hres)
  | .emptyKeyEmpty _ _ _ _ hcolon =>
    exact Or.inl (TFlowMapEntry.emptyKeyEmpty 0 tc _ _ hcolon)
  | .explicitEmptyNodes _ _ _ _ _ hq hsep =>
    have qq := glit_suffix hq
    rcases sep_toKey hp hsep with hsep2 | hres
    · exact Or.inl (TFlowMapEntry.explicitEmptyNodes 0 tc _ _ _ hq hsep2)
    · exact Or.inr (sepResidue_widen qq (List.suffix_refl _) hres)
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ hq hsep1 hcolon hsep2 hv =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qcolon := glit_suffix hcolon
    have qsep2 := sSeparate_suffix hsep2
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases sep_toKey hp hsep2 with hsep2b | hres
      · rcases tFlowNode_toKey hv hp with hv2 | hres
        · exact Or.inl (TFlowMapEntry.explicitEmptyKeyValue 0 tc _ _ _ _ _ _ _ hq hsep1b hcolon hsep2b hv2)
        · exact Or.inr (sepResidue_widen (qsep2.trans (qcolon.trans (qsep1.trans qq))) (List.suffix_refl _) hres)
      · exact Or.inr (sepResidue_widen (qcolon.trans (qsep1.trans qq)) qv hres)
    · exact Or.inr (sepResidue_widen qq (qv.trans (qsep2.trans qcolon)) hres)
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ hq hsep hcolon =>
    have qq := glit_suffix hq
    have qcolon := glit_suffix hcolon
    rcases sep_toKey hp hsep with hsep2 | hres
    · exact Or.inl (TFlowMapEntry.explicitEmptyKeyEmpty 0 tc _ _ _ _ hq hsep2 hcolon)
    · exact Or.inr (sepResidue_widen qq qcolon hres)
termination_by structural h

end

/-- **A closed flow node re-reads as `[154]`'s JSON key with its events**, unless it crossed a line
(the T twin of `flowNode_toBlockKey`, item 637). -/
lemma tFlowNode_toBlockKey {n : Nat} {s s' : SurfPos} {ev : List Event}
    (h : TFlowNode n .flowOut s s' ev) :
    TFlowNode 0 .blockKey s s' ev ∨ SepResidue s s' :=
  tFlowNode_toKey h (Or.inl ⟨rfl, rfl⟩)

/-- The same for `[158]`'s content, what the flow walk's close holds (item 637). -/
lemma tFlowContent_toBlockKey {n : Nat} {s s' : SurfPos} {ev : List Event}
    (h : TFlowContent n .flowOut s s' ev) :
    TFlowContent 0 .blockKey s s' ev ∨ SepResidue s s' :=
  tFlowContent_toKey h (Or.inl ⟨rfl, rfl⟩)

/-- **A closed flow collection is an implicit key** (item 637): what the flow walk's close holds
(`FlowRoute`'s premise) is the key witness of `TKeyFramesOn`, with its events, unless it crossed a line. -/
lemma flowKey_of_closed {m : Nat} {sp_key sp_gram : SurfPos} {evs : List Event}
    (h : TFlowContent m .flowOut sp_key sp_gram evs) :
    (∀ sp_ind, GStar SSWhite sp_gram sp_ind → TImplicitKey sp_key sp_ind evs) ∨
      SepResidue sp_key sp_gram := by
  rcases tFlowContent_toBlockKey h with hk | hres
  · exact .inl fun sp_ind hw => .jsonKey _ _ _ _ (.content _ _ _ _ _ hk)
      (L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep hw)
  · exact .inr hres

/-- The same for a flow node, properties included (item 637). -/
lemma flowKey_of_closedNode {m : Nat} {sp_key sp_gram : SurfPos} {evs : List Event}
    (h : TFlowNode m .flowOut sp_key sp_gram evs) :
    (∀ sp_ind, GStar SSWhite sp_gram sp_ind → TImplicitKey sp_key sp_ind evs) ∨
      SepResidue sp_key sp_gram := by
  rcases tFlowNode_toBlockKey h with hk | hres
  · exact .inl fun sp_ind hw => .jsonKey _ _ _ _ hk
      (L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep hw)
  · exact .inr hres

/-- What a flow key freezes at its base `[` / `{` (item 639): the route of the entry the key opens
into the mapping level at column `k` over `ks`, as `TKeyFramesOn` holds it.  The key starts at the
bracket or at a property run before it (item 806), whose events close `ev`. -/
@[expose] def FlowKeyRoute (sp_start : SurfPos) (s_key : ScannerState) (k : Nat) (ks : List FrameLevel)
    (sp_base : SurfPos) (_ : Nat) (ev : List Event) : Prop :=
  ScannerSurfCorr s_key sp_base ∧ s_key.simpleKey.possible = true ∧ s_key.simpleKey.pos.col = k ∧
    s_key.simpleKey.pos.line = s_key.line ∧
    ∃ sp_key sp_block ev_c ev_b ev_p, ev = ev_c ++ ev_b ++ ev_p ∧ TLYamlStream sp_start sp_block ev_c ∧
      ((sp_key = sp_base ∧ ev_p = []) ∨
        ∃ sp_g, TCNsProperties 0 .blockKey sp_key sp_g ev_p ∧ SSeparate 0 .blockKey sp_g sp_base) ∧
      (∀ e, SForbiddenFree sp_base e → SForbiddenFree sp_key e) ∧
      ∀ sp_e ev_e, TBlockMapEntry k sp_key sp_e ev_e →
        TResumeFrames (TFreeStream sp_start sp_key) (FrameLevel.map k :: ks) sp_e (ev_c ++ ev_b ++ ev_e)

/-- **The flow key's close is the key's state** (item 639): behind the base `]` / `}` of a collection
whose open froze its entry's route, with the saved key restored at column `k`, the closed collection
is `[193]`'s JSON key with its events, unless it crossed a line (`SepResidue` on its span). -/
lemma keyFrames_of_flowClosed {sp_start : SurfPos} {s_key s' : ScannerState} {k : Nat} {ks : List FrameLevel}
    (hC : FlowClosedR (FlowKeyRoute sp_start s_key k ks) sp_start s')
    (h_poss : s'.simpleKey.possible = true) (h_col : s'.simpleKey.pos.col = k) :
    TKeyFramesOn false ks sp_start s' ∨
      ∃ sp_base sp_tok, ScannerSurfCorr s_key sp_base ∧ ScannerSurfCorr s' sp_tok ∧
        SepResidue sp_base sp_tok := by
  obtain ⟨sp_base, sp_tok, sp_blockT, ev_c, ev_o, evs, m, hS, h_route, h_cnt, hct, h_gate, -, h_nodir, -, hb, h_fb, -⟩ := hC
  obtain ⟨h_cs, -, -, -, sp_key, sp_blk, evc, evb, evp, he, h_str, h_head, h_ff, h_ent⟩ := h_route
  rcases tFlowContent_toBlockKey h_cnt with hk | h_res
  · refine .inl ⟨sp_blk, sp_tok, sp_key, sp_tok, k, evc, evb, evp ++ evs,
      ⟨h_str, by rw [hS.events, ← List.append_assoc, he]; simp⟩, hct, fun sp_ind hw => ?_, .nil _,
      fun _ => h_gate, h_ent, fun e h => h_ff e (h_fb e h), h_poss, h_col, h_nodir, hb.base, hb.mono, nofun⟩
    rcases h_head with ⟨rfl, rfl⟩ | ⟨sp_g, hp, hsep⟩
    · exact .jsonKey _ _ _ _ (.content _ _ _ _ _ hk)
        (L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep hw)
    · exact .jsonKey _ _ _ _ (.propsContent 0 .blockKey _ _ _ _ _ _ hp hsep nofun hk)
        (L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep hw)
  · exact .inr ⟨sp_base, sp_tok, h_cs, hct, h_res⟩

/-- Two cursors of one input, the later on no later scanner line, have no line break between them
(item 644). -/
lemma not_breakBetween_of_line {s₁ s₂ : ScannerState} {a b : SurfPos}
    (h₁ : ScannerSurfCorr s₁ a) (h₂ : ScannerSurfCorr s₂ b)
    (h_in : s₂.input = s₁.input) (h_line : s₂.line ≤ s₁.line) :
    ¬ L4YAML.Proofs.SurfaceSpan.BreakBetween a b := by
  rintro ⟨mid, hspan, hb⟩
  obtain ⟨pre, hpre, -⟩ := h₁.input_prefix
  have hsp : a.chars = mid ++ b.chars := hspan
  have hl₁ := h₁.line_col pre hpre
  have hl₂ := h₂.line_col (pre ++ mid) (by rw [h_in, hpre, hsp, List.append_assoc])
  have hlt := lineBreaks_lt_of_break pre mid hb (fun h => hl₁.2.2.2.2.1 ⟨h.1, by
    rw [hsp]
    cases mid with
    | nil => obtain ⟨_, hm, _⟩ := hb; cases hm
    | cons x xs => simpa using h.2⟩)
  have e₁ := hl₁.2.2.2.1
  have e₂ := hl₂.2.2.2.1
  omega

/-- **The flow key's close on its open's line is the key's state** (item 644): the scanner's line at
the base `[` / `{` and behind its `]` / `}` agree and a character follows, so no residue is left. -/
lemma keyFrames_of_flowClosed_line {sp_start : SurfPos} {s_key s' : ScannerState} {k : Nat}
    {ks : List FrameLevel} {c : Char}
    (hC : FlowClosedR (FlowKeyRoute sp_start s_key k ks) sp_start s')
    (h_poss : s'.simpleKey.possible = true) (h_col : s'.simpleKey.pos.col = k)
    (h_in : s'.input = s_key.input) (h_line : s'.line ≤ s_key.line) (h_peek : s'.peek? = some c) :
    TKeyFramesOn false ks sp_start s' := by
  rcases keyFrames_of_flowClosed hC h_poss h_col with h | ⟨sp_base, sp_tok, h₁, h₂, hbr | hend⟩
  · exact h
  · exact absurd hbr (not_breakBetween_of_line h₁ h₂ h_in h_line)
  · obtain ⟨rest, rfl⟩ := peek_some_sp h₂ h_peek
    cases hend

/-- Of two cursors of one input, the later one's rest is a suffix of the earlier one's (item 648). -/
lemma corr_suffix_of_offset_le {s₁ s₂ : ScannerState} {a b : SurfPos}
    (h₁ : ScannerSurfCorr s₁ a) (h₂ : ScannerSurfCorr s₂ b)
    (h_in : s₂.input = s₁.input) (h_off : s₁.offset ≤ s₂.offset) :
    ∃ mid, a.chars = mid ++ b.chars := by
  obtain ⟨p₁, e₁, z₁⟩ := h₁.input_prefix
  obtain ⟨p₂, e₂, z₂⟩ := h₂.input_prefix
  rw [h_in, e₁] at e₂
  rcases List.append_eq_append_iff.mp e₂ with ⟨t, rfl, ht⟩ | ⟨t, rfl, ht⟩
  · exact ⟨t, ht⟩
  · have ht0 : t = [] := by
      cases t with
      | nil => rfl
      | cons x xs =>
        have := listByteSize_pos_of_ne_nil (l := x :: xs) (by simp)
        rw [listByteSize_append] at z₁
        omega
    subst ht0
    exact ⟨[], by simpa using ht.symm⟩

/-- A flow indicator pushes the live key, pops the stack into the live key, or keeps the stack. -/
lemma dispatchFlowIndicators_keyStack {sp s' : ScannerState} {c : Char} (hpk : sp.peek? = some c)
    (hok : scanNextToken_dispatchFlowIndicators sp c = .ok (some s')) :
    s'.simpleKeyStack = sp.simpleKeyStack.push sp.simpleKey ∨
      (s'.simpleKeyStack = sp.simpleKeyStack.pop ∧ s'.simpleKey = sp.simpleKeyStack.back?.getD {}) ∨
      s'.simpleKeyStack = sp.simpleKeyStack := by
  unfold scanNextToken_dispatchFlowIndicators at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  repeat (any_goals (split at hok))
  all_goals (try contradiction)
  all_goals (try (simp only [Except.ok.injEq, Option.some.injEq] at hok; subst hok))
  all_goals first
    | (have hc : (c == '[') = true := by assumption
       have hc' : c = '[' := by simpa using hc
       subst hc'
       exact .inl (L4YAML.Proofs.ColFloor.scanFlowSequenceStart_fields hpk).1)
    | (have hc : (c == '{') = true := by assumption
       have hc' : c = '{' := by simpa using hc
       subst hc'
       exact .inl (L4YAML.Proofs.ColFloor.scanFlowMappingStart_fields hpk).1)
    | (have hc : (c == ']') = true := by assumption
       exact .inr (.inl ⟨(L4YAML.Proofs.ColFloor.scanFlowSequenceEnd_fields sp).1,
         L4YAML.Proofs.ScannerCorrectness.scanFlowSequenceEnd_simpleKey_restored sp⟩))
    | (have hc : (c == '}') = true := by assumption
       exact .inr (.inl ⟨(L4YAML.Proofs.ColFloor.scanFlowMappingEnd_fields sp).1,
         L4YAML.Proofs.ScannerCorrectness.scanFlowMappingEnd_simpleKey_restored sp⟩))
    | (have hc : (c == ',') = true := by assumption
       exact .inr (.inr (L4YAML.Proofs.ScannerCorrectness.scanFlowEntry_preserves_simpleKeyStack _ _
         (by assumption))))
    | simp_all

/-- One scanner step pushes the preprocessed live key, pops the stack into the live key, or keeps
the stack (item 648). -/
lemma scanNextToken_keyStack {sc s' : ScannerState} (h : scanNextToken sc = .ok (some s')) :
    ∃ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) ∧
      (s'.simpleKeyStack = sc.simpleKeyStack.push s_prep.simpleKey ∨
        (s'.simpleKeyStack = sc.simpleKeyStack.pop ∧ s'.simpleKey = sc.simpleKeyStack.back?.getD {}) ∨
        s'.simpleKeyStack = sc.simpleKeyStack) := by
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  rename_i s2 c h_pre
  have hst := L4YAML.Proofs.ScannerCorrectness.preprocess_preserves_simpleKeyStack sc s2 c h_pre
  refine ⟨s2, c, h_pre, ?_⟩
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    exact .inr (.inr ((L4YAML.Proofs.ScannerCorrectness.dispatchStructural_preserves_simpleKeyStack s2 c _
      (by assumption)).trans hst))
  · split at h <;> (try (simp at h; done))
    split at h <;> (try (simp at h; done))
    have hk3 : (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2).simpleKeyStack
          = sc.simpleKeyStack := by
      split <;> exact hst
    have hs3 : (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2).simpleKey
          = s2.simpleKey := by
      split <;> rfl
    have hp3 : (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2).peek? = some c := by
      have hpk := preprocess_some_peek h_pre
      split <;> exact hpk
    split at h <;> (try (simp at h; done))
    split at h
    · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
      rcases dispatchFlowIndicators_keyStack hp3 (by assumption) with e | ⟨e, e'⟩ | e
      · exact .inl (by rw [e, hk3, hs3])
      · exact .inr (.inl ⟨by rw [e, hk3], by rw [e', hk3]⟩)
      · exact .inr (.inr (e.trans hk3))
    · split at h <;> (try (simp at h; done))
      split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact .inr (.inr ((L4YAML.Proofs.ScannerCorrectness.dispatchBlockIndicators_preserves_simpleKeyStack
          _ c _ (by assumption)).trans hk3))
      · split at h <;> (try (simp at h; done))
        split at h <;> (try (simp at h; done))
        simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact .inr (.inr ((L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_simpleKeyStack
          _ c _ (by assumption)).trans hk3))

/-- A scanner step keeps the input string (the bound's seed is the correspondence's). -/
lemma scanNextToken_input {sc s' : ScannerState} {sp : SurfPos} (hcorr : ScannerSurfCorr sc sp)
    (h : scanNextToken sc = .ok (some s')) : s'.input = sc.input :=
  (L4YAML.Proofs.ScannerBound.scanNextToken_preserves_bound sc s' h (corr_offset_le hcorr) hcorr.end_eq
    (corr_isValid hcorr)).2.2.1

/-- The flow key's saved key: the bottom of the simple-key stack, on the open's input (item 648). -/
@[expose] def FlowKeyBase (s_key sc : ScannerState) : Prop :=
  sc.input = s_key.input ∧ sc.simpleKeyStack[0]? = some s_key.simpleKey

/-- **The base `[` / `{` stacks the key it was dispatched on** (item 648). -/
lemma flowKeyBase_open {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hSD : SDepth0 sp_start sc) (hB : ScanBundle sc)
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    FlowKeyBase s_prep s' := by
  obtain ⟨_, _, _, _, sp_scan, -, -, -, -, h_corr, -⟩ := hSD
  have hz : sc.simpleKeyStack.size = 0 := hB.lkt.2.2.trans h0
  have hz' : s'.simpleKeyStack.size = s'.flowLevel := (hB.step h_ok).lkt.2.2
  refine ⟨(scanNextToken_input h_corr h_ok).trans (L4YAML.Proofs.TabIndentBridge.preprocess_input h_pre).symm, ?_⟩
  obtain ⟨s_prep', c', h_pre', hk⟩ := scanNextToken_keyStack h_ok
  obtain ⟨rfl, rfl⟩ : s_prep' = s_prep ∧ c' = c := by
    have h := h_pre'.symm.trans h_pre
    simpa using h
  have he : sc.simpleKeyStack = #[] := Array.eq_empty_of_size_eq_zero hz
  rcases hk with e | ⟨e, -⟩ | e
  · rw [e, he]; rfl
  · rw [e, he] at hz'; simp at hz'; omega
  · rw [e, he] at hz'; simp at hz'; omega

/-- **The stack's bottom rides the fold inside the collection; the base close restores it**
(item 648): behind the base `]` / `}` the live key is the one the base open stacked. -/
lemma flowKeyBase_step {R : SurfPos → Nat → List Event → Prop} {sp_start : SurfPos}
    {s_key sc s' : ScannerState}
    (h_ok : scanNextToken sc = .ok (some s')) (h1 : 1 ≤ sc.flowLevel)
    (hF : FlowInvR R sp_start sc) (hK : FlowKeyBase s_key sc) :
    (1 ≤ s'.flowLevel → FlowKeyBase s_key s') ∧
      (s'.flowLevel = 0 → s'.input = s_key.input ∧ s'.simpleKey = s_key.simpleKey) := by
  obtain ⟨_, _, _, _, sp_scan, _, _, _, _, _, -, -, -, h_corr, -, -, b, -⟩ := hF
  have hz : sc.simpleKeyStack.size = sc.flowLevel := b.lkt.2.2
  have hz' : s'.simpleKeyStack.size = s'.flowLevel := (b.step h_ok).lkt.2.2
  have h_in : s'.input = s_key.input := (scanNextToken_input h_corr h_ok).trans hK.1
  have h_bot := hK.2
  obtain ⟨s_prep, c, -, hk⟩ := scanNextToken_keyStack h_ok
  rcases hk with e | ⟨e, e'⟩ | e
  · refine ⟨fun _ => ⟨h_in, ?_⟩, fun h => ?_⟩
    · rw [e, Array.getElem?_push_lt (by omega)]
      rw [← h_bot]; exact (Array.getElem?_eq_getElem (by omega)).symm
    · rw [e] at hz'; simp at hz'; omega
  · refine ⟨fun h => ⟨h_in, ?_⟩, fun h => ⟨h_in, ?_⟩⟩
    · rw [e] at hz' ⊢
      simp only [Array.size_pop] at hz'
      rw [Array.getElem?_pop]; split
      · exact h_bot
      · omega
    · rw [e] at hz'
      simp only [Array.size_pop] at hz'
      have h1' : sc.simpleKeyStack.size = 1 := by omega
      rw [e', Array.back?_eq_getElem?, h1', h_bot]; rfl
  · refine ⟨fun _ => ⟨h_in, by rw [e]; exact h_bot⟩, fun h => ?_⟩
    rw [e] at hz'; omega

/-- **The flow key's close, read at its `:`** (item 648): the scanner confirms a saved key only on the
cursor's line, the line count stands between the base bracket and the `:`, and the restored key is
the one the base open stacked — so the close is the key's state, with no crossed-line side. -/
lemma keyFrames_of_flowClosed_colon {sp_start : SurfPos} {s_key s' s_prep s'' : ScannerState} {k : Nat}
    {ks : List FrameLevel}
    (hC : FlowClosedR (FlowKeyRoute sp_start s_key k ks) sp_start s')
    (h0 : s'.flowLevel = 0)
    (h_in : s'.input = s_key.input) (h_key : s'.simpleKey = s_key.simpleKey)
    (h_pre : scanNextToken_preprocess s' = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s'' ':')
    (h_nek : KeyKept s_prep)
    (h_behind : s_prep.simpleKey.pos.offset ≠ s_prep.offset) :
    TKeyFramesOn false ks sp_start s' := by
  have hC' := hC
  obtain ⟨sp_base, sp_tok, -, -, -, -, -, -, ⟨-, h_poss, h_col, h_sline, -⟩, -, hct, -⟩ := hC'
  obtain ⟨sp_prep, hcp⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s' sp_tok hct s_prep ':' h_pre
  have h_inp : s_prep.input = s'.input := L4YAML.Proofs.TabIndentBridge.preprocess_input h_pre
  obtain ⟨mid, hmid⟩ := corr_suffix_of_offset_le hct hcp h_inp
    (L4YAML.Proofs.ScannerCorrectness.preprocess_offset_ge _ _ _ h_pre)
  have h_inh : s_prep.simpleKey = s'.simpleKey :=
    (L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape h_pre).resolve_left
      (fun h => h_behind (by rw [h.2]; rfl))
  have h_kline : s_prep.simpleKey.pos.line = s_prep.line :=
    colon_key_line h_c
      (by unfold ScannerState.inFlow
          rw [preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl)
      (by rw [h_inh, h_key]; exact h_poss) h_nek
  have h_le : s'.line ≤ s_prep.line := by
    obtain ⟨pre, hpre, -⟩ := hct.input_prefix
    have e₁ := (hct.line_col pre hpre).2.2.2.1
    have e₂ := (hcp.line_col (pre ++ mid) (by rw [h_inp, hpre, hmid, List.append_assoc])).2.2.2.1
    have := lineBreaks_le_append pre mid
    omega
  obtain ⟨rest, hrest⟩ := peek_some_sp hcp (preprocess_some_peek h_pre)
  obtain ⟨c, hc⟩ : ∃ c, s'.peek? = some c := by
    rw [peek_eq_head_of_corr hct, hmid, hrest]
    cases mid <;> simp
  exact keyFrames_of_flowClosed_line hC (by rw [h_key]; exact h_poss) (by rw [h_key]; exact h_col) h_in
    (by rw [← h_sline, ← h_key, ← h_inh, h_kline]; exact h_le) hc

/-- The flow key between its base brackets (item 649): the fold's invariant over the key's frozen
route, and the key the base open stacked. -/
@[expose] def FlowKeyInv (sp_start : SurfPos) (s_key : ScannerState) (k : Nat) (ks : List FrameLevel)
    (sc : ScannerState) : Prop :=
  FlowInvR (FlowKeyRoute sp_start s_key k ks) sp_start sc ∧ FlowKeyBase s_key sc

/-- **One step of the flow key's fold** (item 649): `flow_fold_step` and `flowKeyBase_step` together;
behind the base close a confirmed `:` leaves the key's state, a key saved at the `:` itself, or a `?`
pending on another line. -/
lemma flowKey_fold_step {sp_start : SurfPos} {s_key sc s' : ScannerState} {k : Nat} {ks : List FrameLevel}
    (h_ok : scanNextToken sc = .ok (some s')) (h1 : 1 ≤ sc.flowLevel)
    (hF : FlowKeyInv sp_start s_key k ks sc) :
    (1 ≤ s'.flowLevel → FlowKeyInv sp_start s_key k ks s') ∧
      (s'.flowLevel = 0 → ∀ s_prep s'' : ScannerState,
        scanNextToken_preprocess s' = .ok (some (s_prep, ':')) → IndicatorStep s_prep s'' ':' →
        TKeyFramesOn false ks sp_start s' ∨ s_prep.simpleKey.pos.offset = s_prep.offset ∨
          ∃ l, s_prep.explicitKeyLine = some l ∧ l ≠ s_prep.line ∧ s_prep.simpleKey.pos.line = l) := by
  have hA := flow_fold_step sp_start sc s' h_ok h1 hF.1
  have hB := flowKeyBase_step h_ok h1 hF.1 hF.2
  refine ⟨fun h => ⟨hA.1 h, hB.1 h⟩, fun h s_prep _ h_pre h_c => ?_⟩
  by_cases h_behind : s_prep.simpleKey.pos.offset = s_prep.offset
  · exact Or.inr (Or.inl h_behind)
  by_cases h_ek : ∃ l, s_prep.explicitKeyLine = some l ∧ l ≠ s_prep.line ∧ s_prep.simpleKey.pos.line = l
  · exact Or.inr (Or.inr h_ek)
  · exact Or.inl (keyFrames_of_flowClosed_colon (hA.2 h) h (hB.2 h).1 (hB.2 h).2 h_pre h_c
      (fun l hl => Classical.byContradiction fun hn => h_ek ⟨l, hl, fun h => hn (.inl h),
        Classical.byContradiction fun h => hn (.inr ⟨h_behind, h⟩)⟩) h_behind)

/-- **A base `[` / `{` at a key's position freezes its entry's route** (item 639, the flow twin of
`keyContentOn_of_entry`): the open leaves `FlowInvR` over `FlowKeyRoute`, off the S side and the
bundle at depth 0; the other side is the directive flag held. -/
lemma flowKeyOpen_of_entry {sp_start sp_block sp_prep : SurfPos}
    {sc s_prep s' : ScannerState} {c : Char} {k : Nat} {ev_c ev : List Event} {ks : List FrameLevel}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (hSD : SDepth0 sp_start sc) (hB : ScanBundle sc)
    (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_kp : s_prep.simpleKey.possible = true) (h_kc : s_prep.simpleKey.pos.col = k)
    (h_kl : s_prep.simpleKey.pos.line = s_prep.line)
    (h_ent : ∀ sp_e ev_e, TBlockMapEntry k sp_prep sp_e ev_e →
      TResumeFrames (TFreeStream sp_start sp_prep) (FrameLevel.map k :: ks) sp_e (ev_c ++ ev ++ ev_e)) :
    FlowInvR (FlowKeyRoute sp_start s_prep k ks) sp_start s' ∨ sc.directivesPresent = true := by
  obtain ⟨bS, sp_gram, sp_blockS, sp_flow, sp_scan, h_stream, h_flow, h_pending, hdS, h_corr, h_stack⟩ := hSD
  cases bS with
  | true => exact .inr (hdS rfl)
  | false =>
  refine .inl (flow_open_step sp_start sc s' h_ok h0 h1 fun s_prep' c' h_pre' => ?_)
  obtain ⟨rfl, rfl⟩ : s_prep' = s_prep ∧ c' = c := by
    have h := h_pre'.symm.trans h_pre
    simpa using h
  exact ⟨sp_gram, sp_blockS, sp_blockS, sp_flow, sp_scan, sp_block, ev_c, ev, 0, h_stream, h_stack,
    tflowStackK_of_depth0 h0 h_flow, h_pending, h_corr, hB, hS.stream, (preprocess_goOut h_pre).trans hS.events,
    fun _ sb hsb => by
      obtain rfl := ScannerSurfCorr_unique hsb hcorr_prep
      exact ⟨⟨hsb, h_kp, h_kc, h_kl, _, sp_block, ev_c, ev, [], by simp, hS.stream, .inl ⟨rfl, rfl⟩,
        fun _ h => h, h_ent⟩, Nat.zero_le _⟩⟩

end FlowKeyT

/-- A quoted scalar's dispatch keeps whether a simple key is possible: it only stamps the key's end
line (item 633). -/
lemma dispatchContent_quoted_possible {sc s' : ScannerState} {c : Char} (hc : c = '"' ∨ c = '\'')
    (hok : scanNextToken_dispatchContent sc c = .ok s') :
    s'.simpleKey.possible = sc.simpleKey.possible := by
  unfold scanNextToken_dispatchContent at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  rcases hc with rfl | rfl
  · split at hok
    · rename_i h_eq; exact absurd h_eq (by decide)
    · split at hok
      · rename_i h_eq; exact absurd h_eq (by decide)
      · split at hok
        · rename_i h_eq; exact absurd h_eq (by decide)
        · split at hok
          · rename_i h_eq; exact absurd h_eq (by decide)
          · split at hok
            · split at hok
              · simp at hok
              · rename_i s_dq hdq
                have h := Except.ok.inj hok; subst h
                have h_sk := L4YAML.Proofs.ScannerCorrectness.scanDoubleQuoted_preserves_simpleKey sc s_dq hdq
                split <;> simp_all
            · rename_i h_neq; exact absurd rfl h_neq
  · split at hok
    · rename_i h_eq; exact absurd h_eq (by decide)
    · split at hok
      · rename_i h_eq; exact absurd h_eq (by decide)
      · split at hok
        · rename_i h_eq; exact absurd h_eq (by decide)
        · split at hok
          · rename_i h_eq; exact absurd h_eq (by decide)
          · split at hok
            · rename_i h_eq; exact absurd h_eq (by decide)
            · split at hok
              · split at hok
                · simp at hok
                · rename_i s_sq hsq
                  have h := Except.ok.inj hok; subst h
                  have h_sk := L4YAML.Proofs.ScannerCorrectness.scanSingleQuoted_preserves_simpleKey sc s_sq hsq
                  split <;> simp_all
              · rename_i h_neq; exact absurd rfl h_neq

/-- **A one-line plain or quoted scalar reads as a key's content** (items 633, 635): `[154]`'s content at
`.blockKey` and `[193]`'s key over it, the trailing white run, the comment gate and the saved key kept. -/
lemma keyScalar_of_dispatch {s_ad s' : ScannerState} {c : Char} {sp_prep : SurfPos}
    (hcorr_ad : ScannerSurfCorr s_ad sp_prep) (hpeek : s_ad.peek? = some c)
    (h_noflow : s_ad.inFlow = false)
    (h_plain : c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!' ∧ c ≠ '|' ∧ c ≠ '>')
    (h_not_doc : s_ad.col = 0 → atDocumentBoundary s_ad = false)
    (h_dispatch : scanNextToken_dispatchContent s_ad c = .ok s')
    (h_ln : s'.line = s_ad.line) :
    ∃ sp_gram sp_a, TFlowContent 0 .blockKey sp_prep sp_gram [] ∧
      (∀ sp_ind, GStar SSWhite sp_gram sp_ind → TImplicitKey sp_prep sp_ind []) ∧
      GStar SSWhite sp_gram sp_a ∧
      (sp_gram = sp_a → s'.col ≠ 0 →
        ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk s' ∧ s'.peek? = some '#')) ∧
      ScannerSurfCorr s' sp_a ∧ s'.simpleKey.possible = s_ad.simpleKey.possible ∧
      s'.simpleKey.pos = s_ad.simpleKey.pos := by
  obtain ⟨h_amp, h_star, h_bang, h_pipe, h_gt⟩ := h_plain
  have h_col' : s'.peekBack? = some c → (c = '"' ∨ c = '\'') → s'.col ≠ 0 →
      ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk s' ∧ s'.peek? = some '#') := fun hpb hq hcol hh =>
    L4YAML.Proofs.PreprocessProduction.CommentOk_false_of_peekBack hcol hpb
      (by rcases hq with rfl | rfl <;> decide) hh.1
  show ∃ sp_gram sp_a, TFlowContent 0 .blockKey sp_prep sp_gram [] ∧
      (∀ sp_ind, GStar SSWhite sp_gram sp_ind → TImplicitKey sp_prep sp_ind []) ∧
      GStar SSWhite sp_gram sp_a ∧
      (sp_gram = sp_a → s'.col ≠ 0 →
        ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk s' ∧ s'.peek? = some '#')) ∧
      ScannerSurfCorr s' sp_a ∧ s'.simpleKey.possible = s_ad.simpleKey.possible ∧
      s'.simpleKey.pos = s_ad.simpleKey.pos
  by_cases h_dq : c = '"'
  · subst h_dq
    obtain ⟨h_pp, h_cond⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_doubleQuoted_key_prod _ sp_prep
      hcorr_ad hpeek h_dispatch
    obtain ⟨sp_a, h_q, h_pb, hcorr'⟩ := h_cond h_ln
    exact ⟨sp_a, sp_a, .doubleQ _ _ _ _ h_q, fun sp_ind hw => .jsonKey _ _ _ _ (.content _ _ _ _ _ (.doubleQ _ _ _ _ h_q))
        (L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep hw), .nil _,
      fun _ => h_col' h_pb (.inl rfl), hcorr', dispatchContent_quoted_possible (.inl rfl) h_dispatch, h_pp⟩
  · by_cases h_sq : c = '\''
    · subst h_sq
      obtain ⟨h_pp, h_cond⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_singleQuoted_key_prod _ sp_prep
        hcorr_ad hpeek h_dispatch
      obtain ⟨sp_a, h_q, h_pb, hcorr'⟩ := h_cond h_ln
      exact ⟨sp_a, sp_a, .singleQ _ _ _ _ h_q, fun sp_ind hw => .jsonKey _ _ _ _ (.content _ _ _ _ _ (.singleQ _ _ _ _ h_q))
          (L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep hw), .nil _,
        fun _ => h_col' h_pb (.inr rfl), hcorr', dispatchContent_quoted_possible (.inr rfl) h_dispatch, h_pp⟩
    · obtain ⟨h_sk_pres, h_cond⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_plainScalar_key_prod _ sp_prep
        hcorr_ad hpeek h_noflow h_amp h_star h_bang h_pipe h_gt h_dq h_sq h_not_doc h_dispatch
      obtain ⟨sp_gram, sp_a, h_ol, h_tws, h_hash, hcorr'⟩ := h_cond h_ln
      exact ⟨sp_gram, sp_a, .plain _ _ _ _ h_ol, fun sp_ind hw => .yamlKey _ _ _ h_ol
          (L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep hw), h_tws,
        fun h _ hh => h_hash h hh.2, hcorr', by rw [h_sk_pres], by rw [h_sk_pres]⟩

/-- **A plain or quoted scalar is the key's state over its entry's route** (items 631, 633, 902): a one-line
plain or quoted scalar or alias (`[104]`, its event the key's) at column `k` parks as `[193]`'s key; the saved key is the preprocess's, at the scalar's column.  The
route is the one of the entry the key opens, into the mapping level at `k` over `ks`. -/
lemma keyContentOn_of_entry {sp_start sp_block sp_prep : SurfPos}
    {sc s_prep s' : ScannerState} {c : Char} {k : Nat} {ev_c ev : List Event} {ks : List FrameLevel}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_poss : s_prep.simpleKey.possible = true) (h_pcol : s_prep.simpleKey.pos.col = s_prep.col)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c)
    (h_plain : c ≠ '|' ∧ c ≠ '>')
    (h_line : s'.line = s_prep.line)
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (hk : sp_prep.col = k)
    (h_ent : ∀ sp_e ev_e, TBlockMapEntry k sp_prep sp_e ev_e →
      TResumeFrames (TFreeStream sp_start sp_prep) (FrameLevel.map k :: ks) sp_e (ev_c ++ ev ++ ev_e))
    (h_link : ∀ e, ForbiddenFree.DocFree s' e → SForbiddenFree sp_prep e) :
    TKeyFramesOn (c == '&' || c == '!') ks sp_start s' ∧ s'.simpleKey.pos.col = k := by
  obtain ⟨h_dp, h_not_doc, h_dispatch⟩ := h_c
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s_ad
      at h_not_doc h_dispatch
  replace h_ad := h_ad.symm
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_depth : s_ad.flowLevel = 0 := by rw [h_ad]; split <;> exact h_fl
  have h_noflow : s_ad.inFlow = false := by unfold ScannerState.inFlow; rw [h_depth]; rfl
  have hcorr_ad : ScannerSurfCorr s_ad sp_prep := by
    rw [h_ad]; exact corr_of_allowDirectives_update hcorr_prep
  have hpeek : s_ad.peek? = some c := by
    rw [h_ad]
    have := preprocess_some_peek h_pre
    split <;> exact this
  have h_nd : s_ad.allowDirectives = false := by
    rw [h_ad]; exact allowDirectives_update_false _
  have h_sk_ad : s_ad.simpleKey = s_prep.simpleKey ∧ s_ad.line = s_prep.line ∧ s_ad.col = s_prep.col ∧
      s_ad.tokens = s_prep.tokens ∧ s_ad.indents = s_prep.indents := by
    rw [h_ad]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h_ln : s'.line = s_ad.line := by rw [h_line, h_sk_ad.2.1]
  by_cases h_pr : c = '&' ∨ c = '!'
  · have h_b : (c == '&' || c == '!') = true := by rcases h_pr with rfl | rfl <;> rfl
    have h_sk' : s'.simpleKey = s_ad.simpleKey := by
      rcases h_pr with rfl | rfl
      · exact (L4YAML.Proofs.StreamAccum.dispatchContent_anchor_simpleKey h_dispatch).1
      · exact (L4YAML.Proofs.StreamAccum.dispatchContent_tag_simpleKey h_dispatch).1
    have h_ska' : s'.simpleKeyAllowed = false := by
      rcases h_pr with rfl | rfl
      · exact (L4YAML.Proofs.StreamAccum.dispatchContent_anchor_simpleKey h_dispatch).2
      · exact (L4YAML.Proofs.StreamAccum.dispatchContent_tag_simpleKey h_dispatch).2
    have h_nic' : s'.needIndentCheck = false := by
      have h_p : s_prep.needIndentCheck = false :=
        L4YAML.Proofs.StreamAccum.preprocess_nic_false_of_noflow _ _ _ h_pre
          (by unfold ScannerState.inFlow; rw [h_fl]; rfl)
      have h_a : s_ad.needIndentCheck = false := by rw [h_ad]; split <;> exact h_p
      rcases h_pr with rfl | rfl
      · exact (L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_anchor_line_nic hpeek h_dispatch).2.trans h_a
      · exact (L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_tag_line_nic hpeek h_dispatch).2.trans h_a
    obtain ⟨sp_a, arm⟩ := contentArm_of_dispatch s_ad sp_prep c hcorr_ad hpeek h_not_doc (fun h => by omega) h_dispatch
    have hcorr' : ScannerSurfCorr s' sp_a := by cases arm <;> assumption
    obtain ⟨ev_n, hpt, hdisj⟩ := accum_step_content_trace_out arm hcorr_ad hpeek h_depth h_dispatch
    have hP : TCNsProperties 0 .blockKey sp_prep sp_a ev_n ∧ L4YAML.Proofs.StreamAccum.NextIsSep s' ∧
        PropsShape s' sp_prep sp_a ev_n := by
      rcases hdisj with ⟨-, -, -, -, -, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨hca, ha, hnx⟩ | ⟨hct, ht, hnx⟩ | ⟨h, -⟩
      · rcases h_pr with rfl | rfl <;> simp at h
      · rcases h_pr with rfl | rfl <;> simp at h
      · rcases h_pr with rfl | rfl <;> simp at h
      · exact ⟨by simpa using TCNsProperties.anchorFirst sp_prep sp_a sp_a ev_n [] ha (TOpt.none _), hnx,
          .inl ⟨ha, anchorLast_of_anchor (hca ▸ h_dispatch)⟩⟩
      · exact ⟨by simpa using TCNsProperties.tagFirst sp_prep sp_a sp_a ev_n [] ht (TOpt.none _), hnx,
          .inr (.inl ⟨ht, tagLast_of_tag (hct ▸ h_dispatch)⟩)⟩
      · rcases h_pr with rfl | rfl <;> simp at h
    obtain ⟨h_props, h_next, h_shape⟩ := hP
    rw [h_b]
    refine ⟨⟨sp_block, sp_a, sp_prep, sp_a, k, ev_c, ev, ev_n, ⟨hS.stream, ?_⟩, hcorr',
      fun sp_ind hw => .jsonKey _ _ _ _ (.propsEmpty 0 .blockKey _ _ _ h_props)
        (L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep hw),
      .nil _, fun _ _ => h_next.gate, by simpa using h_ent, h_link,
      by rw [h_sk', h_sk_ad.1]; exact h_poss,
      by rw [h_sk', h_sk_ad.1, h_pcol, ← hcorr_prep.col_eq]; exact hk,
      (L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd,
      L4YAML.Proofs.IndentStackBase.dispatchContent_base h_dispatch
        ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq h_sk_ad.2.2.2.2),
      L4YAML.Proofs.IndentStackMono.dispatchContent_mono h_dispatch
        ((L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).of_indents_eq h_sk_ad.2.2.2.2),
      fun _ => ⟨h_props, rfl, h_next, h_nic', h_ska', propLast_of_prop h_dispatch h_pr, h_shape⟩⟩,
      by rw [h_sk', h_sk_ad.1, h_pcol, ← hcorr_prep.col_eq]; exact hk⟩
    rw [hpt.goOut_at [], show s_ad.tokens = s_prep.tokens from h_sk_ad.2.2.2.1, preprocess_goOut h_pre, hS.events]
    simp
  have h_b : (c == '&' || c == '!') = false := by
    have h1 : c ≠ '&' := fun h => h_pr (.inl h)
    have h2 : c ≠ '!' := fun h => h_pr (.inr h)
    simp [h1, h2]
  rw [h_b]
  have h_amp : c ≠ '&' := fun h => h_pr (.inl h)
  have h_bang : c ≠ '!' := fun h => h_pr (.inr h)
  by_cases h_star : c = '*'
  · subst h_star
    have h_sk' := (L4YAML.Proofs.StreamAccum.dispatchContent_alias_simpleKey h_dispatch).1
    obtain ⟨-, -, ⟨c_b, h_pb, h_nw⟩, -⟩ :=
      L4YAML.Proofs.StreamAccum.dispatchContent_aliasNode_prod _ sp_prep hcorr_ad hpeek h_dispatch
    obtain ⟨sp_a, arm⟩ := contentArm_of_dispatch s_ad sp_prep '*' hcorr_ad hpeek h_not_doc (fun h => by omega) h_dispatch
    have hcorr' : ScannerSurfCorr s' sp_a := by cases arm <;> assumption
    obtain ⟨ev_n, hpt, hdisj⟩ := accum_step_content_trace_out arm hcorr_ad hpeek h_depth h_dispatch
    have h_alias : TCNsAliasNode sp_prep sp_a ev_n := by
      rcases hdisj with ⟨-, -, -, -, -, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · simp at h
      · simp at h
      · simp at h
      · simp at h
      · simp at h
      · exact h
    refine ⟨⟨sp_block, sp_a, sp_prep, sp_a, k, ev_c, ev, ev_n, ⟨hS.stream, ?_⟩, hcorr',
      fun sp_ind hw => .jsonKey _ _ _ _ (.alias 0 .blockKey _ _ _ h_alias)
        (L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep hw),
      .nil _, fun _ hcol hh => L4YAML.Proofs.PreprocessProduction.CommentOk_false_of_peekBack hcol h_pb h_nw hh.1,
      by simpa using h_ent, h_link,
      by rw [h_sk', h_sk_ad.1]; exact h_poss,
      by rw [h_sk', h_sk_ad.1, h_pcol, ← hcorr_prep.col_eq]; exact hk,
      (L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd,
      L4YAML.Proofs.IndentStackBase.dispatchContent_base h_dispatch
        ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq h_sk_ad.2.2.2.2),
      L4YAML.Proofs.IndentStackMono.dispatchContent_mono h_dispatch
        ((L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).of_indents_eq h_sk_ad.2.2.2.2), nofun⟩,
      by rw [h_sk', h_sk_ad.1, h_pcol, ← hcorr_prep.col_eq]; exact hk⟩
    rw [hpt.goOut_at [], show s_ad.tokens = s_prep.tokens from h_sk_ad.2.2.2.1, preprocess_goOut h_pre, hS.events]
    simp
  obtain ⟨h_pipe, h_gt⟩ := h_plain
  obtain ⟨sp_gram, sp_a, -, h_keyT, h_tws, h_cmt, hcorr', h_poss', h_pos'⟩ :=
    keyScalar_of_dispatch hcorr_ad hpeek h_noflow ⟨h_amp, h_star, h_bang, h_pipe, h_gt⟩ h_not_doc h_dispatch h_ln
  obtain ⟨sp_a', arm⟩ := contentArm_of_dispatch s_ad sp_prep c hcorr_ad hpeek h_not_doc (fun h => by omega) h_dispatch
  obtain ⟨ev_n, hpt, hdisj⟩ := accum_step_content_trace_out arm hcorr_ad hpeek h_depth h_dispatch
  have hev : ev_n = [] := by
    rcases hdisj with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact h
    · exact h
    · exact absurd h h_amp
    · exact absurd h h_bang
    · exact absurd h h_star
  subst hev
  refine ⟨⟨sp_block, sp_a, sp_prep, sp_gram, k, ev_c, ev, [], ⟨hS.stream, ?_⟩, hcorr',
    h_keyT, h_tws, h_cmt, by simpa using h_ent, h_link,
    by rw [h_poss', h_sk_ad.1]; exact h_poss,
    by rw [h_pos', h_sk_ad.1, h_pcol, ← hcorr_prep.col_eq]; exact hk,
    (L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd,
    L4YAML.Proofs.IndentStackBase.dispatchContent_base h_dispatch
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq h_sk_ad.2.2.2.2),
    L4YAML.Proofs.IndentStackMono.dispatchContent_mono h_dispatch
      ((L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).of_indents_eq h_sk_ad.2.2.2.2), nofun⟩,
    by rw [h_pos', h_sk_ad.1, h_pcol, ← hcorr_prep.col_eq]; exact hk⟩
  rw [hpt.goOut_at [], show s_ad.tokens = s_prep.tokens from h_sk_ad.2.2.2.1, preprocess_goOut h_pre, hS.events]
  simp

/-- **The scalar behind a key's property run** (item 635): off the key's state behind `[96]`'s
properties (`&x a: b`, `!t a: b`), a one-line plain or quoted scalar on the run's line, across
whites, is `[161]`'s node with content as `[193]`'s JSON key; the saved key and its entry's route
are the run's.  The rest: the scalar on a later line, or right behind the run. -/
lemma keyContentOn_of_props {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    {ks : List FrameLevel}
    (hK : TKeyFramesOn true ks sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c)
    (h_plain : c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!' ∧ c ≠ '|' ∧ c ≠ '>')
    (h_line : s'.line = s_prep.line)
    (h_back : ∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e) :
    (TKeyFramesOn false ks sp_start s' ∧ s'.simpleKey.pos.col = sc.simpleKey.pos.col ∧
        levelsOf s' = levelsOf sc) ∨
      (∃ sp_scan sp_mid sp_prep, ScannerSurfCorr sc sp_scan ∧ SSLComments sp_scan sp_mid ∧ sp_mid.col = 0 ∧
        GStar SSWhite sp_mid sp_prep ∧ ScannerSurfCorr s_prep sp_prep) ∨
      ∃ sp_scan, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_scan := by
  obtain ⟨sp_block, sp_scan, sp_key, sp_gram, k, ev_c, ev_b, ev_k, hS, h_corr,
    -, -, -, h_ent, h_link, h_poss, h_kcol, h_nd0, h_base, h_mono, h_pr⟩ := hK
  obtain ⟨h_props, rfl, h_next, h_nic, h_ska⟩ := h_pr rfl
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_gram h_corr s_prep c h_pre
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', -⟩ :=
    preprocess_some_ssl_comments_landing sc _ s_prep c h_corr h_pre (GStar.nil _)
      (fun _ _ => h_next.gate)
  obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
  obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [preprocess_some_peek h_pre]; simp)
  rcases h_disj with ⟨h_ssl, h_col, -⟩ | ⟨rfl, -, -, h_stk, h_keep⟩
  · exact .inr (.inl ⟨_, _, _, h_corr, h_ssl, h_col, h_ws, hcorr_prep⟩)
  by_cases h_eq : sp_mid = sp_prep
  · subst h_eq; exact .inr (.inr ⟨_, h_corr, hcorr_prep⟩)
  have h_sep : SSeparate 0 .blockKey sp_mid sp_prep :=
    L4YAML.Proofs.PreprocessProduction.GStar_SSWhite_to_SSeparateInLine _ _ h_ws (fun h => absurd h h_eq)
  obtain ⟨h_sk_p, h_tk_p, -, -⟩ := h_keep h_nic h_ska.1
  refine .inl ?_
  obtain ⟨h_dp, h_not_doc, h_dispatch⟩ := h_c
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s_ad
      at h_not_doc h_dispatch
  replace h_ad := h_ad.symm
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_depth : s_ad.flowLevel = 0 := by rw [h_ad]; split <;> exact h_fl
  have h_noflow : s_ad.inFlow = false := by unfold ScannerState.inFlow; rw [h_depth]; rfl
  have hcorr_ad : ScannerSurfCorr s_ad sp_prep := by
    rw [h_ad]; exact corr_of_allowDirectives_update hcorr_prep
  have hpeek : s_ad.peek? = some c := by
    rw [h_ad]
    have := preprocess_some_peek h_pre
    split <;> exact this
  have h_nd : s_ad.allowDirectives = false := by
    rw [h_ad]; exact allowDirectives_update_false _
  have h_sk_ad : s_ad.simpleKey = s_prep.simpleKey ∧ s_ad.line = s_prep.line ∧ s_ad.col = s_prep.col ∧
      s_ad.tokens = s_prep.tokens ∧ s_ad.indents = s_prep.indents := by
    rw [h_ad]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h_ln : s'.line = s_ad.line := by rw [h_line, h_sk_ad.2.1]
  obtain ⟨h_amp, h_star, h_bang, h_pipe, h_gt⟩ := h_plain
  obtain ⟨sp_g, sp_a, h_content, -, h_tws, h_cmt, hcorr', h_poss', h_pos'⟩ :=
    keyScalar_of_dispatch hcorr_ad hpeek h_noflow ⟨h_amp, h_star, h_bang, h_pipe, h_gt⟩ h_not_doc h_dispatch h_ln
  obtain ⟨sp_a', arm⟩ := contentArm_of_dispatch s_ad sp_prep c hcorr_ad hpeek h_not_doc (fun h => by omega) h_dispatch
  obtain ⟨ev_n, hpt, hdisj⟩ := accum_step_content_trace_out arm hcorr_ad hpeek h_depth h_dispatch
  have hev : ev_n = [] := by
    rcases hdisj with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact h
    · exact h
    · exact absurd h h_amp
    · exact absurd h h_bang
    · exact absurd h h_star
  subst hev
  refine ⟨⟨sp_block, sp_a, sp_key, sp_g, k, ev_c, ev_b, ev_k ++ [], ⟨hS.stream, ?_⟩, hcorr',
    fun sp_ind hw => .jsonKey _ _ _ _ (.propsContent 0 .blockKey _ _ _ _ _ _ h_props h_sep nofun h_content)
      (L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep hw),
    h_tws, h_cmt, h_ent, fun e h => h_link e (h_back e h),
    by rw [h_poss', h_sk_ad.1, h_sk_p]; exact h_poss,
    by rw [h_pos', h_sk_ad.1, h_sk_p]; exact h_kcol,
    (L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd,
    L4YAML.Proofs.IndentStackBase.dispatchContent_base h_dispatch
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq h_sk_ad.2.2.2.2),
    L4YAML.Proofs.IndentStackMono.dispatchContent_mono h_dispatch
      ((L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).of_indents_eq h_sk_ad.2.2.2.2), nofun⟩,
    by rw [h_pos', h_sk_ad.1, h_sk_p], by
      rw [levelsOf_dispatchContent h_dispatch]
      exact (levelsOf_congr h_sk_ad.2.2.2.2 fun _ => by rw [h_sk_ad.2.2.2.1]).trans
        (levelsOf_congr (h_stk h_nic) fun _ => L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk h_pre)⟩
  rw [hpt.goOut_at [], show s_ad.tokens = s_prep.tokens from h_sk_ad.2.2.2.1, preprocess_goOut h_pre, hS.events]
  simp

/-- **The second property of a key's run** (item 839; the key's twin of `props_step_props`): off the
key's state behind one property, the other kind on the run's line, across whites, is `[96]`'s
two-property arm; the saved key and its entry's route are the run's.  The rest: the property on a
later line, right behind the run, or the run full or of the property's kind. -/
lemma keyProps_of_props {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    {ks : List FrameLevel}
    (hK : TKeyFramesOn true ks sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (hc : c = '&' ∨ c = '!')
    (h_back : ∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e) :
    (TKeyFramesOn true ks sp_start s' ∧ s'.simpleKey.pos.col = sc.simpleKey.pos.col ∧
        levelsOf s' = levelsOf sc) ∨
      (∃ sp_scan sp_mid sp_prep, ScannerSurfCorr sc sp_scan ∧ SSLComments sp_scan sp_mid ∧ sp_mid.col = 0 ∧
        GStar SSWhite sp_mid sp_prep ∧ ScannerSurfCorr s_prep sp_prep) ∨
      (∃ sp_scan, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_scan) ∨
      PropFull sc ∨ (c = '&' ∧ AnchorLast sc) ∨ (c = '!' ∧ TagLast sc) := by
  obtain ⟨sp_block, sp_scan, sp_key, sp_gram, k, ev_c, ev_b, ev_k, hS, h_corr,
    -, -, -, h_ent, h_link, h_poss, h_kcol, h_nd0, h_base, h_mono, h_pr⟩ := hK
  obtain ⟨h_props, rfl, h_next, h_nic, h_ska, h_pl, h_shape⟩ := h_pr rfl
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_gram h_corr s_prep c h_pre
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', -⟩ :=
    preprocess_some_ssl_comments_landing sc _ s_prep c h_corr h_pre (GStar.nil _)
      (fun _ _ => h_next.gate)
  obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
  obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [preprocess_some_peek h_pre]; simp)
  rcases h_disj with ⟨h_ssl, h_col, -⟩ | ⟨rfl, -, -, h_stk, h_keep⟩
  · exact .inr (.inl ⟨_, _, _, h_corr, h_ssl, h_col, h_ws, hcorr_prep⟩)
  by_cases h_eq : sp_mid = sp_prep
  · subst h_eq; exact .inr (.inr (.inl ⟨_, h_corr, hcorr_prep⟩))
  have h_sep : SSeparate 0 .blockKey sp_mid sp_prep :=
    L4YAML.Proofs.PreprocessProduction.GStar_SSWhite_to_SSeparateInLine _ _ h_ws (fun h => absurd h h_eq)
  obtain ⟨h_sk_p, h_tk_p, -, -⟩ := h_keep h_nic h_ska
  have h_one : (c = '!' ∧ TCNsAnchorProperty sp_key sp_mid ev_k) ∨ (c = '&' ∧ TCNsTagProperty sp_key sp_mid ev_k) ∨
      PropFull sc ∨ (c = '&' ∧ AnchorLast sc) ∨ (c = '!' ∧ TagLast sc) := by
    rcases h_shape with ⟨ha, hal⟩ | ⟨ht, htl⟩ | hf
    · exact hc.elim (fun h => .inr (.inr (.inr (.inl ⟨h, hal⟩)))) (fun h => .inl ⟨h, ha⟩)
    · exact hc.elim (fun h => .inr (.inl ⟨h, ht⟩)) (fun h => .inr (.inr (.inr (.inr ⟨h, htl⟩))))
    · exact .inr (.inr (.inl hf))
  have h_one : ((c = '!' ∧ TCNsAnchorProperty sp_key sp_mid ev_k) ∨ (c = '&' ∧ TCNsTagProperty sp_key sp_mid ev_k)) ∨
      PropFull sc ∨ (c = '&' ∧ AnchorLast sc) ∨ (c = '!' ∧ TagLast sc) := by
    rcases h_one with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h
  rcases h_one with h_one | h_res
  rotate_left
  · exact .inr (.inr (.inr h_res))
  refine .inl ?_
  obtain ⟨h_dp, h_not_doc, h_dispatch⟩ := h_c
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s_ad
      at h_not_doc h_dispatch
  replace h_ad := h_ad.symm
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_depth : s_ad.flowLevel = 0 := by rw [h_ad]; split <;> exact h_fl
  have hcorr_ad : ScannerSurfCorr s_ad sp_prep := by
    rw [h_ad]; exact corr_of_allowDirectives_update hcorr_prep
  have hpeek : s_ad.peek? = some c := by
    rw [h_ad]
    have := preprocess_some_peek h_pre
    split <;> exact this
  have h_nd : s_ad.allowDirectives = false := by
    rw [h_ad]; exact allowDirectives_update_false _
  have h_sk_ad : s_ad.simpleKey = s_prep.simpleKey ∧ s_ad.line = s_prep.line ∧ s_ad.col = s_prep.col ∧
      s_ad.tokens = s_prep.tokens ∧ s_ad.indents = s_prep.indents := by
    rw [h_ad]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h_sk' : s'.simpleKey = s_ad.simpleKey := by
    rcases hc with rfl | rfl
    · exact (L4YAML.Proofs.StreamAccum.dispatchContent_anchor_simpleKey h_dispatch).1
    · exact (L4YAML.Proofs.StreamAccum.dispatchContent_tag_simpleKey h_dispatch).1
  have h_ska' : s'.simpleKeyAllowed = false := by
    rcases hc with rfl | rfl
    · exact (L4YAML.Proofs.StreamAccum.dispatchContent_anchor_simpleKey h_dispatch).2
    · exact (L4YAML.Proofs.StreamAccum.dispatchContent_tag_simpleKey h_dispatch).2
  have h_nic' : s'.needIndentCheck = false := by
    have h_p : s_prep.needIndentCheck = false :=
      L4YAML.Proofs.StreamAccum.preprocess_nic_false_of_noflow _ _ _ h_pre
        (by unfold ScannerState.inFlow; rw [h_fl]; rfl)
    have h_a : s_ad.needIndentCheck = false := by rw [h_ad]; split <;> exact h_p
    rcases hc with rfl | rfl
    · exact (L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_anchor_line_nic hpeek h_dispatch).2.trans h_a
    · exact (L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_tag_line_nic hpeek h_dispatch).2.trans h_a
  obtain ⟨sp_a, arm⟩ := contentArm_of_dispatch s_ad sp_prep c hcorr_ad hpeek h_not_doc (fun h => by omega) h_dispatch
  have hcorr' : ScannerSurfCorr s' sp_a := by cases arm <;> assumption
  obtain ⟨ev_n, hpt, hdisj⟩ := accum_step_content_trace_out arm hcorr_ad hpeek h_depth h_dispatch
  have hP : TCNsProperties 0 .blockKey sp_key sp_a (ev_k ++ ev_n) ∧ L4YAML.Proofs.StreamAccum.NextIsSep s' := by
    rcases hdisj with ⟨-, -, -, -, -, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨hca, ha, hnx⟩ | ⟨hct, ht, hnx⟩ | ⟨h, -⟩
    · rcases hc with rfl | rfl <;> simp at h
    · rcases hc with rfl | rfl <;> simp at h
    · rcases hc with rfl | rfl <;> simp at h
    · rcases h_one with ⟨h, -⟩ | ⟨-, htag⟩
      · rw [hca] at h; exact absurd h (by decide)
      · exact ⟨by
          simpa using TCNsProperties.tagFirst sp_key sp_mid sp_a ev_k ([] ++ ev_n) htag
            (TOpt.some _ _ _ (TSeq.mk sp_mid sp_prep sp_a [] ev_n ⟨h_sep, rfl⟩ ha)), hnx⟩
    · rcases h_one with ⟨-, hanc⟩ | ⟨h, -⟩
      · exact ⟨by
          simpa using TCNsProperties.anchorFirst sp_key sp_mid sp_a ev_k ([] ++ ev_n) hanc
            (TOpt.some _ _ _ (TSeq.mk sp_mid sp_prep sp_a [] ev_n ⟨h_sep, rfl⟩ ht)), hnx⟩
      · rw [hct] at h; exact absurd h (by decide)
    · rcases hc with rfl | rfl <;> simp at h
  obtain ⟨h_props', h_next'⟩ := hP
  refine ⟨⟨sp_block, sp_a, sp_key, sp_a, k, ev_c, ev_b, ev_k ++ ev_n, ⟨hS.stream, ?_⟩, hcorr',
    fun sp_ind hw => .jsonKey _ _ _ _ (.propsEmpty 0 .blockKey _ _ _ h_props')
      (L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep hw),
    .nil _, fun _ _ => h_next'.gate, h_ent, fun e h => h_link e (h_back e h),
    by rw [h_sk', h_sk_ad.1, h_sk_p]; exact h_poss,
    by rw [h_sk', h_sk_ad.1, h_sk_p]; exact h_kcol,
    (L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_dispatch).trans h_nd,
    L4YAML.Proofs.IndentStackBase.dispatchContent_base h_dispatch
      ((L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).of_indents_eq h_sk_ad.2.2.2.2),
    L4YAML.Proofs.IndentStackMono.dispatchContent_mono h_dispatch
      ((L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).of_indents_eq h_sk_ad.2.2.2.2),
    fun _ => ⟨h_props', rfl, h_next', h_nic', h_ska', propLast_of_prop h_dispatch hc,
      .inr (.inr (propFull_of_prop h_pl h_pre (h_stk h_nic) h_sk_ad.2.2.2.1 h_dispatch hc))⟩⟩,
    by rw [h_sk', h_sk_ad.1, h_sk_p], by
      rw [levelsOf_dispatchContent h_dispatch]
      exact (levelsOf_congr h_sk_ad.2.2.2.2 fun _ => by rw [h_sk_ad.2.2.2.1]).trans
        (levelsOf_congr (h_stk h_nic) fun _ => L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk h_pre)⟩
  rw [hpt.goOut_at [], show s_ad.tokens = s_prep.tokens from h_sk_ad.2.2.2.1, preprocess_goOut h_pre, hS.events]
  simp

/-- A landing outside flow that keeps the flag saved its key at the cursor: the key's line is the
cursor's (item 649). -/
lemma preprocess_saved_key_line_post {sc s_prep : ScannerState} {c : Char}
    (h_a : s_prep.simpleKeyAllowed = true) (h_noflow : s_prep.inFlow = false)
    (h : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    s_prep.simpleKey.pos.line = s_prep.line := by
  obtain ⟨s_u, s_skip, _, h_save, _⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have h_fl : s_u.inFlow = false := by
    rw [← L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_inFlow s_u,
      ← L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_inFlow, ← h_save]; exact h_noflow
  have h_al : s_u.simpleKeyAllowed = true := by
    cases h_s : s_u.simpleKeyAllowed with
    | true => rfl
    | false =>
      rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
        L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_id_of_not_allowed h_s, h_s] at h_a
      exact absurd h_a (by simp)
  rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
    L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
    L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  unfold saveSimpleKey
  rw [ite_eq_right (by simp [h_fl]), ite_eq_left h_al]
  rfl

lemma preprocess_saved_key_line {sc s_prep : ScannerState} {c : Char}
    (h_a : sc.simpleKeyAllowed = true) (h_noflow : s_prep.inFlow = false)
    (h : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    s_prep.simpleKey.pos.line = s_prep.line :=
  preprocess_saved_key_line_post (L4YAML.Proofs.StreamAccum.preprocess_simpleKeyAllowed_mono h_a h) h_noflow h

/-- What a key at a preprocess landing holds off the frames (item 642), before its content is read: the
stream, the cursor, the saved key at it, and its entry's route into the mapping level at its column
over `ks`.  The scalar key (`keyContentOn_of_keyEntry`) and the flow key (`flowKeyOpen_of_keyEntry`)
both start here. -/
@[expose] def KeyEntry (sp_start : SurfPos) (sc s_prep : ScannerState) (ks : List FrameLevel) : Prop :=
  ∃ sp_block sp_prep ev_c ev, TSLYamlStream sp_start sc sp_block ev_c ev [] ∧
    ScannerSurfCorr s_prep sp_prep ∧ s_prep.simpleKey.possible = true ∧
    s_prep.simpleKey.pos.col = s_prep.col ∧ s_prep.simpleKey.pos.line = s_prep.line ∧
    (∀ sp_e ev_e, TBlockMapEntry s_prep.col sp_prep sp_e ev_e →
      TResumeFrames (TFreeStream sp_start sp_prep) (FrameLevel.map s_prep.col :: ks) sp_e (ev_c ++ ev ++ ev_e)) ∧
    ∀ e, ForbiddenFree.DocFree sc e → SForbiddenFree sp_prep e

lemma keyEntry_of_entry {sp_start sp_block sp_prep sp_scan : SurfPos} {sc s_prep : ScannerState} {k : Nat}
    {c : Char} {ev_c ev : List Event} {ks : List FrameLevel}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep) (hk : s_prep.col = k)
    (h_poss : s_prep.simpleKey.possible = true) (h_pcol : s_prep.simpleKey.pos.col = s_prep.col)
    (h_pline : s_prep.simpleKey.pos.line = s_prep.line)
    (h_ent : ∀ sp_e ev_e, TBlockMapEntry k sp_prep sp_e ev_e →
      TResumeFrames (TDocStream sp_start sc) (FrameLevel.map k :: ks) sp_e (ev_c ++ ev ++ ev_e))
    (h_corr : ScannerSurfCorr sc sp_scan) (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hnb : s_prep.col = 0 → atDocumentBoundary s_prep = false) :
    KeyEntry sp_start sc s_prep ks := by
  subst hk
  exact ⟨_, _, _, _, hS, hcorr_prep, h_poss, h_pcol, h_pline,
    fun _ _ he => (h_ent _ _ he).imp (fun _ _ y hf => y (docFree_of_landing h_corr h_pre hcorr_prep hf)),
    fun _ h => ForbiddenFree.DocFree.at_landing h_corr h_pre hcorr_prep
      (fun ⟨a, b⟩ => by simp [hnb a] at b) h⟩

/-- **A key at a landing** (item 622): at a line's indentation the entry's route is
`TResumeFrames.mapOpen` over the landing's route for `[187]`'s entries at that column. -/
lemma keyEntry_of_landing {sp_start sp_block sp_mid sp_prep sp_scan : SurfPos}
    {sc s_prep : ScannerState} {k : Nat} {c : Char} {ev_c ev : List Event} {ks : List FrameLevel}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_poss : s_prep.simpleKey.possible = true) (h_pcol : s_prep.simpleKey.pos.col = s_prep.col)
    (h_pline : s_prep.simpleKey.pos.line = s_prep.line)
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_col : sp_mid.col = 0) (h_ind : SIndent k sp_mid sp_prep)
    (h_map : ∀ sp_m ev_n, TBlockMapEntries k sp_mid sp_m ev_n →
      TResumeFrames (TDocStream sp_start sc) ks sp_m (ev_c ++ ev ++ ev_n))
    (h_corr : ScannerSurfCorr sc sp_scan) (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hnb : s_prep.col = 0 → atDocumentBoundary s_prep = false) :
    KeyEntry sp_start sc s_prep ks :=
  keyEntry_of_entry hS hcorr_prep
    (by have := L4YAML.Proofs.StreamAccum.SIndent_col h_ind; have := hcorr_prep.col_eq; omega) h_poss h_pcol h_pline
    (fun _ _ he => TResumeFrames.mapOpen (fun sp_end ev' h => h_map _ _ h) h_ind he) h_corr h_pre hnb

/-- **The scalar key off a key's entry** (item 642): `keyContentOn_of_entry` at the entry's column. -/
lemma keyContentOn_of_keyEntry {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    {ks : List FrameLevel}
    (hE : KeyEntry sp_start sc s_prep ks) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c)
    (h_plain : c ≠ '|' ∧ c ≠ '>')
    (h_line : s'.line = s_prep.line)
    (h_back : ∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e) :
    TKeyFramesOn (c == '&' || c == '!') ks sp_start s' ∧ s'.simpleKey.pos.col = s_prep.col := by
  obtain ⟨_, _, _, _, hS, hcp, h_poss, h_pcol, -, h_ent, h_lk⟩ := hE
  exact keyContentOn_of_entry hS h0 h_base h_mono h_poss h_pcol h_pre h_c h_plain h_line hcp hcp.col_eq h_ent
    (fun e h => h_lk e (h_back e h))

/-- **The flow key's open off a key's entry** (item 642): the base `[` / `{` freezes the entry's route
with the open's own state as its base (`FlowKeyRoute`); the entry is owed only at a bracket. -/
lemma flowKeyOpen_of_keyEntry {sp_start sp_block : SurfPos}
    {sc s_prep s' : ScannerState} {c : Char} {ev_c ev : List Event} {ks : List FrameLevel}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (hSD : SDepth0 sp_start sc) (hB : ScanBundle sc)
    (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hE : (c = '[' ∨ c = '{') → KeyEntry sp_start sc s_prep ks) :
    FlowKeyInv sp_start s_prep s_prep.col ks s' ∨ sc.directivesPresent = true := by
  have hKB := flowKeyBase_open hSD hB h_ok h0 h1 h_pre
  obtain ⟨bS, sp_gram, sp_blockS, sp_flow, sp_scan, h_stream, h_flow, h_pending, hdS, h_corr, h_stack⟩ := hSD
  cases bS with
  | true => exact .inr (hdS rfl)
  | false =>
  refine .inl ⟨flow_open_step sp_start sc s' h_ok h0 h1 fun s_prep' c' h_pre' => ?_, hKB⟩
  obtain ⟨rfl, rfl⟩ : s_prep' = s_prep ∧ c' = c := by
    have h := h_pre'.symm.trans h_pre
    simpa using h
  exact ⟨sp_gram, sp_blockS, sp_blockS, sp_flow, sp_scan, sp_block, ev_c, ev, 0, h_stream, h_stack,
    tflowStackK_of_depth0 h0 h_flow, h_pending, h_corr, hB, hS.stream, (preprocess_goOut h_pre).trans hS.events,
    fun h_c sb hsb => by
      obtain ⟨_, sp_prep, ev_c', ev', hS', hcp, h_kp, h_kc, h_kl, h_ent, -⟩ := hE h_c
      obtain rfl := ScannerSurfCorr_unique hsb hcp
      have he : ev_c ++ ev = ev_c' ++ ev' := (Prod.mk.inj (hS.events.symm.trans hS'.events)).1
      exact ⟨⟨hsb, h_kp, h_kc, h_kl, _, _, ev_c', ev', [], by simp [he], hS'.stream, .inl ⟨rfl, rfl⟩,
        fun _ h => h, h_ent⟩, Nat.zero_le _⟩⟩

/-- **The base `[` / `{` behind a key's property run** (item 806, the flow twin of
`keyContentOn_of_props`): off the key's state behind `[96]`'s properties (`&x [a]: b`), a base open
on the run's line, across whites, freezes the run's entry's route with the run as the key's head;
the saved key is the run's.  The rest: the open on a later line, right behind the run, or the key
saved on another line. -/
lemma flowKeyOpen_of_props {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    {ks : List FrameLevel}
    (hK : TKeyFramesOn true ks sp_start sc) (hSD : SDepth0 sp_start sc) (hB : ScanBundle sc)
    (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    (FlowKeyInv sp_start s_prep sc.simpleKey.pos.col ks s' ∧ levelsOf s_prep = levelsOf sc) ∨
      sc.directivesPresent = true ∨
      (∃ sp_scan sp_mid sp_prep, ScannerSurfCorr sc sp_scan ∧ SSLComments sp_scan sp_mid ∧ sp_mid.col = 0 ∧
        GStar SSWhite sp_mid sp_prep ∧ ScannerSurfCorr s_prep sp_prep) ∨
      (∃ sp_scan, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_scan) ∨
      sc.simpleKey.pos.line ≠ s_prep.line := by
  obtain ⟨sp_block, sp_scan, sp_key, sp_gram, k, ev_c, ev_b, ev_k, hS, h_corr,
    -, -, -, h_ent, h_link, h_poss, h_kcol, -, -, -, h_pr⟩ := hK
  subst h_kcol
  obtain ⟨h_props, rfl, h_next, h_nic, h_ska⟩ := h_pr rfl
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_gram h_corr s_prep c h_pre
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', -⟩ :=
    preprocess_some_ssl_comments_landing sc _ s_prep c h_corr h_pre (GStar.nil _)
      (fun _ _ => h_next.gate)
  obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
  obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [preprocess_some_peek h_pre]; simp)
  rcases h_disj with ⟨h_ssl, h_col, -⟩ | ⟨rfl, -, -, h_stk, h_keep⟩
  · exact .inr (.inr (.inl ⟨_, _, _, h_corr, h_ssl, h_col, h_ws, hcorr_prep⟩))
  by_cases h_eq : sp_mid = sp_prep
  · subst h_eq; exact .inr (.inr (.inr (.inl ⟨_, h_corr, hcorr_prep⟩)))
  have h_sep : SSeparate 0 .blockKey sp_mid sp_prep :=
    L4YAML.Proofs.PreprocessProduction.GStar_SSWhite_to_SSeparateInLine _ _ h_ws (fun h => absurd h h_eq)
  obtain ⟨h_sk_p, -, -, -⟩ := h_keep h_nic h_ska.1
  by_cases h_ln : sc.simpleKey.pos.line ≠ s_prep.line
  · exact .inr (.inr (.inr (.inr h_ln)))
  have h_ln : sc.simpleKey.pos.line = s_prep.line := Classical.not_not.mp h_ln
  have hKB := flowKeyBase_open hSD hB h_ok h0 h1 h_pre
  obtain ⟨bS, sp_gramS, sp_blockS, sp_flow, sp_scanS, h_stream, h_flow, h_pending, hdS, h_corrS, h_stack⟩ := hSD
  cases bS with
  | true => exact .inr (.inl (hdS rfl))
  | false =>
  refine .inl ⟨⟨flow_open_step sp_start sc s' h_ok h0 h1 fun s_prep' c' h_pre' => ?_, hKB⟩,
    levelsOf_congr (h_stk h_nic) fun _ => L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk h_pre⟩
  obtain ⟨rfl, rfl⟩ : s_prep' = s_prep ∧ c' = c := by
    have h := h_pre'.symm.trans h_pre
    simpa using h
  exact ⟨sp_gramS, sp_blockS, sp_blockS, sp_flow, sp_scanS, sp_block, ev_c, ev_b ++ ev_k, 0, h_stream, h_stack,
    tflowStackK_of_depth0 h0 h_flow, h_pending, h_corrS, hB, hS.stream, (preprocess_goOut h_pre).trans hS.events,
    fun _ sb hsb => by
      obtain rfl := ScannerSurfCorr_unique hsb hcorr_prep
      exact ⟨⟨hsb, by rw [h_sk_p]; exact h_poss, by rw [h_sk_p], by rw [h_sk_p]; exact h_ln,
        sp_key, sp_block, ev_c, ev_b, ev_k, by simp, hS.stream, .inr ⟨_, h_props, h_sep⟩,
        fun e hf => h_link e (docFree_of_landing h_corr h_pre hsb hf), h_ent⟩, Nat.zero_le _⟩⟩

/-- A white run's characters, column and bytes: one byte a character. -/
lemma whites_bytes {a b : SurfPos} (h : GStar SSWhite a b) :
    ∃ ws : List Char, a.chars = ws ++ b.chars ∧ b.col = a.col + ws.length ∧ listByteSize ws = ws.length := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons s₁ s₂ s₃ h1 _ ih =>
    obtain ⟨ws, hw, hc, hb⟩ := ih
    cases h1 with
    | space rest col =>
      exact ⟨' ' :: ws, by simp only at hw; simp [hw], by simp only at hc; simp [hc]; omega,
        by simp only [listByteSize, hb, List.length_cons]; have : (' ' : Char).utf8Size = 1 := by decide
           omega⟩
    | tab rest col =>
      exact ⟨'\t' :: ws, by simp only at hw; simp [hw], by simp only at hc; simp [hc]; omega,
        by simp only [listByteSize, hb, List.length_cons]; have : ('\t' : Char).utf8Size = 1 := by decide
           omega⟩

/-- **A tab between the park's cursor and the landing** (item 685): a fact of the two states. -/
@[expose] def RunTab (sc s_prep : ScannerState) : Prop :=
  ∃ pre ws rest, sc.input.toList = pre ++ ws ++ rest ∧ listByteSize pre = sc.offset ∧
    listByteSize (pre ++ ws) = s_prep.offset ∧ '\t' ∈ ws

/-- A white run with a tab in it, between two cursors of one input, is `RunTab`. -/
lemma runTab_of_tab {sc s_prep : ScannerState} {a b : SurfPos}
    (h₁ : ScannerSurfCorr sc a) (h₂ : ScannerSurfCorr s_prep b) (h_in : s_prep.input = sc.input)
    (h : ∃ sa sb, GStar SSWhite a sa ∧ SSWhite sa sb ∧ sa.chars.head? = some '\t' ∧ GStar SSWhite sb b) :
    RunTab sc s_prep := by
  obtain ⟨sa, sb, hw1, hs, hh, hw2⟩ := h
  obtain ⟨w1, hw1c, -, -⟩ := whites_bytes hw1
  obtain ⟨w2, hw2c, -, -⟩ := whites_bytes hw2
  obtain ⟨pre, hpre, hb⟩ := h₁.input_prefix
  obtain ⟨pre', hpre', hb'⟩ := h₂.input_prefix
  have hsa : sa.chars = '\t' :: sb.chars := by
    cases hs with
    | space rest col => simp at hh
    | tab rest col => rfl
  have hp : pre' = pre ++ (w1 ++ '\t' :: w2) := by
    apply List.append_cancel_right (bs := b.chars)
    rw [← hpre', h_in, hpre, hw1c, hsa, hw2c]; simp
  exact ⟨pre, w1 ++ '\t' :: w2, b.chars, by rw [← hp, ← h_in]; exact hpre', hb, by rw [← hp]; exact hb',
    by simp⟩

/-- Across `[79]` off a line start the scanner's line grows. -/
lemma line_lt_of_crossed {sc s_prep : ScannerState} {c : Char} {a m b : SurfPos}
    (h₁ : ScannerSurfCorr sc a) (h₂ : ScannerSurfCorr s_prep b) (h_in : s_prep.input = sc.input)
    (h_pk : s_prep.peek? = some c) (h_ssl : SSLComments a m) (h_ws : GStar SSWhite m b) :
    sc.line < s_prep.line ∨ sc.col = 0 := by
  have h_suf := L4YAML.Proofs.SurfaceSpan.gstar_suffix
    (fun _ _ => L4YAML.Proofs.SurfaceSpan.sswhite_suffix) h_ws
  rcases L4YAML.Proofs.SurfaceSpan.sslComments_inline_or_breakOrEnd h_ssl with ⟨-, hz⟩ | hb
  · exact .inr (by rw [← h₁.col_eq]; exact hz)
  · rcases L4YAML.Proofs.SurfaceSpan.breakOrEnd_extend_right h_suf hb with hb | he
    · by_cases hl : s_prep.line ≤ sc.line
      · exact absurd hb (not_breakBetween_of_line h₁ h₂ h_in hl)
      · exact .inl (by omega)
    · have := L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr h₂
      have he : b.chars = [] := he
      rw [h_pk, he] at this
      cases this

/-- **The key behind white space only** (items 619, 630; anchored): the landing stands
across white space from the park's own cursor, off a line start (the compact key's line), or from a
line start of the park's input with a tab in the run.  Every position is the scanner's or a suffix of
the park's input. -/
@[expose] def KeyWhiteRun (sc s_prep : ScannerState) : Prop :=
  ∃ sp_scan sp_prep sp_l, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_prep ∧
    GStar SSWhite sp_l sp_prep ∧
    ((sp_l = sp_scan ∧ sp_scan.col ≠ 0) ∨
      (sp_l.col = 0 ∧ sp_l.chars <:+ sp_scan.chars ∧
        ∃ sa sb, GStar SSWhite sp_l sa ∧ SSWhite sa sb ∧ sa.chars.head? = some '\t' ∧
          GStar SSWhite sb sp_prep))

/-- **The key of a later entry behind a finished node** (item 625): a one-line plain scalar at the
top mapping level's column closes the node over the landing, the popped levels with it
(`TResumeFrames.pop`), and parks as `[193]`'s key over the level's own tail; or the scalar stands on
the node's line or behind a tab (`KeyWhiteRun`, item 679). -/
lemma keyEntry_of_finished {sp_start sp_block sp_scan sp_gram : SurfPos}
    {sc s_prep : ScannerState} {c : Char} {ev_c ev : List Event} {kq ks : List FrameLevel}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_key : sc.col = 0 → s_prep.simpleKey.possible = true ∧ s_prep.simpleKey.pos.col = s_prep.col ∧
      s_prep.simpleKey.pos.line = s_prep.line)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hnb : s_prep.col = 0 → atDocumentBoundary s_prep = false)
    (h_top : levelsOf s_prep = kq ++ FrameLevel.map s_prep.col :: ks)
    (h_closable : ParkClear sc → ∀ sp_mid, SSLComments sp_gram sp_mid →
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev))
    (h_run : GStar SSWhite sp_gram sp_scan)
    (h_gate : sp_gram = sp_scan → sc.col ≠ 0 →
      ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk sc ∧ sc.peek? = some '#'))
    (h_ls : sc.col = 0 → sc.simpleKeyAllowed = true)
    (h_nd : s_prep.simpleKeyAllowed = true → ParkClear sc)
    (h_later : ∀ sp, ScannerSurfCorr s_prep sp → LaterColonOk sp) :
    KeyEntry sp_start sc s_prep (ks.map (markPend s_prep.indents s_prep.pendingKeys)) ∨ KeyWhiteRun sc s_prep := by
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep c h_pre
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
    preprocess_some_ssl_comments_landing sc _ s_prep c h_corr h_pre h_run h_gate
  obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
  obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [preprocess_some_peek h_pre]; simp)
  rcases h_disj with ⟨h_ssl, h_col', h_save⟩ | ⟨rfl, h_col, -⟩
  · rcases L4YAML.Proofs.StreamAccum.gstar_white_sIndent_or_tab h_ws with ⟨k, h_ind⟩ | h_tab
    · obtain ⟨ks₁, h_sfx⟩ := levelsOf_preprocess_suffix h_pre
      have h_fr := h_closable (h_nd (L4YAML.Proofs.StreamAccum.landing_or_park_ska h_noflow h_save
      (by by_cases hz : sp_scan.col = 0
          · exact .inl (h_ls (by rw [← h_corr.col_eq]; exact hz))
          · exact .inr (by omega)) h_pre)) _ h_ssl
      have h_fr := h_fr.popPrep h_pre h_sfx
      have hk : sp_prep.col = k := by
        have := L4YAML.Proofs.StreamAccum.SIndent_col h_ind; rw [h_col'] at this; omega
      have h_colk : s_prep.col = k := by rw [← hcorr_prep.col_eq]; exact hk
      rw [pendLevels_of_eq h_top, h_colk, List.map_append, List.map_cons] at h_fr
      have h_fr := (TResumeFrames.pop _ h_fr).unmark rfl
      have h_sv : s_prep.simpleKey.possible = true ∧ s_prep.simpleKey.pos.col = s_prep.col ∧
          s_prep.simpleKey.pos.line = s_prep.line := by
        by_cases hz : sp_scan.col = 0
        · exact h_key (by rw [← h_corr.col_eq]; exact hz)
        · exact ⟨(h_save hz h_noflow).1, (h_save hz h_noflow).2.1,
            preprocess_saved_key_line_post (h_save hz h_noflow).2.2.1 h_noflow h_pre⟩
      have h_map : ∀ sp_m ev_n, TBlockMapEntries k sp_mid sp_m ev_n →
          TResumeFrames (TDocStream sp_start sc) (ks.map (markPend s_prep.indents s_prep.pendingKeys)) sp_m (ev_c ++ ev ++ ev_n) := by
        intro sp_m ev_n h
        cases h_fr with
        | level _ _ _ _ h_cont => exact h_cont sp_m ev_n (by simpa [frameTail] using mapTail_of_entries h (fun _ hi => SIndent_unique h_ind hi ▸ h_later _ hcorr_prep))
      exact .inl (keyEntry_of_entry hS hcorr_prep h_colk h_sv.1 h_sv.2.1 h_sv.2.2
        (fun _ _ he => TResumeFrames.mapOpen (fun sp_end ev' h => h_map _ _ h) h_ind he) h_corr h_pre hnb)
    · exact .inr ⟨_, _, _, h_corr, hcorr_prep, h_ws, .inr ⟨h_col', h_suf, h_tab⟩⟩
  · exact .inr ⟨_, _, _, h_corr, hcorr_prep, h_ws, .inl ⟨rfl, h_col⟩⟩

/-- **The root key off the frames' depth-0 state** (item 619): where directives are allowed (the seed, behind
`...`) a one-line plain scalar at a line's indentation parks as the key's state; the rest is a tab
in the indentation or the scalar on the `...` line. -/
lemma keyEntry_of_root {sp_start : SurfPos} {sc s_prep : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0) (h_dir : sc.allowDirectives = true)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_nb : ¬ (s_prep.col = 0 ∧ atDocumentBoundary s_prep = true))
    (h_dp : sc.directivesPresent = false)
    (hnb : s_prep.col = 0 → atDocumentBoundary s_prep = false) :
    (KeyEntry sp_start sc s_prep (pendLevels sc) ∧ s_prep.currentIndent < (s_prep.col : Int)) ∨ KeyWhiteRun sc s_prep := by
  obtain ⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, h_bdp, h_e, h_base, h_mono, h_ls⟩ := hT
  have h_lv0 := h_e h_dir
  cases bT with
  | true => rw [h_bdp rfl] at h_dp; cases h_dp
  | false =>
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep c h_pre
  have h_pk := preprocess_some_peek h_pre
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  have h_right : s_prep.currentIndent < (s_prep.col : Int) := by
    have h_sz : sc.indents.size ≤ 1 := by
      have h := congrArg List.length (levelsOf_eq_nil_iff.mp h_lv0)
      simp at h; omega
    have h_ci : s_prep.currentIndent = -1 := by
      rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := h_nb) h_pre with h | h
      · exact (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).currentIndent_of_size_le_one (by rw [h]; exact h_sz)
      · unfold ScannerState.currentIndent at h ⊢
        cases hb : s_prep.indents.back? with
        | none => rfl
        | some e =>
          have he := L4YAML.Proofs.StreamAccum.preprocess_indents_subset h_pre e (Array.mem_of_back? hb)
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp he
          have hi0 : i = 0 := by omega
          subst hi0
          have hb0 := h_base
          rw [L4YAML.Proofs.IndentStackBase.SentinelBase, Array.getElem?_eq_getElem hi] at hb0
          rw [Option.some.inj hb0]
    rw [h_ci]; omega
  have hp : p = [] := by cases hP <;> rfl
  subst hp
  have fin : ∀ sp_node sp_mid, SSLComments sp_node sp_mid → sp_mid.col = 0 → GStar SSWhite sp_mid sp_prep →
      sp_mid.chars <:+ sp_scan.chars → sc.simpleKeyAllowed = true →
      (∀ sp_m ev_n, TBlockNode 0 .blockIn sp_node sp_m ev_n →
        TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_m (ev_c ++ ev ++ ev_n)) →
      (KeyEntry sp_start sc s_prep (pendLevels sc) ∧ s_prep.currentIndent < (s_prep.col : Int)) ∨ KeyWhiteRun sc s_prep := fun sp_node sp_mid h_ssl h_col h_ws h_sufm hk h_node =>
    (L4YAML.Proofs.StreamAccum.gstar_white_sIndent_or_tab h_ws).elim
      (fun ⟨k, h_ind⟩ => .inl ⟨keyEntry_of_landing hS
        (L4YAML.Proofs.StreamAccum.preprocess_saved_key_col hk h_noflow h_pre).1
        (L4YAML.Proofs.StreamAccum.preprocess_saved_key_col hk h_noflow h_pre).2
        (preprocess_saved_key_line hk h_noflow h_pre)
        hcorr_prep h_col h_ind (fun sp_m ev_n h => h_node _ _ (by
          simpa using TBlockNode.blockMap 0 .blockIn k _ _ _ _ [] ev_n (.none _) h_ssl (by simpa using h)))
        h_corr h_pre hnb,
        h_right⟩)
      (fun h_tab => .inr ⟨_, _, _, h_corr, hcorr_prep, h_ws, .inr ⟨h_col, h_sufm, h_tab⟩⟩)
  cases hP with
  | noPending _ _ h_col h_nodoc h_nil _ hk =>
    subst h_nil
    obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
      preprocess_some_ssl_comments_landing sc _ s_prep c h_corr h_pre (GStar.nil _)
        (fun _ h => absurd (by rw [← h_corr.col_eq]; exact h_col) h)
    obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
    obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [h_pk]; simp)
    rcases h_disj with ⟨h_ssl, h_col', -⟩ | ⟨-, h, -⟩
    · exact fin _ _ h_ssl h_col' h_ws h_suf hk (fun sp_m ev_n h => by
        rw [pendLevels_nil h_lv0]; exact .bottom _ _ (fun hd => by
          simpa using TLYamlStream.bareRoute h_nodoc sp_m ev_n h (hd _ h_corr)))
    · exact absurd h_col h
  | pendingDocEnd _ _ _ h_marker h_line' h_next _ hk =>
    obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
      preprocess_some_ssl_comments_landing sc _ s_prep c h_corr h_pre (GStar.nil _)
        (fun _ _ => h_next.gate)
    obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
    obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [h_pk]; simp)
    rcases h_disj with ⟨h_ssl, h_col', -⟩ | ⟨rfl, h_ne, -⟩
    · exact fin _ _ (L4YAML.Proofs.StreamAccum.sslComments_refl_of_col0 h_col') h_col' h_ws h_suf hk
        (fun sp_m ev_n h => by
          rw [pendLevels_nil h_lv0]
          exact .bottom _ _ (fun hd => by
            simpa using TLYamlStream.suffixRoute hS.stream h_marker h_ssl sp_m ev_n h
              (docFree_read h_corr hcorr_prep hnb (sslComments_suffix h_ssl) (whites_shape h_ws) hd)))
    · exact .inr ⟨_, _, _, h_corr, hcorr_prep, h_ws, .inl ⟨rfl, h_ne⟩⟩
  | pendingDocStart _ _ _ _ _ _ _ h_nodir => rw [h_dir] at h_nodir; cases h_nodir
  | pendingContent _ _ _ _ _ _ _ _ _ h_nodir => rw [h_dir] at h_nodir; cases h_nodir
  | pendingProps _ _ _ _ _ _ _ _ _ _ _ _ _ h_nodir => rw [h_dir] at h_nodir; cases h_nodir
  | pendingBlock _ _ _ _ _ _ _ _ h_nodir => rw [h_dir] at h_nodir; cases h_nodir
  | pendingMapValue _ _ _ _ _ _ _ _ h_nodir => rw [h_dir] at h_nodir; cases h_nodir
  | pendingKey _ _ _ _ _ _ _ _ h_nodir => rw [h_dir] at h_nodir; cases h_nodir
  | pendingBlockContent _ _ _ _ _ _ _ _ _ _ _ h_nodir => rw [h_dir] at h_nodir; cases h_nodir

/-- **The root key under a content step** (item 619): `keyEntry_of_root`, the levels kept. -/
lemma keyContent_of_root {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0) (h_dir : sc.allowDirectives = true)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_back : ∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e)
    (h_c : ContentStep s_prep s' c)
    (h_plain : c ≠ '|' ∧ c ≠ '>')
    (h_line : s'.line = s_prep.line) :
    TKeyFrames0 (c == '&' || c == '!') sp_start s' ∨ KeyWhiteRun sc s_prep := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_base, h_mono, -⟩ := id hT
  have h_dp : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ h_pre]; exact h_c.1
  refine (keyEntry_of_root (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 h_c.not_boundary) hT h0 h_dir h_pre h_dp h_c.not_boundary).imp_left fun ⟨hE, h_right⟩ => ?_
  have hX := keyContentOn_of_keyEntry hE h0 h_base h_mono h_pre h_c h_plain h_line h_back
  exact keyFrames0_of_right h_base h_mono h_pre h_c h_right hX.1 hX.2

/-- **The key off a park** (item 622, the twin of `nestedOpen_of_park`): a one-line plain scalar right
of the top level, on a later line of a park the content step is routed off, is the key's state over
the park's `entriesRoute`; the rest is the park at a line's start, the scalar on the park's own line
(the compact mapping), or a tab in the key's indentation. -/
lemma keyEntry_of_park {sp_start sp_block sp_scan : SurfPos}
    {sc s_prep : ScannerState} {c c' : Char} {ev_c ev : List Event} {m : Nat}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_nb : ¬ (s_prep.col = 0 ∧ atDocumentBoundary s_prep = true))
    (hnb : s_prep.col = 0 → atDocumentBoundary s_prep = false)
    (h_right : s_prep.currentIndent < (s_prep.col : Int))
    (park : TPendingNode.ContentPark (TResumeFrames (TDocStream sp_start sc) (pendLevels sc)) sp_scan c' ev_c m ev)
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m)
    (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc) :
    KeyEntry sp_start sc s_prep (pendLevels sc) ∨ sp_scan.col = 0 ∨
      KeyWhiteRun sc s_prep := by
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep c h_pre
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
    preprocess_some_ssl_comments_landing sc _ s_prep c h_corr h_pre (GStar.nil _)
      (fun _ _ => h_next.gate)
  obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
  obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [preprocess_some_peek h_pre]; simp)
  rcases h_disj with ⟨h_ssl, h_col', h_save⟩ | ⟨rfl, h_col, -⟩
  · by_cases hz : sp_scan.col = 0
    · exact .inr (.inl hz)
    obtain ⟨h_poss, h_pcol, h_al, -⟩ := h_save hz h_noflow
    rcases L4YAML.Proofs.StreamAccum.gstar_white_sIndent_or_tab h_ws with ⟨k, h_ind⟩ | h_tab
    · have h1 : s_prep.indents = sc.indents := by
        rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := h_nb) h_pre with h | h
        · exact h
        · omega
      have hk : m ≤ k := by
        have h := h_floor.2
        unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf at h
        rw [← L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq h1] at h
        have hc1 := L4YAML.Proofs.StreamAccum.SIndent_col h_ind
        have hc2 := hcorr_prep.col_eq
        omega
      obtain ⟨-, h_map⟩ := park.entriesRoute h_ssl hk
      exact .inl (keyEntry_of_landing hS h_poss h_pcol (preprocess_saved_key_line_post h_al h_noflow h_pre)
        hcorr_prep h_col' h_ind h_map h_corr h_pre hnb)
    · exact .inr (.inr ⟨_, _, _, h_corr, hcorr_prep, h_ws, .inr ⟨h_col', h_suf, h_tab⟩⟩)
  · exact .inr (.inr ⟨_, _, _, h_corr, hcorr_prep, h_ws, .inl ⟨rfl, h_col⟩⟩)

/-- **The compact key** (item 630): a one-line plain scalar right of the top level behind a `-` / `?`
park (`- a: b`, `? a: b`).  On the park's own line, across spaces, it is the key's state over
`TResumeFrames.compactMapOpen` (`[195]`'s entry opens the compact mapping level at the key's column
over the park's levels); on a later line it is `keyEntry_of_park`'s; the rest is a tab before the key. -/
lemma keyEntry_of_compact {sp_start sp_block sp_scan : SurfPos}
    {sc s_prep : ScannerState} {c : Char} {ev_c ev : List Event} {m n : Nat} {ctx : YamlContext}
    (hS : TSLYamlStream sp_start sc sp_block ev_c ev [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_nb : ¬ (s_prep.col = 0 ∧ atDocumentBoundary s_prep = true))
    (hnb : s_prep.col = 0 → atDocumentBoundary s_prep = false)
    (h_right : s_prep.currentIndent < (s_prep.col : Int))
    (h_close : ∀ sp_mid ev_n, TBlockIndented n ctx sp_scan sp_mid ev_n →
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev ++ ev_n))
    (h_col : sp_scan.col = n + 1) (h_sk : sc.simpleKeyAllowed = true)
    (park : TPendingNode.ContentPark (TResumeFrames (TDocStream sp_start sc) (pendLevels sc)) sp_scan c ev_c m ev)
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m)
    (h_next : L4YAML.Proofs.StreamAccum.NextIsSep sc) :
    KeyEntry sp_start sc s_prep (pendLevels sc) ∨ sp_scan.col = 0 ∨
      (KeyWhiteRun sc s_prep ∧ (sc.line < s_prep.line ∨ RunTab sc s_prep)) := by
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep c h_pre
  have h_fl : s_prep.flowLevel = 0 := by rw [preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  have h_in := L4YAML.Proofs.TabIndentBridge.preprocess_input h_pre
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk', -⟩ :=
    preprocess_some_ssl_comments_landing sc _ s_prep c h_corr h_pre (GStar.nil _)
      (fun _ _ => h_next.gate)
  obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
  obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [preprocess_some_peek h_pre]; simp)
  rcases h_disj with ⟨h_ssl, -, -⟩ | ⟨rfl, -, -⟩
  · rcases keyEntry_of_park (h_nb := h_nb) hS h_corr h0 h_pre hnb h_right park h_floor h_next with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases line_lt_of_crossed h_corr hcorr_prep h_in (preprocess_some_peek h_pre) h_ssl h_ws with hl | hz
      · exact .inr (.inr ⟨h, .inl hl⟩)
      · exact .inr (.inl (by rw [h_corr.col_eq]; exact hz))
  · rcases L4YAML.Proofs.StreamAccum.gstar_white_sIndent_or_tab h_ws with ⟨k, h_ind⟩ | h_tab
    · obtain ⟨h_poss, h_pcol⟩ := L4YAML.Proofs.StreamAccum.preprocess_saved_key_col h_sk h_noflow h_pre
      exact .inl (keyEntry_of_entry hS hcorr_prep
        (by have := L4YAML.Proofs.StreamAccum.SIndent_col h_ind; have := hcorr_prep.col_eq; omega) h_poss h_pcol
        (preprocess_saved_key_line h_sk h_noflow h_pre)
        (fun _ _ he => TResumeFrames.compactMapOpen h_close h_ind he) h_corr h_pre hnb)
    · exact .inr (.inr ⟨⟨_, _, _, h_corr, hcorr_prep, h_ws, .inl ⟨rfl, by omega⟩⟩,
        .inr (runTab_of_tab h_corr hcorr_prep h_in h_tab)⟩)

/-- **The compact park's white run** (item 685): behind a `-` / `?`, off a mapping level's column, the
key stands across a line or behind a tab in the run.  Facts of the two states. -/
@[expose] def CompactGuard (sc s_prep : ScannerState) : Prop :=
  sc.allowDirectives = false → EntryLast sc →
    (¬ ∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks) →
    sc.line < s_prep.line ∨ RunTab sc s_prep

/-- **What the frames' state does not give a plain key**: a finished content node at the cursor (the
key of a later entry), a park at a line's start, or the scalar on the park's own line (the compact
mapping) / behind a tab.  Behind a `-` / `?` off a mapping level's column the last holds only across
a line or a tab (`CompactGuard`, item 685).  Sides to consume. -/
@[expose] def KeyResidue (sp_start : SurfPos) (sc s_prep : ScannerState) : Prop :=
  OpenFinished sp_start sc ∨ (∃ sp_scan, ScannerSurfCorr sc sp_scan ∧ sp_scan.col = 0 ∧ sc.allowDirectives = false) ∨
    (KeyWhiteRun sc s_prep ∧ CompactGuard sc s_prep) ∨
    ((s_prep.peek? = some '&' ∨ s_prep.peek? = some '!') ∧ PropLast sc ∧
      ∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks)

/-- **What the frames' state does not give a later entry's key** (item 679): the scalar on the park's
own line or behind a tab.  A property behind a property is the fold's since item 911 (`a: !⏎! :`):
the run closes as `TFlowNode.propsEmpty`. -/
@[expose] def KeyStayResidue (sc s_prep : ScannerState) : Prop :=
  KeyWhiteRun sc s_prep

lemma KeyStayResidue.keyResidue {sp_start : SurfPos} {sc s_prep : ScannerState}
    (h : KeyStayResidue sc s_prep) (h_top : ∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks) :
    KeyResidue sp_start sc s_prep :=
  .inr (.inr (.inl ⟨h, fun _ _ hn => absurd h_top hn⟩))

/-- **The key of a later entry off the frames' depth-0 state** (item 625): a one-line plain scalar at
the top mapping level's column, behind a finished node or an open park, is `TKeyStay0`; the rest is
`KeyStayResidue`.  Behind `---` no level is open (item 679). -/
lemma keyEntryStay_of_frames0 {sp_start : SurfPos} {sc s_prep : ScannerState} {c : Char}
    {kq ks : List FrameLevel}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hnb : s_prep.col = 0 → atDocumentBoundary s_prep = false)
    (h_dp : sc.directivesPresent = false)
    (h_top : levelsOf s_prep = kq ++ FrameLevel.map s_prep.col :: ks)
    (h_nd : s_prep.simpleKeyAllowed = true → ParkClear sc)
    (h_later : ∀ sp, ScannerSurfCorr s_prep sp → LaterColonOk sp) :
    KeyEntry sp_start sc s_prep (ks.map (markPend s_prep.indents s_prep.pendingKeys)) ∨ KeyStayResidue sc s_prep := by
  obtain ⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, h_bdp, h_e, h_base, h_mono, h_ls⟩ := hT
  have h_noflow' : s_prep.inFlow = false := by
    unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl
  have h_key : sc.col = 0 → s_prep.simpleKey.possible = true ∧ s_prep.simpleKey.pos.col = s_prep.col ∧
      s_prep.simpleKey.pos.line = s_prep.line :=
    fun hz => ⟨(L4YAML.Proofs.StreamAccum.preprocess_saved_key_col (h_ls hz) h_noflow' h_pre).1,
      (L4YAML.Proofs.StreamAccum.preprocess_saved_key_col (h_ls hz) h_noflow' h_pre).2,
      preprocess_saved_key_line (h_ls hz) h_noflow' h_pre⟩
  have h_open : levelsOf sc ≠ [] := fun h => by
    obtain ⟨ks₁, h_sfx⟩ := levelsOf_preprocess_suffix h_pre
    rw [h, h_top] at h_sfx
    simp at h_sfx
  have h_dir : sc.allowDirectives = false := by
    cases hd : sc.allowDirectives with
    | false => rfl
    | true => exact absurd (h_e hd) h_open
  have fin : ∀ {sp_gram : SurfPos},
      (ParkClear sc → ∀ sp_mid, SSLComments sp_gram sp_mid →
        TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev)) →
      GStar SSWhite sp_gram sp_scan →
      (sp_gram = sp_scan → sc.col ≠ 0 →
        ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk sc ∧ sc.peek? = some '#')) →
      TSLYamlStream sp_start sc sp_blockT ev_c ev [] →
      KeyEntry sp_start sc s_prep (ks.map (markPend s_prep.indents s_prep.pendingKeys)) ∨ KeyStayResidue sc s_prep :=
    fun {sp_gram} h_closable h_run h_gate hS =>
      (keyEntry_of_finished hS h_corr h0 h_key h_pre hnb h_top h_closable h_run h_gate h_ls h_nd h_later)
  have opn : ∀ {m : Nat},
      L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m → L4YAML.Proofs.StreamAccum.NextIsSep sc →
      (∀ sp_mid, SSLComments sp_scan sp_mid →
        TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev)) →
      TSLYamlStream sp_start sc sp_blockT ev_c ev [] →
      KeyEntry sp_start sc s_prep (ks.map (markPend s_prep.indents s_prep.pendingKeys)) ∨ KeyStayResidue sc s_prep :=
    fun {m} _ h_next h_closable hS =>
      (keyEntry_of_finished hS h_corr h0 h_key h_pre hnb h_top (fun _ => h_closable)
        (GStar.nil _) (fun _ _ => h_next.gate) h_ls h_nd h_later)
  cases bT with
  | true => rw [h_bdp rfl] at h_dp; cases h_dp
  | false =>
  cases hP with
  | noPending _ _ _ _ _ hd => rw [h_dir] at hd; cases hd
  | pendingDocEnd _ _ _ _ _ _ hd => rw [h_dir] at hd; cases hd
  | pendingDocStart _ _ _ ed h_doc h_floor h_next _ h_mark =>
    exact absurd (levelsOf_nil_of_top h_base h_mono h_mark.2.2.1) h_open
  | pendingContent _ _ sp_gram _ _ h_closable h_run h_gate h_off _ h_last => exact fin h_closable h_run h_gate hS
  | pendingProps _ _ sp_node sp_p n _ ev_o ev_p h_sep h_props h_route h_floor h_next _ _ _ h_tab _ h_pl =>
    exact opn h_floor h_next
      (fun sp_mid h_ssl => by
        simpa using h_route sp_mid ev_p (TBlockNode.flowInBlock n .blockIn _ _ _ _ ev_p h_sep h_tab
          (TFlowNode.propsEmpty n .flowOut _ _ ev_p h_props) h_ssl)) hS
  | pendingBlock _ _ n _ _ h_close h_floor h_next =>
    exact opn h_floor h_next
      (fun sp_mid h_ssl => by simpa using h_close sp_mid [] (TBlockIndented.empty n .blockIn _ _ h_ssl)) hS
  | pendingMapValue _ _ n _ _ h_close h_floor h_next =>
    exact opn h_floor h_next
      (fun sp_mid h_ssl => by
        simpa using h_close sp_mid [] (TBlockNode.emptyNode (n + 1) .blockOut _ _ h_ssl)) hS
  | pendingKey _ _ n _ _ h_close h_floor h_next =>
    exact opn h_floor h_next
      (fun sp_mid h_ssl => by simpa using h_close sp_mid [] (TBlockIndented.empty n .blockOut _ _ h_ssl)) hS
  | pendingBlockContent _ _ sp_gram _ _ _ h_closable _ h_run h_gate h_off _ h_last =>
    exact fin h_closable h_run h_gate hS

/-- **The key of a later entry off the frames' depth-0 state** (item 625): `keyEntryStay_of_frames0`
under a content step; the levels stay as the preprocess left them. -/
lemma keyStayAt_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    {kq ks : List FrameLevel}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_back : ∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e)
    (h_c : ContentStep s_prep s' c)
    (h_plain : c ≠ '|' ∧ c ≠ '>')
    (h_line : s'.line = s_prep.line)
    (hq : kq = [] ∨ kq = [FrameLevel.seq s_prep.col])
    (h_top : levelsOf s_prep = kq ++ FrameLevel.map s_prep.col :: ks)
    (h_nd : s_prep.simpleKeyAllowed = true → ParkClear sc)
    (h_later : ∀ sp, ScannerSurfCorr s_prep sp → LaterColonOk sp) :
    TKeyStay0 (c == '&' || c == '!') sp_start s' ∨ KeyStayResidue sc s_prep := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_base, h_mono, -⟩ := id hT
  have h_dp : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ h_pre]; exact h_c.1
  rcases keyEntryStay_of_frames0 hT h0 h_pre h_c.not_boundary h_dp h_top h_nd h_later with hE | hr
  · obtain ⟨hK, h_kc⟩ := keyContentOn_of_keyEntry hE h0 h_base h_mono h_pre h_c h_plain h_line h_back
    refine .inl ⟨ks, hK.unpend (unpend_map (pendAt_of_marksLe h_c.marksLe_prep) _), ?_⟩
    have h2 := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents h_c.2.2
    have h3 : (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).indents =
          s_prep.indents := by split <;> rfl
    have h_lv : levelsOf s' = levelsOf s_prep :=
      (levelsOf_dispatchContent h_c.2.2).trans (levelsOf_congr h3 fun _ => by split <;> rfl)
    rw [h_kc, h_lv, h_top]
    rcases hq with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · exact .inr hr

/-- `keyStayAt_of_frames0` at the mapping level itself (item 625). -/
lemma keyStay_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    {ks : List FrameLevel}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_back : ∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e)
    (h_c : ContentStep s_prep s' c)
    (h_plain : c ≠ '|' ∧ c ≠ '>')
    (h_line : s'.line = s_prep.line)
    (h_top : levelsOf s_prep = FrameLevel.map s_prep.col :: ks)
    (h_nd : s_prep.simpleKeyAllowed = true → ParkClear sc)
    (h_later : ∀ sp, ScannerSurfCorr s_prep sp → LaterColonOk sp) :
    TKeyStay0 (c == '&' || c == '!') sp_start s' ∨ KeyStayResidue sc s_prep :=
  keyStayAt_of_frames0 (kq := []) hT h0 h_pre h_back h_c h_plain h_line (.inl rfl) h_top h_nd h_later

/-- **The plain key off the frames' depth-0 state** (item 622): a one-line plain scalar right of the
top level leaves BOTH states — the frames' (`content_of_frames0`: the scalar as a node) and the key's
(the scalar as `[193]`'s key) — off the root where directives are allowed, off the `---`, `-`,
`?`, `:` and property parks on a later line, and off the `-` / `?` parks on their own line (the
compact key, item 630); the rest is `ContentResidue`, `KeyResidue`, or the
landing at or left of the top level. -/
lemma keyEntry_of_frames0 {sp_start : SurfPos} {sc s_prep : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_nb : ¬ (s_prep.col = 0 ∧ atDocumentBoundary s_prep = true))
    (hnb : s_prep.col = 0 → atDocumentBoundary s_prep = false)
    (h_dp : sc.directivesPresent = false) :
    (KeyEntry sp_start sc s_prep (pendLevels sc) ∧ s_prep.currentIndent < (s_prep.col : Int)) ∨
      KeyResidue sp_start sc s_prep ∨ (s_prep.col : Int) ≤ s_prep.currentIndent := by
  by_cases h_dir : sc.allowDirectives = true
  · exact (keyEntry_of_root (h_nb := h_nb) hT h0 h_dir h_pre h_dp hnb).elim .inl
      (fun hr => .inr (.inl (.inr (.inr (.inl ⟨hr, fun h => by rw [h_dir] at h; cases h⟩)))))
  by_cases h_left : (s_prep.col : Int) ≤ s_prep.currentIndent
  · exact .inr (.inr h_left)
  have h_right : s_prep.currentIndent < (s_prep.col : Int) := by omega
  have h_nd : sc.allowDirectives = false := by simpa using h_dir
  obtain ⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, h_bdp, h_e, h_base, h_mono, h_ls⟩ := hT
  have fin : ∀ {m : Nat} {c' : Char},
      TPendingNode.ContentPark (TResumeFrames (TDocStream sp_start sc) (pendLevels sc)) sp_scan c' ev_c m ev →
      L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m → L4YAML.Proofs.StreamAccum.NextIsSep sc →
      TSLYamlStream sp_start sc sp_blockT ev_c ev [] → ¬ EntryLast sc →
      (KeyEntry sp_start sc s_prep (pendLevels sc) ∧ s_prep.currentIndent < (s_prep.col : Int)) ∨
        KeyResidue sp_start sc s_prep ∨ (s_prep.col : Int) ≤ s_prep.currentIndent :=
    fun park h_floor h_next hS' h_ent =>
      (keyEntry_of_park (h_nb := h_nb) hS' h_corr h0 h_pre hnb h_right park h_floor h_next).elim
        (fun hE => .inl ⟨hE, h_right⟩)
        (fun h => h.elim (fun hz => .inr (.inl (.inr (.inl ⟨_, h_corr, hz, h_nd⟩))))
          (fun hr => .inr (.inl (.inr (.inr (.inl ⟨hr, fun _ he => absurd he h_ent⟩))))))
  have finC : ∀ {m n : Nat} {ctx : YamlContext},
      (∀ sp_mid ev_n, TBlockIndented n ctx sp_scan sp_mid ev_n →
        TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev ++ ev_n)) →
      sp_scan.col = n + 1 → sc.simpleKeyAllowed = true →
      TPendingNode.ContentPark (TResumeFrames (TDocStream sp_start sc) (pendLevels sc)) sp_scan c ev_c m ev →
      L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m → L4YAML.Proofs.StreamAccum.NextIsSep sc →
      TSLYamlStream sp_start sc sp_blockT ev_c ev [] →
      (KeyEntry sp_start sc s_prep (pendLevels sc) ∧ s_prep.currentIndent < (s_prep.col : Int)) ∨
        KeyResidue sp_start sc s_prep ∨ (s_prep.col : Int) ≤ s_prep.currentIndent :=
    fun h_close h_col h_sk park h_floor h_next hS' =>
      (keyEntry_of_compact (h_nb := h_nb) hS' h_corr h0 h_pre hnb h_right h_close h_col h_sk park h_floor h_next).elim
        (fun hE => .inl ⟨hE, h_right⟩)
        (fun h => h.elim (fun hz => .inr (.inl (.inr (.inl ⟨_, h_corr, hz, h_nd⟩))))
          (fun hr => .inr (.inl (.inr (.inr (.inl ⟨hr.1, fun _ _ _ => hr.2⟩))))))
  cases bT with
  | true => rw [h_bdp rfl] at h_dp; cases h_dp
  | false =>
  cases hP with
  | noPending _ _ _ _ _ hd => exact absurd hd h_dir
  | pendingDocEnd _ _ _ _ _ _ hd => exact absurd hd h_dir
  | pendingDocStart _ _ _ ed h_doc h_floor h_next _ _ _ h_ent => exact fin (c' := c) (.docStart ed h_doc) h_floor h_next hS h_ent
  | pendingContent _ _ sp_gram _ _ h_closable h_run _ h_off _ h_last =>
    exact .inr (.inl (.inl ⟨_, sp_gram, h_corr, by rw [hS.events]; exact fun hn sp h => (h_closable hn sp h).close,
      h_run, h_off, h_last⟩))
  | pendingProps _ _ sp_node sp_p n _ ev_o ev_p h_sep h_props h_route h_floor h_next _ _ h_ent h_tab _ h_pl =>
    by_cases h_pr : c = '&' ∨ c = '!' ∨ c = '*'
    · exact fin (c' := 'a') (.props n sp_node sp_p ev_o ev_p h_sep h_props h_route (by decide) h_tab)
        h_floor h_next hS h_ent
    exact fin (c' := c) (.props n sp_node sp_p ev_o ev_p h_sep h_props h_route
      ⟨fun h => h_pr (.inl h), fun h => h_pr (.inr (.inl h)), fun h => h_pr (.inr (.inr h))⟩ h_tab) h_floor h_next hS h_ent
  | pendingBlock _ _ n _ _ h_close h_floor h_next _ h_col h_sk =>
    exact finC h_close h_col h_sk (.block n _ h_close) h_floor h_next hS
  | pendingMapValue _ _ n _ _ h_close h_floor h_next _ h_ent => exact fin (c' := c) (.mapValue n _ h_close) h_floor h_next hS h_ent
  | pendingKey _ _ n _ _ h_close h_floor h_next _ h_col h_sk =>
    exact finC h_close h_col h_sk (.mapValue n _ (fun _ _ h => h_close _ _ (.node _ _ _ _ _ h))) h_floor h_next hS
  | pendingBlockContent _ _ sp_gram _ _ _ h_closable _ h_run _ h_off _ h_last =>
    exact .inr (.inl (.inl ⟨_, sp_gram, h_corr, by rw [hS.events]; exact fun hn sp h => (h_closable hn sp h).close,
      h_run, h_off, .inl h_last⟩))

/-- **The plain key off the frames' depth-0 state** (item 622): `content_of_frames0` and
`keyEntry_of_frames0` in one statement. -/
lemma keyContent_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_back : ∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e)
    (h_c : ContentStep s_prep s' c)
    (h_plain : c ≠ '|' ∧ c ≠ '>')
    (h_line : s'.line = s_prep.line) :
    (TFrames0At sp_start sc s' ∧ TKeyFrames0 (c == '&' || c == '!') sp_start s') ∨ ContentResidue sp_start sc s_prep c ∨
      KeyResidue sp_start sc s_prep ∨ (s_prep.col : Int) ≤ s_prep.currentIndent := by
  rcases content_of_frames0 hT h0 h_pre h_c with hF | hr | hl
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_base, h_mono, -⟩ := id hT
    have h_dp : sc.directivesPresent = false := by
      rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ h_pre]; exact h_c.1
    rcases keyEntry_of_frames0 (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 h_c.not_boundary) hT h0 h_pre h_c.not_boundary h_dp with ⟨hE, h_right⟩ | hr | hl
    · have hX := keyContentOn_of_keyEntry hE h0 h_base h_mono h_pre h_c h_plain h_line h_back
      exact .inl ⟨hF, keyFrames0_of_right h_base h_mono h_pre h_c h_right hX.1 hX.2⟩
    · exact .inr (.inr (.inl hr))
    · exact .inr (.inr (.inr hl))
  · exact .inr (.inl hr)
  · exact .inr (.inr (.inr hl))

/-- **The key's state off the frames' depth-0 state, the frames' own not asked** (item 838):
`keyEntry_of_frames0` under the content step.  A property behind a property run (`!⏎! :`) has this
reading and no node's. -/
lemma keyOnly_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_back : ∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e)
    (h_c : ContentStep s_prep s' c)
    (h_plain : c ≠ '|' ∧ c ≠ '>')
    (h_line : s'.line = s_prep.line) :
    TKeyFrames0 (c == '&' || c == '!') sp_start s' ∨
      KeyResidue sp_start sc s_prep ∨ (s_prep.col : Int) ≤ s_prep.currentIndent := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_base, h_mono, -⟩ := id hT
  have h_dp : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ h_pre]; exact h_c.1
  rcases keyEntry_of_frames0 (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 h_c.not_boundary) hT h0 h_pre h_c.not_boundary h_dp with ⟨hE, h_right⟩ | hr | hl
  · have hX := keyContentOn_of_keyEntry hE h0 h_base h_mono h_pre h_c h_plain h_line h_back
    exact .inl (keyFrames0_of_right h_base h_mono h_pre h_c h_right hX.1 hX.2)
  · exact .inr (.inl hr)
  · exact .inr (.inr hl)

/-- A step that opens a flow collection at depth 0 fell through the structural dispatch: its
landing is no document marker. -/
lemma flow_open_not_boundary {sc s_prep s' : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    ¬ (s_prep.col = 0 ∧ atDocumentBoundary s_prep = true) := by
  have hfl := preprocess_preserves_flowLevel sc s_prep c h_pre
  unfold scanNextToken at h_ok
  rw [h_pre] at h_ok
  simp only [bind, Except.bind, pure, Except.pure] at h_ok
  split at h_ok
  · simp at h_ok
  split at h_ok
  · simp at h_ok
  generalize h_str_eq : scanNextToken_dispatchStructural s_prep c = str_res at h_ok
  split at h_ok
  · simp at h_ok
  · split at h_ok
    · have h := Except.ok.inj h_ok; injection h with h; subst h
      have := ScannerCorrectness.dispatchStructural_preserves_flowLevel _ _ _ h_str_eq
      omega
    · exact L4YAML.Proofs.StreamAccum.dispatchStructural_none_boundary h_str_eq

/-- **The flow key's open off the frames' depth-0 state** (item 642, the flow twin of
`keyContent_of_frames0`): a base `[` / `{` right of the top level freezes its entry's route over the
scanner's levels, off the root and off the parks `keyEntry_of_frames0` covers. -/
lemma flowKeyOpen_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (hSD : SDepth0 sp_start sc) (hB : ScanBundle sc)
    (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    FlowKeyInv sp_start s_prep s_prep.col (pendLevels sc) s' ∨ sc.directivesPresent = true ∨
      KeyResidue sp_start sc s_prep ∨ (s_prep.col : Int) ≤ s_prep.currentIndent := by
  have h_nb := flow_open_not_boundary h_ok h0 h1 h_pre
  by_cases h_dp : sc.directivesPresent = true
  · exact .inr (.inl h_dp)
  have h_dp : sc.directivesPresent = false := by simpa using h_dp
  obtain ⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, -, h_bdp, -⟩ := id hT
  cases bT with
  | true => rw [h_bdp rfl] at h_dp; cases h_dp
  | false =>
  have hp : p = [] := by cases hP <;> rfl
  subst hp
  by_cases h_c : c = '[' ∨ c = '{'
  · rcases keyEntry_of_frames0 (h_nb := h_nb) hT h0 h_pre (fun _ => not_boundary_of_bracket (preprocess_some_peek h_pre) h_c) h_dp with ⟨hE, -⟩ | hr | hl
    · exact (flowKeyOpen_of_keyEntry hS hSD hB h_ok h0 h1 h_pre fun _ => hE).elim .inl (fun h => .inr (.inl h))
    · exact .inr (.inr (.inl hr))
    · exact .inr (.inr (.inr hl))
  · exact (flowKeyOpen_of_keyEntry hS hSD hB h_ok h0 h1 h_pre fun h => absurd h h_c).elim .inl
      (fun h => .inr (.inl h))

/-- **The flow key's open as a later entry** (item 642, the flow twin of `keyStay_of_frames0`): a base
`[` / `{` at the top mapping level's column freezes its entry's route over the levels below it. -/
lemma flowKeyStay_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    {kq ks : List FrameLevel}
    (hT : TFrames0 sp_start sc) (hSD : SDepth0 sp_start sc) (hB : ScanBundle sc)
    (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_top : levelsOf s_prep = kq ++ FrameLevel.map s_prep.col :: ks) :
    FlowKeyInv sp_start s_prep s_prep.col (ks.map (markPend s_prep.indents s_prep.pendingKeys)) s' ∨
      sc.directivesPresent = true ∨ KeyStayResidue sc s_prep := by
  by_cases h_dp : sc.directivesPresent = true
  · exact .inr (.inl h_dp)
  have h_dp : sc.directivesPresent = false := by simpa using h_dp
  obtain ⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, -, h_bdp, -⟩ := id hT
  cases bT with
  | true => rw [h_bdp rfl] at h_dp; cases h_dp
  | false =>
  have hp : p = [] := by cases hP <;> rfl
  subst hp
  by_cases h_c : c = '[' ∨ c = '{'
  · rcases keyEntryStay_of_frames0 hT h0 h_pre (fun _ => not_boundary_of_bracket (preprocess_some_peek h_pre) h_c) h_dp h_top (dangling_none_of_step h_ok h_pre) (fun _ hc => LaterColonOk.of_peek hc (preprocess_some_peek h_pre) (by rcases h_c with rfl | rfl <;> decide)) with hE | hr
    · exact (flowKeyOpen_of_keyEntry hS hSD hB h_ok h0 h1 h_pre fun _ => hE).elim .inl (fun h => .inr (.inl h))
    · exact .inr (.inr hr)
  · exact (flowKeyOpen_of_keyEntry hS hSD hB h_ok h0 h1 h_pre fun h => absurd h h_c).elim .inl
      (fun h => .inr (.inl h))

/-- A flow dispatch that raises the depth from 0 writes one `[` / `{` token: the scanner's walk reads
the same behind it. -/
lemma dispatchFlow_open_walk {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) (h0 : s.flowLevel = 0)
    (h1 : 1 ≤ s'.flowLevel) (k : Int) :
    sameIndentSequenceOpen s'.tokens k = sameIndentSequenceOpen s.tokens k := by
  have hb : OpenLanding c := flow_dispatch_bracket h (by omega)
  unfold scanNextToken_dispatchFlowIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rcases hb with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at h
      subst h
      simp [scanFlowSequenceStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens,
        ScannerState.emit, walk_push]
    · simp only [show ('{' == '[') = false by decide, show ('{' == ']') = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at h
      subst h
      simp [scanFlowMappingStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens,
        ScannerState.emit, walk_push]

/-- The base open keeps the landing's indentation stack and pending `?`s. -/
lemma flow_open_marks {sc s_prep s' : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    s'.indents = s_prep.indents ∧ s'.pendingKeys = s_prep.pendingKeys := by
  obtain ⟨sp, c', h_pre', -, h_d⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h_ok
  have he : sp = s_prep ∧ c' = c := by simpa using h_pre'.symm.trans h_pre
  obtain ⟨he1, he2⟩ := he
  subst he1 he2
  have hfl : sp.flowLevel = 0 := (preprocess_preserves_flowLevel _ _ _ h_pre).trans h0
  rcases h_d with h_d | ⟨sa, hsa, h_d⟩
  · have := L4YAML.Proofs.ScannerCorrectness.dispatchStructural_preserves_flowLevel _ _ _ h_d; omega
  have h3 : sa.flowLevel = 0 ∧ sa.indents = sp.indents ∧ sa.pendingKeys = sp.pendingKeys := by
    rcases hsa with rfl | rfl <;> exact ⟨hfl, rfl, rfl⟩
  rcases h_d with h_d | h_d | h_d
  · exact ⟨(L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents h_d).trans h3.2.1,
      (L4YAML.Proofs.PendingKeysStable.dispatchFlowIndicators_preserves_pendingKeys h_d).trans h3.2.2⟩
  · have := L4YAML.Proofs.ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ h_d; omega
  · have := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h_d; omega

/-- A step inside a flow collection keeps the indentation stack and the pending `?`s. -/
lemma flow_step_marks {sc s' : ScannerState} (h_ok : scanNextToken sc = .ok (some s'))
    (h1 : 1 ≤ sc.flowLevel) (h_ad : sc.allowDirectives = false) :
    s'.indents = sc.indents ∧ s'.pendingKeys = sc.pendingKeys := by
  have hin : sc.inFlow = true :=
    L4YAML.Proofs.StreamAccum.inFlow_of_flowLevel_eq (by omega : sc.flowLevel = (sc.flowLevel - 1) + 1)
  obtain ⟨sp, c, h_pre, -, h_d⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h_ok
  have hfl : sp.flowLevel = sc.flowLevel := preprocess_preserves_flowLevel sc sp c h_pre
  have hinp : sp.inFlow = true := by unfold ScannerState.inFlow at hin ⊢; rw [hfl]; exact hin
  have hadp : sp.allowDirectives = false := by
    rw [L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives sc sp c h_pre]
    exact h_ad
  have hiv : sp.indents = sc.indents := L4YAML.Proofs.FlowIndentStable.preprocess_indents_of_inFlow hin h_pre
  have hpv : sp.pendingKeys = sc.pendingKeys :=
    L4YAML.Proofs.PendingKeysStable.preprocess_pendingKeys_of_inFlow hin h_pre
  rcases h_d with h_d | ⟨sa, hsa, h_d⟩
  · exact absurd h_d (L4YAML.Proofs.ScannerAllowDirectives.dispatchStructural_inFlow_no_success
      sp s' c hinp hadp)
  have h3 : sa.inFlow = true ∧ sa.indents = sc.indents ∧ sa.pendingKeys = sc.pendingKeys := by
    rcases hsa with rfl | rfl <;> exact ⟨hinp, hiv, hpv⟩
  obtain ⟨hina, hiva, hpva⟩ := h3
  rcases h_d with h_d | h_d | h_d
  · exact ⟨(L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents h_d).trans hiva,
      (L4YAML.Proofs.PendingKeysStable.dispatchFlowIndicators_preserves_pendingKeys h_d).trans hpva⟩
  · exact ⟨(L4YAML.Proofs.FlowIndentStable.dispatchBlockIndicators_preserves_indents hina h_d).trans hiva,
      (L4YAML.Proofs.PendingKeysStable.dispatchBlockIndicators_preserves_pendingKeys hina h_d).trans hpva⟩
  · exact ⟨(L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents h_d).trans hiva,
      (L4YAML.Proofs.PendingKeySound.dispatchContent_pendingKeys h_d).trans hpva⟩

/-- A step that raises the flow depth from 0 writes no level: the flow dispatcher took it, off the
preprocessed state. -/
lemma levelsOf_flow_open {sc s_prep s' : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) : levelsOf s' = levelsOf s_prep := by
  have hfl := preprocess_preserves_flowLevel sc s_prep c h_pre
  have h_ad_fl : (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep).flowLevel = 0 := by
    rw [← h0, ← hfl]; split <;> rfl
  unfold scanNextToken at h_ok
  rw [h_pre] at h_ok
  simp only [bind, Except.bind, pure, Except.pure] at h_ok
  split at h_ok
  · simp at h_ok
  split at h_ok
  · simp at h_ok
  generalize h_str_eq : scanNextToken_dispatchStructural s_prep c = str_res at h_ok
  split at h_ok
  · simp at h_ok
  · split at h_ok
    · have h := Except.ok.inj h_ok; injection h with h; subst h
      have := ScannerCorrectness.dispatchStructural_preserves_flowLevel _ _ _ h_str_eq
      omega
    · split at h_ok
      · simp at h_ok
      · split at h_ok
        · simp at h_ok
        split at h_ok
        · simp at h_ok
        · split at h_ok
          · rename_i s_flow_out h_flow_disp
            have h := Except.ok.inj h_ok; injection h with h; subst h
            refine levelsOf_congr
              ((L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents h_flow_disp).trans
              (by split <;> rfl : (if s_prep.allowDirectives then
                  { s_prep with allowDirectives := false, documentEverStarted := true }
                else s_prep).indents = s_prep.indents)) fun k => ?_
            have h_tk : (if s_prep.allowDirectives then
                  { s_prep with allowDirectives := false, documentEverStarted := true }
                else s_prep).tokens = s_prep.tokens := by split <;> rfl
            rw [← h_tk]
            exact dispatchFlow_open_walk h_flow_disp h_ad_fl h1 k
          · split at h_ok
            · simp at h_ok
            · split at h_ok
              · rename_i s_blk h_blk
                have h := Except.ok.inj h_ok; injection h with h; subst h
                have := ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ h_blk
                omega
              · split at h_ok
                · simp at h_ok
                · split at h_ok
                  · simp at h_ok
                  · rename_i s_cnt h_cnt
                    have h := Except.ok.inj h_ok; injection h with h; subst h
                    have := ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h_cnt
                    omega

/-- The base open keeps the landing's levels with their pending `?`s. -/
lemma pendLevels_flow_open {sc s_prep s' : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) : pendLevels s' = pendLevels s_prep := by
  obtain ⟨hi, hp⟩ := flow_open_marks h_ok h0 h1 h_pre
  unfold pendLevels; rw [levelsOf_flow_open h_ok h0 h1 h_pre, hi, hp]

/-- What the base `[` / `{` of a flow node freezes off the frames' state (item 652): the park's route
for the collection, into the levels `ks` it was opened over. -/
@[expose] def FlowFramesRoute (sp_start : SurfPos) (ks : List FrameLevel) (sp_base : SurfPos) (m : Nat)
    (ev_pre : List Event) : Prop :=
  ∀ sp_tok evs, TFlowContent m .flowOut sp_base sp_tok evs → ∀ sp_mid, SSLComments sp_tok sp_mid →
    TResumeFrames (TFreeStream sp_start sp_base) ks sp_mid (ev_pre ++ evs)

/-- `flow_route_park` over a park of any bottom. -/
lemma flow_route_parkF {P : SurfPos → List Event → Prop} {sp_scan sp_prep : SurfPos} {c : Char}
    {ev_c ev : List Event} {m : Nat}
    (park : ContentPark P sp_scan c ev_c m ev) (h_sep : SSeparate m .flowOut sp_scan sp_prep)
    (h_tn : tabNextOk sp_prep.chars = true) :
    ∀ sp_tok evs, TFlowContent m .flowOut sp_prep sp_tok evs → ∀ sp_mid, SSLComments sp_tok sp_mid →
      P sp_mid (ev_c ++ ev ++ evs) := by
  intro sp_tok evs hT sp_mid h_ssl
  cases park with
  | block n _ h_close =>
    exact h_close sp_mid evs (.node n .blockIn _ _ _
      (.flowInBlock (n + 1) .blockIn sp_scan sp_prep sp_tok sp_mid evs h_sep (.of_next h_tn) (.content _ _ _ _ _ hT) h_ssl))
  | mapValue n _ h_close =>
    exact h_close sp_mid evs (TBlockNode.blockOut_of_blockIn
      (.flowInBlock (n + 1) .blockIn sp_scan sp_prep sp_tok sp_mid evs h_sep (.of_next h_tn) (.content _ _ _ _ _ hT) h_ssl))
  | props _ sp_node sp_p ev_o ev_p h_sepP h_props h_route h_value h_tabP =>
    simpa [List.append_assoc] using h_route sp_mid (ev_p ++ evs)
      (.flowInBlock m .blockIn sp_node sp_p sp_tok sp_mid (ev_p ++ evs) h_sepP h_tabP
        (.propsContent m .flowOut sp_p sp_scan sp_prep sp_tok ev_p evs h_props h_sep (fun _ => .of_next h_tn) hT) h_ssl)
  | docStart ed h_doc_route =>
    have h0 : SSeparate 0 .flowOut sp_scan sp_prep := h_sep
    simpa [List.append_assoc] using h_doc_route sp_mid evs (TAlt.left _ _ _
      (.flowInBlock 0 .blockIn sp_scan sp_prep sp_tok sp_mid evs h0 (.of_next h_tn) (.content _ _ _ _ _ hT) h_ssl))

/-- **The base open of a flow node off the frames' state** (item 652, the frames' twin of
`flow_open_of_depth0`): the park's route into the scanner's levels is frozen; the sides are
`flow_open_of_depth0`'s. -/
lemma flowOpen_of_frames0 {sp_start : SurfPos} {sc s' : ScannerState}
    (hT : TFrames0 sp_start sc) (hSD : SDepth0 sp_start sc) (hB : ScanBundle sc)
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_c : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → c = '[' ∨ c = '{') :
    FlowInvR (FlowFramesRoute sp_start (pendLevels s')) sp_start s' ∨ OpenResidue sc ∨ OpenFinished sp_start sc ∨
      ∃ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) ∧ OpenUnderRun sp_start sc s_prep c := by
  by_cases hO : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
      OpenFactsR (FlowFramesRoute sp_start (pendLevels s')) sp_start sc s_prep c
  · exact .inl (flow_open_step sp_start sc s' h_ok h0 h1 hO)
  obtain ⟨s_prep, hO⟩ := Classical.not_forall.mp hO
  obtain ⟨c, hO⟩ := Classical.not_forall.mp hO
  obtain ⟨h_pre, hO⟩ := Classical.not_imp.mp hO
  have h_br := h_c _ _ h_pre
  obtain ⟨ks₁, h_suf⟩ := levelsOf_preprocess_suffix h_pre
  obtain ⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, hdT, h_e, -⟩ := hT
  have h_pop : ∀ sb, ScannerSurfCorr s_prep sb → ∀ sp e,
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp e →
      TResumeFrames (TFreeStream sp_start sb) (pendLevels s') sp e := fun sb hsb _ _ h =>
    TResumeFrames.imp (P := TDocStream sp_start sc) (Q := TFreeStream sp_start sb)
      (fun _ _ y hf => y (docFree_of_landing h_corr h_pre hsb hf))
      (by rw [pendLevels_flow_open h_ok h0 h1 h_pre]; exact h.popPrep h_pre h_suf)
  have hnb : s_prep.col = 0 → atDocumentBoundary s_prep = false :=
    fun _ => not_boundary_of_bracket (preprocess_some_peek h_pre) h_br
  obtain ⟨bS, sp_gram, sp_block, sp_flow, sp_scan2, h_stream, h_flow, h_pending, hdS, h_corr', h_stack⟩ := hSD
  obtain rfl := ScannerSurfCorr_unique h_corr' h_corr
  cases bT with
  | true => exact .inr (.inl (.inl (hdT rfl)))
  | false =>
  cases bS with
  | true => exact .inr (.inl (.inl (hdS rfl)))
  | false =>
  have hp : p = [] := by cases hP <;> rfl
  subst hp
  have h_flowT := tflowStackK_of_depth0 h0 h_flow
  have h_tr := (preprocess_goOut h_pre).trans hS.events
  have h_tn : ∀ sb, ScannerSurfCorr s_prep sb → tabNextOk sb.chars = true := fun sb hsb => by
    obtain ⟨rest, hr⟩ := peek_some_chars s_prep sb c hsb (preprocess_some_peek h_pre)
    rw [hr]; rcases h_br with rfl | rfl <;> rfl
  have h_park : ∀ m, ContentPark (TResumeFrames (TDocStream sp_start sc) (pendLevels sc)) sp_scan2 c ev_c m ev →
      IndentFloor sc m → NextIsSep sc →
      OpenResidue sc ∨ OpenFinished sp_start sc ∨
        ∃ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) ∧ OpenUnderRun sp_start sc s_prep c := by
    intro m park h_floor h_next
    by_cases hU : ∀ sp_prep sp_mid, ScannerSurfCorr s_prep sp_prep → SSLComments sp_scan2 sp_mid → sp_mid.col = 0 →
        ¬ WhiteRunUnderRun m sp_mid sp_prep
    · refine absurd ⟨sp_gram, sp_block, sp_block, sp_flow, _, sp_blockT, ev_c, ev, m, h_stream, h_stack, h_flowT,
        h_pending, h_corr, hB, hS.stream, h_tr, fun _ sb hsb0 => ?_⟩ hO
      obtain ⟨sp_prep, hcorr_prep, h_sep_or⟩ :=
        preprocess_some_separate_at_floor m sc sp_scan2 s_prep c h_floor h_corr h_pre (GStar.nil _)
          (fun _ _ => h_next.gate)
      have h_sep_or := h_sep_or.imp_left (fun h => And.intro (resolve_eps_of_next h_next
        h_corr hcorr_prep (preprocess_some_peek h_pre) h_br h.1) h.2)
      rcases h_sep_or with ⟨h_sep, h_floor_prep⟩ | ⟨sp_mid, h_ssl, h_col, h_ur, _⟩
      · obtain rfl := ScannerSurfCorr_unique hsb0 hcorr_prep
        exact ⟨flow_route_parkF (park.imp (h_pop _ hsb0)) h_sep (h_tn _ hsb0), h_floor_prep⟩
      · exact absurd h_ur (hU _ _ hcorr_prep h_ssl h_col)
    · obtain ⟨sp_prep, hU⟩ := Classical.not_forall.mp hU
      obtain ⟨sp_mid, hU⟩ := Classical.not_forall.mp hU
      obtain ⟨hc, hU⟩ := Classical.not_imp.mp hU
      obtain ⟨hs, hU⟩ := Classical.not_imp.mp hU
      obtain ⟨hcol, hU⟩ := Classical.not_imp.mp hU
      exact .inr (.inr ⟨s_prep, c, h_pre, m, _, sp_prep, sp_mid, ev_c, ev, park.imp (fun _ _ x => x.close),
        h_floor, h_next, h_corr, hc, hs, hcol, Classical.not_not.mp hU⟩)
  have h_value : c ≠ '&' ∧ c ≠ '!' ∧ c ≠ '*' := by rcases h_br with rfl | rfl <;> decide
  cases hP with
  | pendingDocStart _ _ _ ed h_doc h_floor h_next => exact .inr (h_park 0 (.docStart ed h_doc) h_floor h_next)
  | pendingProps _ _ sp_node sp_p n _ ev_o ev_p h_sep h_props h_route h_floor h_next _ _ _ h_tab =>
    exact .inr (h_park n (.props n sp_node sp_p ev_o ev_p h_sep h_props h_route h_value h_tab) h_floor h_next)
  | pendingBlock _ _ n _ _ h_close h_floor h_next => exact .inr (h_park (n + 1) (.block n _ h_close) h_floor h_next)
  | pendingMapValue _ _ n _ _ h_close h_floor h_next => exact .inr (h_park (n + 1) (.mapValue n _ h_close) h_floor h_next)
  | pendingKey _ _ n _ _ h_close h_floor h_next =>
    exact .inr (h_park (n + 1) (.mapValue n _ (fun _ _ h => h_close _ _ (.node _ _ _ _ _ h))) h_floor h_next)
  | pendingContent _ _ sp_g _ _ h_closable h_run _ h_off _ h_last =>
    exact .inr (.inr (.inl ⟨_, sp_g, h_corr, by rw [hS.events]; exact fun hn _ h => (h_closable hn _ h).close, h_run, h_off, h_last⟩))
  | pendingBlockContent _ _ sp_g _ _ _ h_closable _ h_run _ h_off _ h_last =>
    exact .inr (.inr (.inl ⟨_, sp_g, h_corr, by rw [hS.events]; exact fun hn _ h => (h_closable hn _ h).close, h_run, h_off, .inl h_last⟩))
  | noPending _ _ h_col h_nodoc h_nil h_dir _ =>
    subst h_nil
    refine absurd ⟨sp_gram, sp_block, sp_block, sp_flow, _, _, [], [], 0, h_stream, h_stack, h_flowT,
      h_pending, h_corr, hB, hS.stream, by simpa using h_tr, fun _ sb hsb0 => ?_⟩ hO
    obtain ⟨sp_prep, h_sep, hcorr_prep⟩ := preprocess_some_separate_lines_0 sc _ s_prep c h_corr h_col h_pre
    obtain rfl := ScannerSurfCorr_unique hsb0 hcorr_prep
    refine ⟨fun sp_tok evs hT sp_mid h_ssl => ?_, Nat.zero_le _⟩
    refine h_pop _ hsb0 _ _ ?_
    rw [pendLevels_nil (h_e h_dir)]
    exact .bottom _ _ (fun hd => by
      simpa using TLYamlStream.bareRoute h_nodoc sp_mid evs
        (.flowInBlock 0 .blockIn _ sb sp_tok sp_mid evs h_sep (.of_next (h_tn sb hsb0)) (.content _ _ _ _ _ hT) h_ssl) (hd _ h_corr))
  | pendingDocEnd _ _ _ h_marker h_line h_next h_dir _ =>
    refine absurd ⟨sp_gram, sp_block, sp_block, sp_flow, _, sp_blockT, ev_c, _, 0, h_stream, h_stack, h_flowT,
      h_pending, h_corr, hB, hS.stream, h_tr, fun _ sb hsb0 => ?_⟩ hO
    obtain ⟨sp_land, h_ssl_m, h_sep⟩ := docEnd_landing h_marker h_line h_next h_corr h_pre h_br hsb0
    refine ⟨fun sp_tok evs hT sp_mid h_ssl => ?_, Nat.zero_le _⟩
    refine h_pop _ hsb0 _ _ ?_
    rw [pendLevels_nil (h_e h_dir)]
    exact .bottom _ _ (fun hd => by
      simpa using TLYamlStream.suffixRoute hS.stream h_marker h_ssl_m sp_mid evs
        (.flowInBlock 0 .blockIn sp_land sb sp_tok sp_mid evs h_sep (.of_next (h_tn sb hsb0)) (.content _ _ _ _ _ hT) h_ssl)
        (docFree_read h_corr hsb0 hnb (sslComments_suffix h_ssl_m) (sepLines_shape h_sep) hd))

/-- **The base close of a flow node returns the frames' state** (item 652, the frames' twin of
`depth0_of_flowClosed`): the route frozen at the open takes the collection into the levels it was
opened over, which are the scanner's at the close (`h_lv`). -/
lemma frames0_of_flowClosed {sp_start : SurfPos} {s' : ScannerState} {ks : List FrameLevel}
    (hC : FlowClosedR (FlowFramesRoute sp_start ks) sp_start s') (h_lv : pendLevels s' = ks)
    (h_ls : s'.col = 0 → s'.simpleKeyAllowed = true) : TFrames0 sp_start s' := by
  obtain ⟨sp_base, sp_tok, sp_blockT, ev_c, ev_o, evs, m, hS, h_route, h_cnt, hct, h_gate, h_off, h_nodir, -, hb', h_fb, h_last⟩ := hC
  refine ⟨false, sp_blockT, sp_tok, ev_c, ev_o ++ evs, [], hS,
    .pendingContent sp_blockT sp_tok sp_tok ev_c _
      (fun _ sp_mid h_ssl => by
        rw [h_lv]; simpa [List.append_assoc] using (h_route sp_tok _ h_cnt sp_mid h_ssl).imp
          (fun _ _ y hd => y (h_fb _ hd)))
      (GStar.nil _) (fun _ => h_gate) h_off h_nodir (.inl h_last), hct, nofun, ?_, hb'.base, hb'.mono, h_ls⟩
  intro h
  rw [h_nodir] at h
  cases h

/-- No token stands at a negative column: the walk there answers no. -/
lemma walk_neg (ts : Array (Positioned YamlToken)) {k : Int} (hk : k < 0) :
    sameIndentSequenceOpen ts k = false := by
  have : ∀ n, sameIndentSequenceOpenLoop ts k n = false := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sameIndentSequenceOpenLoop, ih]
      have h1 : ((ts[n]!.pos.col : Int) == k) = false := by simp; omega
      have h2 : decide ((ts[n]!.pos.col : Int) ≤ k) = false := by simp; omega
      simp [h1, h2]
  exact this _

lemma scanFlowEntry_tokens {s s' : ScannerState} (h : scanFlowEntry s = .ok s') :
    s'.tokens = (s.emit .flowEntry).tokens := by
  unfold scanFlowEntry at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals (first
    | contradiction
    | (injection h with h_eq; subst h_eq
       simp [L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens]))

/-- A flow indicator writes one token that is no `-`, key or value. -/
lemma dispatchFlow_walk {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) (k : Int) :
    sameIndentSequenceOpen s'.tokens k = sameIndentSequenceOpen s.tokens k := by
  unfold scanNextToken_dispatchFlowIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · repeat' split at h
    all_goals first
      | cases h
      | (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h)
      | skip
    · simp [scanFlowSequenceStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens,
        ScannerState.emit, walk_push]
    · simp [scanFlowSequenceEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens,
        ScannerState.emit, walk_push]
    · simp [scanFlowMappingStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens,
        ScannerState.emit, walk_push]
    · simp [scanFlowMappingEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens,
        ScannerState.emit, walk_push]
    · rename_i hfe
      rw [scanFlowEntry_tokens hfe]
      simp [ScannerState.emit, walk_push]

open L4YAML.Proofs.ScannerPlainScalarValid (SimpleKeyPlaceholderInv) in
/-- `scanValuePrepare` inside a flow collection: the key it writes into its slot stands right of the
column, so the walk there is the one before. -/
lemma prepare_walk_flow {u : ScannerState} (hf : u.inFlow = true) (hph : SimpleKeyPlaceholderInv u)
    {k : Int} (hk : u.simpleKey.possible = true → k < (u.simpleKey.pos.col : Int)) :
    sameIndentSequenceOpen (scanValuePrepare u).tokens k = sameIndentSequenceOpen u.tokens k := by
  by_cases hp : u.simpleKey.possible = true
  · obtain ⟨h0, h1, hp0, hp1⟩ := hph hp
    have hk := hk hp
    unfold scanValuePrepare
    simp only [hp, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    show sameIndentSequenceOpen (u.tokens.setIfInBounds (u.simpleKey.tokenIndex + 1)
      ⟨u.simpleKey.pos, .key, u.simpleKey.pos⟩) k = _
    unfold sameIndentSequenceOpen
    rw [Array.size_setIfInBounds]
    refine walkLoop_congr _ fun j _ => ?_
    by_cases e1 : j = u.simpleKey.tokenIndex + 1
    · subst e1
      rw [L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_self h1, getElem!_pos u.tokens _ h1, hp1 h1]
      have hd : decide ((u.simpleKey.pos.col : Int) ≤ k) = false := by simp; omega
      show ((YamlToken.key == YamlToken.blockEntry) && _) = _ ∧
        (((YamlToken.key == YamlToken.key) || (YamlToken.key == YamlToken.value)) &&
          decide ((u.simpleKey.pos.col : Int) ≤ k)) = _
      rw [hd]
      exact ⟨rfl, rfl⟩
    · rw [L4YAML.Proofs.StreamAccum.setIfInBounds_getElem!_ne (Ne.symm e1)]
      exact ⟨rfl, rfl⟩
  · have hp' : u.simpleKey.possible = false := by simpa using hp
    unfold scanValuePrepare
    simp only [hp', hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

open L4YAML.Proofs.ScannerPlainScalarValid (SimpleKeyPlaceholderInv) in
/-- **The walk behind a flow `:`**: the key and the `.value` stand right of the column. -/
lemma scanValue_walk_flow {s t : ScannerState} (hv : scanValue s = .ok t) (hf : s.inFlow = true)
    (hph : SimpleKeyPlaceholderInv s) {k : Int} (hc : k < (s.col : Int))
    (hk : s.simpleKey.possible = true → k < (s.simpleKey.pos.col : Int)) :
    sameIndentSequenceOpen t.tokens k = sameIndentSequenceOpen s.tokens k := by
  obtain ⟨hcol, hind, hfl, hpos, -⟩ := L4YAML.Proofs.PreprocessIndentStable.scanValueClearKey_fields s
  have htok : (scanValueClearKey s).tokens = s.tokens :=
    (L4YAML.Proofs.StreamAccum.scanValueClearKey_sameLine_reads s).2.2.1
  have hpw := prepare_walk_flow (u := scanValueClearKey s) (k := k) (by rw [hfl]; exact hf)
    (fun hp => by
      have hke := clearKey_possible hp
      rw [hke] at hp
      have := hph hp
      rw [htok, hke]
      exact this)
    (fun hp => by
      have hke := clearKey_possible hp
      rw [hke] at hp ⊢
      exact hk hp)
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ hv]
  simp only [ScannerState.emit]
  rw [walk_push, hpw, htok]
  have hpc : ((scanValuePrepare (scanValueClearKey s)).currentPos.col : Int) = s.col := by
    have : (scanValuePrepare (scanValueClearKey s)).currentPos = (scanValueClearKey s).currentPos := by
      unfold scanValuePrepare pushMappingIndent
      repeat' split
      all_goals rfl
    rw [this, hpos]; rfl
  have hd : decide ((s.col : Int) ≤ k) = false := by simp; omega
  simp [hpc, hd]

/-- A `?` inside a flow collection writes one key token at the cursor. -/
lemma scanKey_walk_flow {s t : ScannerState} (hv : scanKey s = .ok t) (hf : s.inFlow = true)
    {k : Int} (hc : k < (s.col : Int)) :
    sameIndentSequenceOpen t.tokens k = sameIndentSequenceOpen s.tokens k := by
  rw [L4YAML.Proofs.DirectiveRuns.scanKey_tokens s t hv]
  simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ScannerState.emit]
  rw [walk_push]
  have hd : decide ((s.col : Int) ≤ k) = false := by simp; omega
  have hpc : (s.currentPos.col : Int) = s.col := rfl
  simp [hpc, hd]

/-- A structural dispatch that produces a state stands at column 0. -/
lemma structural_some_col {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural s c = .ok (some s')) : s.col = 0 := by
  unfold scanNextToken_dispatchStructural at h
  simp only [bind, pure, Pure.pure, Except.pure, Except.bind] at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first
    | contradiction
    | (have hc := ‹(s.col == 0 && atDocumentStart s) = true›
       simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1)
    | (have hc := ‹(s.col == 0 && atDocumentEnd s) = true›
       simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1)
    | (have hc := ‹(c == '%' && s.col == 0) = true›
       simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2)

/-- Inside a flow collection the block dispatcher takes `?` or `:`. -/
lemma dispatchBlock_flow_elim {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) (hf : s.inFlow = true) :
    scanKey s = .ok s' ∨ scanValue s = .ok s' := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, pure, Pure.pure, Except.pure, Except.bind, hf, Bool.not_true, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first
    | contradiction
    | exact .inl ‹_›
    | exact .inr ‹_›

/-- **`WalkKept` PAID at every step inside a flow collection** (item 735), off the scanner's bundle:
the levels stand still, the structural check puts the cursor right of the top level, and
`FlowKeyRight` puts there the key a `:` writes back into its slot. -/
lemma walkKept_of_flow_step {sc s' : ScannerState} (b : ScanBundle sc)
    (h_ok : scanNextToken sc = .ok (some s')) (h1 : 1 ≤ sc.flowLevel) : WalkKept sc s' := by
  have hin : sc.inFlow = true := inFlow_of_flowLevel_eq (by omega : sc.flowLevel = (sc.flowLevel - 1) + 1)
  have hind : s'.indents = sc.indents := L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow sc s' hin h_ok
  have core : ∀ k : Int, k ≤ sc.currentIndent →
      sameIndentSequenceOpen s'.tokens k = sameIndentSequenceOpen sc.tokens k := by
    intro k hk
    obtain ⟨sp, c, h_pre, ⟨r, h_r⟩, h_d⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h_ok
    have hfl : sp.flowLevel = sc.flowLevel :=
      L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel sc sp c h_pre
    have hinp : sp.inFlow = true := by unfold ScannerState.inFlow at hin ⊢; rw [hfl]; exact hin
    have hip : sp.currentIndent = sc.currentIndent := by
      simp [ScannerState.currentIndent, L4YAML.Proofs.FlowIndentStable.preprocess_indents_of_inFlow hin h_pre]
    have hright := L4YAML.Proofs.FlowKeyRight.structural_flow_right h_r hinp
    have hst : sp.simpleKeyStack = sc.simpleKeyStack :=
      L4YAML.Proofs.ScannerCorrectness.preprocess_preserves_simpleKeyStack sc sp c h_pre
    have hkey : sp.simpleKey.possible = true → k < (sp.simpleKey.pos.col : Int) := fun hp => by
      have := ((b.fkr.preprocess hin h_pre h_r) (by rw [hst, b.lkt.2.2]; exact h1)).1 hp
      omega
    have hph := (L4YAML.Proofs.ScannerPlainScalarValid.preprocess_preserves_AllKeysPlaceholderInv _ _ _ h_pre b.akpi).1
    rw [← L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk (k := k) h_pre]
    rcases h_d with h_d | ⟨sa, hsa, h_d⟩
    · have h0 := structural_some_col h_d
      rw [walk_neg _ (by omega), walk_neg _ (by omega)]
    · have hsa' : sa.tokens = sp.tokens ∧ sa.inFlow = true ∧ sa.col = sp.col ∧
          sa.simpleKey = sp.simpleKey := by
        rcases hsa with rfl | rfl
        · exact ⟨rfl, hinp, rfl, rfl⟩
        · exact ⟨rfl, hinp, rfl, rfl⟩
      obtain ⟨htk, hfa, hca, hka⟩ := hsa'
      rw [← htk]
      rcases h_d with h_d | h_d | h_d
      · exact dispatchFlow_walk h_d k
      · rcases dispatchBlock_flow_elim h_d hfa with hq | hv
        · exact scanKey_walk_flow hq hfa (by rw [hca]; omega)
        · exact scanValue_walk_flow hv hfa
            (fun hp => by rw [hka] at hp ⊢; rw [htk]; exact hph hp)
            (by rw [hca]; omega) (by rw [hka]; exact hkey)
      · exact L4YAML.Proofs.StreamAccum.ValueTail.content_walk h_d
  intro i h
  have hi : i < sc.indents.size := by rw [← hind]; exact h
  rw [if_pos hi]
  have hle : (s'.indents[i]).column ≤ sc.currentIndent := by
    have : s'.indents[i] ∈ sc.indents := by rw [← hind]; exact Array.getElem_mem h
    exact b.mono.le_currentIndent _ this
  unfold frameOf
  rw [core _ hle]

/-- A step inside a flow collection keeps the levels (`scanNextToken_indents_of_inFlow`). -/
lemma levelsOf_flow_step {sc s' : ScannerState} (h_ok : scanNextToken sc = .ok (some s'))
    (h1 : 1 ≤ sc.flowLevel) (h_kept : WalkKept sc s') : levelsOf s' = levelsOf sc :=
  levelsOf_kept (L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow sc s'
    (inFlow_of_flowLevel_eq (by omega : sc.flowLevel = (sc.flowLevel - 1) + 1)) h_ok) h_kept

/-- **The slot carried through a flow collection** (item 773): `ParkSlot` with its reservation floor,
from the base open to its close. -/
@[expose] def SlotHeld (sc0 s : ScannerState) (d : Nat) : Prop :=
  ParkSlot sc0 s d ∧ ParkFloor sc0 s d

/-- The slot's genesis: a base open at a column of the indentation stack, behind an offered run. -/
lemma SlotHeld.ofOpen {sc0 s' : ScannerState} {p : Positioned YamlToken}
    (htok : s'.tokens = sc0.tokens.push p) (hop : p.val.isFlowOpen = true)
    (hind : s'.indents = sc0.indents) (hflow : sc0.inFlow = false)
    (hcol : sc0.indents.any (fun e => e.column == (p.pos.col : Int)) = true)
    (hrun : SlotFace sc0.tokens) (hposs : s'.simpleKey.possible = false) : SlotHeld sc0 s' 0 :=
  ⟨ParkSlot.ofOpen htok hop hind hflow hcol hrun,
    KeyFloor.cleared hposs, fun i hlo hhi => absurd hhi (by omega)⟩

lemma SlotHeld.congr {sc0 s s' : ScannerState} {d : Nat} (h : SlotHeld sc0 s d)
    (htok : s'.tokens = s.tokens) (hind : s'.indents = s.indents)
    (hsk : s'.simpleKey = s.simpleKey) (hsks : s'.simpleKeyStack = s.simpleKeyStack) :
    SlotHeld sc0 s' d :=
  ⟨h.1.congr htok hind,
    h.2.step (Nat.le_of_eq (by rw [htok])) (fun j _ h1 h2 => by rw [htok]; exact ⟨h1, h2⟩) hsks
      (Or.inl ⟨by rw [hsk], by rw [hsk]⟩)⟩

lemma SlotHeld.pushInert {sc0 s s' : ScannerState} {d : Nat} {p : Positioned YamlToken}
    (h : SlotHeld sc0 s d) (htok : s'.tokens = s.tokens.push p)
    (ho : p.val.isFlowOpen = false) (hc : p.val.isFlowClose = false)
    (hind : s'.indents = s.indents) (hsks : s'.simpleKeyStack = s.simpleKeyStack)
    (hpend : (s'.simpleKey.possible = s.simpleKey.possible ∧
        s'.simpleKey.tokenIndex = s.simpleKey.tokenIndex) ∨ s'.simpleKey.possible = false) :
    SlotHeld sc0 s' d :=
  ⟨h.1.pushInert htok ho hc hind,
    h.2.step (by rw [htok]; simp) (fun j hj h1 h2 => by
      rw [htok, push_getElem!_below j hj]; exact ⟨h1, h2⟩) hsks hpend⟩

lemma SlotHeld.preprocess {sc0 sc s_prep : ScannerState} {c : Char} {d : Nat}
    (h : SlotHeld sc0 sc d) (h_flow : sc.inFlow = true)
    (hpre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) : SlotHeld sc0 s_prep d := by
  have hfl : 0 < sc.flowLevel := by
    unfold ScannerState.inFlow at h_flow; simpa using h_flow
  have hind := FlowIndentStable.preprocess_indents_of_inFlow h_flow hpre
  have hsks := ScannerCorrectness.preprocess_preserves_simpleKeyStack sc s_prep c hpre
  rcases preprocess_floor_cases hfl hpre with ⟨htok, hsk⟩ | ⟨p, hph, htok, hidx⟩
  · exact h.congr htok hind hsk hsks
  · have ho : p.val.isFlowOpen = false := by rw [hph]; rfl
    have hc : p.val.isFlowClose = false := by rw [hph]; rfl
    exact ⟨(h.1.pushInert (s' := { sc with tokens := sc.tokens.push p }) rfl ho hc rfl).pushInert
        htok ho hc hind, h.2.save h.1.toParkCore.size_lt ho hc htok hsks hidx⟩

/-- A held slot never closes clear: at the base close §8.1's floor or §9.2's dangler reads `some`
(`ParkSlot.underIndented_eq`, `ParkSlot.dangling_fires`). -/
lemma SlotHeld.not_parkClear {sc0 s_bc s_cl : ScannerState} {p : Positioned YamlToken}
    (h : SlotHeld sc0 s_bc 0) (htok : s_cl.tokens = s_bc.tokens.push p)
    (hcl : p.val.isFlowClose = true) (hind : s_cl.indents = s_bc.indents)
    (hflow : s_cl.inFlow = false) : ¬ ParkClear s_cl := by
  rintro ⟨hnd, hui⟩
  have hs := h.1
  have hph : p.val ≠ .placeholder := by
    cases hv : p.val <;> simp_all [YamlToken.isFlowClose]
  have hpre : ∀ j, j < s_bc.tokens.size → s_cl.tokens[j]! = s_bc.tokens[j]! :=
    fun j hj => by rw [htok, push_getElem!_below j hj]
  have hlast : prevRealIdx? s_cl.tokens s_cl.tokens.size = some s_bc.tokens.size := by
    rw [htok, Array.size_push]; exact prevRealIdx?_push_top hph
  have hclose : s_cl.tokens[s_bc.tokens.size]!.val.isFlowClose = true := by
    rw [htok, push_getElem!_top]; exact hcl
  have hbelow : ∀ j, j < sc0.tokens.size → s_cl.tokens[j]! = sc0.tokens[j]! :=
    fun j hj => (hpre j (Nat.lt_of_lt_of_le hj hs.toParkCore.size_le)).trans (hs.below j hj)
  have hst : propsRunStart s_cl.tokens sc0.tokens.size
      = propsRunStart sc0.tokens sc0.tokens.size :=
    propsRunStart_congr_below hbelow (Nat.le_refl _)
  have hprev : prevRealIdx? s_cl.tokens (propsRunStart sc0.tokens sc0.tokens.size)
      = prevRealIdx? sc0.tokens (propsRunStart sc0.tokens sc0.tokens.size) :=
    prevRealIdx?_congr_below hbelow _ (propsRunStart_le _ _)
  rcases hs.slotRun with hrun | ⟨j, hj, hjo⟩
  · by_cases hoff : ∃ j, prevRealIdx? s_cl.tokens sc0.tokens.size = some j ∧
        s_cl.tokens[j]!.val.offersNodeSlot = true
    · obtain ⟨j, hj, hjo⟩ := hoff
      have := hs.underIndented_eq hpre hind hflow hlast hclose
        ⟨j, by rw [hst, hrun]; exact hj, hjo⟩
      rw [hui] at this; cases this
    · have := hs.dangling_fires hpre hind hflow hlast hclose (by rw [hst, hrun])
        (fun j hj => by
          cases hv : s_cl.tokens[j]!.val.offersNodeSlot
          · rfl
          · exact absurd ⟨j, hj, hv⟩ hoff)
      rw [hnd] at this; cases this
  · have hjlt : j < sc0.tokens.size :=
      Nat.lt_of_lt_of_le (prevRealIdx?_lt hj) (propsRunStart_le _ _)
    have := hs.underIndented_eq hpre hind hflow hlast hclose
      ⟨j, by rw [hst, hprev]; exact hj, by rw [hbelow j hjlt]; exact hjo⟩
    rw [hui] at this; cases this

/-- **One scanner step inside a flow collection carries the slot** (item 773): held at the new depth,
or the base close is not `ParkClear`. -/
lemma slotHeld_of_flow_step {sc0 sc s' : ScannerState}
    (h_ok : scanNextToken sc = .ok (some s')) (h1 : 1 ≤ sc.flowLevel)
    (h_ad : sc.allowDirectives = false) (h : SlotHeld sc0 sc (sc.flowLevel - 1)) :
    (1 ≤ s'.flowLevel → SlotHeld sc0 s' (s'.flowLevel - 1)) ∧
      (s'.flowLevel = 0 → ¬ ParkClear s') := by
  have hin : sc.inFlow = true :=
    inFlow_of_flowLevel_eq (by omega : sc.flowLevel = (sc.flowLevel - 1) + 1)
  obtain ⟨sp, c, h_pre, -, h_d⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h_ok
  have hfl : sp.flowLevel = sc.flowLevel := preprocess_preserves_flowLevel sc sp c h_pre
  have hinp : sp.inFlow = true := by unfold ScannerState.inFlow at hin ⊢; rw [hfl]; exact hin
  have hp := h.preprocess hin h_pre
  rcases h_d with h_d | ⟨sa, hsa, h_d⟩
  · exact absurd h_d (L4YAML.Proofs.ScannerAllowDirectives.dispatchStructural_inFlow_no_success
      sp s' c hinp (by
        rw [L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives sc sp c h_pre]
        exact h_ad))
  have hfa : sa.flowLevel = sc.flowLevel := by rcases hsa with rfl | rfl <;> exact hfl
  have hina : sa.inFlow = true := by rcases hsa with rfl | rfl <;> exact hinp
  have ha : SlotHeld sc0 sa (sa.flowLevel - 1) := by
    rw [hfa]; rcases hsa with rfl | rfl
    · exact hp
    · exact hp.congr rfl rfl rfl rfl
  have keep : s'.flowLevel = sa.flowLevel → SlotHeld sc0 s' (sa.flowLevel - 1) →
      (1 ≤ s'.flowLevel → SlotHeld sc0 s' (s'.flowLevel - 1)) ∧
        (s'.flowLevel = 0 → ¬ ParkClear s') := fun e hh =>
    ⟨fun _ => by rw [e]; exact hh, fun h0 => by omega⟩
  have opn : ∀ {p : Positioned YamlToken}, s'.flowLevel = sa.flowLevel + 1 →
      s'.tokens = sa.tokens.push p → p.val.isFlowOpen = true → s'.indents = sa.indents →
      s'.simpleKeyStack = sa.simpleKeyStack.push sa.simpleKey → s'.simpleKey.possible = false →
      (1 ≤ s'.flowLevel → SlotHeld sc0 s' (s'.flowLevel - 1)) ∧
        (s'.flowLevel = 0 → ¬ ParkClear s') := fun e htok hop hind hsks hposs =>
    ⟨fun _ => by
      have : s'.flowLevel - 1 = (sa.flowLevel - 1) + 1 := by omega
      rw [this]
      exact ⟨ha.1.pushOpen htok hop hind, ha.2.pushOpen htok hsks hposs⟩, fun h0 => by omega⟩
  have cls : ∀ {p : Positioned YamlToken}, s'.flowLevel = sa.flowLevel - 1 →
      s'.tokens = sa.tokens.push p → p.val.isFlowClose = true → s'.indents = sa.indents →
      s'.simpleKeyStack = sa.simpleKeyStack.pop →
      s'.simpleKey = sa.simpleKeyStack.back?.getD {} →
      (1 ≤ s'.flowLevel → SlotHeld sc0 s' (s'.flowLevel - 1)) ∧
        (s'.flowLevel = 0 → ¬ ParkClear s') := fun e htok hcl hind hsks hsk =>
    ⟨fun h1' => by
      have : sa.flowLevel - 1 = (s'.flowLevel - 1) + 1 := by omega
      rw [this] at ha
      exact ⟨ha.1.pushClose htok hcl hind, ha.2.pushClose htok hsks hsk⟩, fun h0 => by
      have : sa.flowLevel - 1 = 0 := by omega
      rw [this] at ha
      exact ha.not_parkClear htok hcl hind (by unfold ScannerState.inFlow; simp [h0])⟩
  rcases h_d with h_d | h_d | h_d
  · unfold scanNextToken_dispatchFlowIndicators at h_d
    simp only [bind, Except.bind, pure, Except.pure] at h_d
    split at h_d
    · cases h_d
    · repeat' split at h_d
      all_goals first
        | cases h_d
        | (simp only [Except.ok.injEq, Option.some.injEq] at h_d; subst h_d)
        | skip
      · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel sa)
          (scanFlowSequenceStart_tokens sa) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowSequenceStart_preserves_indents sa)
          (ScannerCorrectness.scanFlowSequenceStart_stack_pushed sa)
          (ScannerCorrectness.scanFlowSequenceStart_simpleKey_cleared sa)
      · exact cls (L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos sa (by omega))
          (scanFlowSequenceEnd_tokens sa) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowSequenceEnd_preserves_indents sa)
          (ScannerCorrectness.scanFlowSequenceEnd_stack_popped sa)
          (ScannerCorrectness.scanFlowSequenceEnd_simpleKey_restored sa)
      · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel sa)
          (scanFlowMappingStart_tokens sa) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowMappingStart_preserves_indents sa)
          (ScannerCorrectness.scanFlowMappingStart_stack_pushed sa)
          (ScannerCorrectness.scanFlowMappingStart_simpleKey_cleared sa)
      · exact cls (L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos sa (by omega))
          (scanFlowMappingEnd_tokens sa) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowMappingEnd_preserves_indents sa)
          (ScannerCorrectness.scanFlowMappingEnd_stack_popped sa)
          (ScannerCorrectness.scanFlowMappingEnd_simpleKey_restored sa)
      · rename_i hfe
        exact keep (ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ hfe)
          (ha.pushInert (scanFlowEntry_tokens hfe) rfl rfl
            (L4YAML.Proofs.FlowIndentStable.scanFlowEntry_preserves_indents hfe)
            (ScannerCorrectness.scanFlowEntry_preserves_simpleKeyStack _ _ hfe)
            (Or.inr (ScannerCorrectness.scanFlowEntry_clears_simpleKey _ _ hfe)))
  · rcases dispatchBlock_flow_elim h_d hina with hq | hv
    · exact keep (ScannerCorrectness.scanKey_preserves_flowLevel _ _ hq)
        (ha.pushInert (scanKey_inFlow_tokens hina hq) rfl rfl
          (L4YAML.Proofs.FlowIndentStable.scanKey_indents_of_inFlow hina hq)
          (ScannerCorrectness.scanKey_preserves_simpleKeyStack sa s' hq)
          (Or.inr (ScannerCorrectness.scanKey_clears_simpleKey sa s' hq)))
    · have hind := L4YAML.Proofs.FlowIndentStable.scanValue_indents_of_inFlow hina hv
      have hsks := (scanValue_inFlow_facts hina hv).2.2.2.2.1
      have hposs := (scanValue_inFlow_facts hina hv).2.2.2.1
      refine keep (ScannerCorrectness.scanValue_preserves_flowLevel _ _ hv) ?_
      rcases scanValue_inFlow_tokens_shape hina hv with ⟨q, hq, htok⟩ | ⟨hp', v, q, hv', hq, htok⟩
      · exact ha.pushInert htok (by rw [hq]; rfl) (by rw [hq]; rfl) hind hsks (Or.inr hposs)
      · exact ⟨ha.1.rewriteKey ha.2.pending hp' htok (by rw [hv']; rfl) (by rw [hv']; rfl)
            (by rw [hq]; rfl) (by rw [hq]; rfl) hind,
          ha.2.rewriteKey htok (by rw [hv']; rfl) (by rw [hv']; rfl) hsks hposs⟩
  · obtain ⟨tk, htk, htok⟩ := dispatchContent_tokens_push_node h_d
    have hnb : tk.isFlowOpen = false ∧ tk.isFlowClose = false := by
      rcases htk with h1 | h1 <;> cases tk <;>
        simp_all [YamlToken.isNodeBody, YamlToken.isNodeProperty,
                  YamlToken.isFlowOpen, YamlToken.isFlowClose]
    exact keep (ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h_d)
      (ha.pushInert htok hnb.1 hnb.2
        (L4YAML.Proofs.FlowIndentStable.dispatchContent_preserves_indents hina h_d)
        (ScannerCorrectness.dispatchContent_preserves_simpleKeyStack sa c s' h_d)
        (dispatchContent_pending_cases h_d))
/-- The park behind a property the scanner reads as dangling (item 810): `ParkAnchor` with the park's
own §9.2 verdict. -/
@[expose] def AnchorPark (sc0 s : ScannerState) (d : Nat) : Prop :=
  ParkAnchor sc0 s d ∧ danglingNodePos? sc0 ≠ none

lemma AnchorPark.toParkCore {sc0 s : ScannerState} {d : Nat} (h : AnchorPark sc0 s d) : ParkCore sc0 s d :=
  h.1.toParkCore
lemma AnchorPark.congr {sc0 s s' : ScannerState} {d : Nat} (h : AnchorPark sc0 s d)
    (htok : s'.tokens = s.tokens) (hind : s'.indents = s.indents) : AnchorPark sc0 s' d :=
  ⟨h.1.congr htok hind, h.2⟩
lemma AnchorPark.pushInert {sc0 s s' : ScannerState} {d : Nat} {p : Positioned YamlToken}
    (h : AnchorPark sc0 s d) (htok : s'.tokens = s.tokens.push p)
    (ho : p.val.isFlowOpen = false) (hc : p.val.isFlowClose = false)
    (hind : s'.indents = s.indents) : AnchorPark sc0 s' d :=
  ⟨h.1.pushInert htok ho hc hind, h.2⟩
lemma AnchorPark.pushOpen {sc0 s s' : ScannerState} {d : Nat} {p : Positioned YamlToken}
    (h : AnchorPark sc0 s d) (htok : s'.tokens = s.tokens.push p)
    (hop : p.val.isFlowOpen = true) (hind : s'.indents = s.indents) : AnchorPark sc0 s' (d + 1) :=
  ⟨h.1.pushOpen htok hop hind, h.2⟩
lemma AnchorPark.pushClose {sc0 s s' : ScannerState} {d : Nat} {p : Positioned YamlToken}
    (h : AnchorPark sc0 s (d + 1)) (htok : s'.tokens = s.tokens.push p)
    (hcl : p.val.isFlowClose = true) (hind : s'.indents = s.indents) : AnchorPark sc0 s' d :=
  ⟨h.1.pushClose htok hcl hind, h.2⟩
lemma AnchorPark.rewriteKey {sc0 s s' : ScannerState} {d : Nat} {v q : Positioned YamlToken}
    (h : AnchorPark sc0 s d) (hfl : KeyFloor s.tokens sc0.tokens.size s.simpleKey)
    (hposs : s.simpleKey.possible = true)
    (htok : s'.tokens = (s.tokens.setIfInBounds (s.simpleKey.tokenIndex + 1) v).push q)
    (hv : v.val.isFlowOpen = false) (hv' : v.val.isFlowClose = false)
    (hq : q.val.isFlowOpen = false) (hq' : q.val.isFlowClose = false)
    (hind : s'.indents = s.indents) : AnchorPark sc0 s' d :=
  ⟨h.1.rewriteKey hfl hposs htok hv hv' hq hq' hind, h.2⟩

/-- **The dangling property's park carried through a flow collection** (item 810, `SlotHeld`'s twin):
`AnchorPark` with its reservation floor, from the base open to its close. -/
@[expose] def AnchorHeld (sc0 s : ScannerState) (d : Nat) : Prop :=
  AnchorPark sc0 s d ∧ ParkFloor sc0 s d

/-- The anchor's genesis: a base open behind a property the scanner reads as dangling, mid-line. -/
lemma AnchorHeld.ofOpen {sc0 s' : ScannerState} {p : Positioned YamlToken}
    (htok : s'.tokens = sc0.tokens.push p) (hop : p.val.isFlowOpen = true)
    (hind : s'.indents = sc0.indents) (hflow : sc0.inFlow = false)
    (hprop : ∃ k, prevRealIdx? sc0.tokens sc0.tokens.size = some k ∧
      sc0.tokens[k]!.val.isNodeProperty = true)
    (hska : sc0.simpleKeyAllowed = false) (hd : danglingNodePos? sc0 ≠ none)
    (hposs : s'.simpleKey.possible = false) : AnchorHeld sc0 s' 0 :=
  ⟨⟨ParkAnchor.ofOpen htok hop hind hflow hprop hska, hd⟩,
    KeyFloor.cleared hposs, fun i hlo hhi => absurd hhi (by omega)⟩

lemma AnchorHeld.congr {sc0 s s' : ScannerState} {d : Nat} (h : AnchorHeld sc0 s d)
    (htok : s'.tokens = s.tokens) (hind : s'.indents = s.indents)
    (hsk : s'.simpleKey = s.simpleKey) (hsks : s'.simpleKeyStack = s.simpleKeyStack) :
    AnchorHeld sc0 s' d :=
  ⟨h.1.congr htok hind,
    h.2.step (Nat.le_of_eq (by rw [htok])) (fun j _ h1 h2 => by rw [htok]; exact ⟨h1, h2⟩) hsks
      (Or.inl ⟨by rw [hsk], by rw [hsk]⟩)⟩

lemma AnchorHeld.pushInert {sc0 s s' : ScannerState} {d : Nat} {p : Positioned YamlToken}
    (h : AnchorHeld sc0 s d) (htok : s'.tokens = s.tokens.push p)
    (ho : p.val.isFlowOpen = false) (hc : p.val.isFlowClose = false)
    (hind : s'.indents = s.indents) (hsks : s'.simpleKeyStack = s.simpleKeyStack)
    (hpend : (s'.simpleKey.possible = s.simpleKey.possible ∧
        s'.simpleKey.tokenIndex = s.simpleKey.tokenIndex) ∨ s'.simpleKey.possible = false) :
    AnchorHeld sc0 s' d :=
  ⟨h.1.pushInert htok ho hc hind,
    h.2.step (by rw [htok]; simp) (fun j hj h1 h2 => by
      rw [htok, push_getElem!_below j hj]; exact ⟨h1, h2⟩) hsks hpend⟩

lemma AnchorHeld.preprocess {sc0 sc s_prep : ScannerState} {c : Char} {d : Nat}
    (h : AnchorHeld sc0 sc d) (h_flow : sc.inFlow = true)
    (hpre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) : AnchorHeld sc0 s_prep d := by
  have hfl : 0 < sc.flowLevel := by
    unfold ScannerState.inFlow at h_flow; simpa using h_flow
  have hind := FlowIndentStable.preprocess_indents_of_inFlow h_flow hpre
  have hsks := ScannerCorrectness.preprocess_preserves_simpleKeyStack sc s_prep c hpre
  rcases preprocess_floor_cases hfl hpre with ⟨htok, hsk⟩ | ⟨p, hph, htok, hidx⟩
  · exact h.congr htok hind hsk hsks
  · have ho : p.val.isFlowOpen = false := by rw [hph]; rfl
    have hc : p.val.isFlowClose = false := by rw [hph]; rfl
    exact ⟨(h.1.pushInert (s' := { sc with tokens := sc.tokens.push p }) rfl ho hc rfl).pushInert
        htok ho hc hind, h.2.save h.1.toParkCore.size_lt ho hc htok hsks hidx⟩

/-- A held anchor never closes clear: at the base close §9.2's dangler reads the park's
(`ParkAnchor.dangling_eq`). -/
lemma AnchorHeld.not_parkClear {sc0 s_bc s_cl : ScannerState} {p : Positioned YamlToken}
    (h : AnchorHeld sc0 s_bc 0) (htok : s_cl.tokens = s_bc.tokens.push p)
    (hcl : p.val.isFlowClose = true) (hind : s_cl.indents = s_bc.indents)
    (hflow : s_cl.inFlow = false) : ¬ ParkClear s_cl := by
  rintro ⟨hnd, -⟩
  have hph : p.val ≠ .placeholder := by
    cases hv : p.val <;> simp_all [YamlToken.isFlowClose]
  have hpre : ∀ j, j < s_bc.tokens.size → s_cl.tokens[j]! = s_bc.tokens[j]! :=
    fun j hj => by rw [htok, push_getElem!_below j hj]
  have hlast : prevRealIdx? s_cl.tokens s_cl.tokens.size = some s_bc.tokens.size := by
    rw [htok, Array.size_push]; exact prevRealIdx?_push_top hph
  have hclose : s_cl.tokens[s_bc.tokens.size]!.val.isFlowClose = true := by
    rw [htok, push_getElem!_top]; exact hcl
  exact h.1.2 ((h.1.1.dangling_eq hpre hind hflow hlast hclose).symm.trans hnd)

/-- **One scanner step inside a flow collection carries the anchor** (item 810): held at the new depth,
or the base close is not `ParkClear`. -/
lemma anchorHeld_of_flow_step {sc0 sc s' : ScannerState}
    (h_ok : scanNextToken sc = .ok (some s')) (h1 : 1 ≤ sc.flowLevel)
    (h_ad : sc.allowDirectives = false) (h : AnchorHeld sc0 sc (sc.flowLevel - 1)) :
    (1 ≤ s'.flowLevel → AnchorHeld sc0 s' (s'.flowLevel - 1)) ∧
      (s'.flowLevel = 0 → ¬ ParkClear s') := by
  have hin : sc.inFlow = true :=
    inFlow_of_flowLevel_eq (by omega : sc.flowLevel = (sc.flowLevel - 1) + 1)
  obtain ⟨sp, c, h_pre, -, h_d⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h_ok
  have hfl : sp.flowLevel = sc.flowLevel := preprocess_preserves_flowLevel sc sp c h_pre
  have hinp : sp.inFlow = true := by unfold ScannerState.inFlow at hin ⊢; rw [hfl]; exact hin
  have hp := h.preprocess hin h_pre
  rcases h_d with h_d | ⟨sa, hsa, h_d⟩
  · exact absurd h_d (L4YAML.Proofs.ScannerAllowDirectives.dispatchStructural_inFlow_no_success
      sp s' c hinp (by
        rw [L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives sc sp c h_pre]
        exact h_ad))
  have hfa : sa.flowLevel = sc.flowLevel := by rcases hsa with rfl | rfl <;> exact hfl
  have hina : sa.inFlow = true := by rcases hsa with rfl | rfl <;> exact hinp
  have ha : AnchorHeld sc0 sa (sa.flowLevel - 1) := by
    rw [hfa]; rcases hsa with rfl | rfl
    · exact hp
    · exact hp.congr rfl rfl rfl rfl
  have keep : s'.flowLevel = sa.flowLevel → AnchorHeld sc0 s' (sa.flowLevel - 1) →
      (1 ≤ s'.flowLevel → AnchorHeld sc0 s' (s'.flowLevel - 1)) ∧
        (s'.flowLevel = 0 → ¬ ParkClear s') := fun e hh =>
    ⟨fun _ => by rw [e]; exact hh, fun h0 => by omega⟩
  have opn : ∀ {p : Positioned YamlToken}, s'.flowLevel = sa.flowLevel + 1 →
      s'.tokens = sa.tokens.push p → p.val.isFlowOpen = true → s'.indents = sa.indents →
      s'.simpleKeyStack = sa.simpleKeyStack.push sa.simpleKey → s'.simpleKey.possible = false →
      (1 ≤ s'.flowLevel → AnchorHeld sc0 s' (s'.flowLevel - 1)) ∧
        (s'.flowLevel = 0 → ¬ ParkClear s') := fun e htok hop hind hsks hposs =>
    ⟨fun _ => by
      have : s'.flowLevel - 1 = (sa.flowLevel - 1) + 1 := by omega
      rw [this]
      exact ⟨ha.1.pushOpen htok hop hind, ha.2.pushOpen htok hsks hposs⟩, fun h0 => by omega⟩
  have cls : ∀ {p : Positioned YamlToken}, s'.flowLevel = sa.flowLevel - 1 →
      s'.tokens = sa.tokens.push p → p.val.isFlowClose = true → s'.indents = sa.indents →
      s'.simpleKeyStack = sa.simpleKeyStack.pop →
      s'.simpleKey = sa.simpleKeyStack.back?.getD {} →
      (1 ≤ s'.flowLevel → AnchorHeld sc0 s' (s'.flowLevel - 1)) ∧
        (s'.flowLevel = 0 → ¬ ParkClear s') := fun e htok hcl hind hsks hsk =>
    ⟨fun h1' => by
      have : sa.flowLevel - 1 = (s'.flowLevel - 1) + 1 := by omega
      rw [this] at ha
      exact ⟨ha.1.pushClose htok hcl hind, ha.2.pushClose htok hsks hsk⟩, fun h0 => by
      have : sa.flowLevel - 1 = 0 := by omega
      rw [this] at ha
      exact ha.not_parkClear htok hcl hind (by unfold ScannerState.inFlow; simp [h0])⟩
  rcases h_d with h_d | h_d | h_d
  · unfold scanNextToken_dispatchFlowIndicators at h_d
    simp only [bind, Except.bind, pure, Except.pure] at h_d
    split at h_d
    · cases h_d
    · repeat' split at h_d
      all_goals first
        | cases h_d
        | (simp only [Except.ok.injEq, Option.some.injEq] at h_d; subst h_d)
        | skip
      · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel sa)
          (scanFlowSequenceStart_tokens sa) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowSequenceStart_preserves_indents sa)
          (ScannerCorrectness.scanFlowSequenceStart_stack_pushed sa)
          (ScannerCorrectness.scanFlowSequenceStart_simpleKey_cleared sa)
      · exact cls (L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos sa (by omega))
          (scanFlowSequenceEnd_tokens sa) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowSequenceEnd_preserves_indents sa)
          (ScannerCorrectness.scanFlowSequenceEnd_stack_popped sa)
          (ScannerCorrectness.scanFlowSequenceEnd_simpleKey_restored sa)
      · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel sa)
          (scanFlowMappingStart_tokens sa) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowMappingStart_preserves_indents sa)
          (ScannerCorrectness.scanFlowMappingStart_stack_pushed sa)
          (ScannerCorrectness.scanFlowMappingStart_simpleKey_cleared sa)
      · exact cls (L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos sa (by omega))
          (scanFlowMappingEnd_tokens sa) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowMappingEnd_preserves_indents sa)
          (ScannerCorrectness.scanFlowMappingEnd_stack_popped sa)
          (ScannerCorrectness.scanFlowMappingEnd_simpleKey_restored sa)
      · rename_i hfe
        exact keep (ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ hfe)
          (ha.pushInert (scanFlowEntry_tokens hfe) rfl rfl
            (L4YAML.Proofs.FlowIndentStable.scanFlowEntry_preserves_indents hfe)
            (ScannerCorrectness.scanFlowEntry_preserves_simpleKeyStack _ _ hfe)
            (Or.inr (ScannerCorrectness.scanFlowEntry_clears_simpleKey _ _ hfe)))
  · rcases dispatchBlock_flow_elim h_d hina with hq | hv
    · exact keep (ScannerCorrectness.scanKey_preserves_flowLevel _ _ hq)
        (ha.pushInert (scanKey_inFlow_tokens hina hq) rfl rfl
          (L4YAML.Proofs.FlowIndentStable.scanKey_indents_of_inFlow hina hq)
          (ScannerCorrectness.scanKey_preserves_simpleKeyStack sa s' hq)
          (Or.inr (ScannerCorrectness.scanKey_clears_simpleKey sa s' hq)))
    · have hind := L4YAML.Proofs.FlowIndentStable.scanValue_indents_of_inFlow hina hv
      have hsks := (scanValue_inFlow_facts hina hv).2.2.2.2.1
      have hposs := (scanValue_inFlow_facts hina hv).2.2.2.1
      refine keep (ScannerCorrectness.scanValue_preserves_flowLevel _ _ hv) ?_
      rcases scanValue_inFlow_tokens_shape hina hv with ⟨q, hq, htok⟩ | ⟨hp', v, q, hv', hq, htok⟩
      · exact ha.pushInert htok (by rw [hq]; rfl) (by rw [hq]; rfl) hind hsks (Or.inr hposs)
      · exact ⟨ha.1.rewriteKey ha.2.pending hp' htok (by rw [hv']; rfl) (by rw [hv']; rfl)
            (by rw [hq]; rfl) (by rw [hq]; rfl) hind,
          ha.2.rewriteKey htok (by rw [hv']; rfl) (by rw [hv']; rfl) hsks hposs⟩
  · obtain ⟨tk, htk, htok⟩ := dispatchContent_tokens_push_node h_d
    have hnb : tk.isFlowOpen = false ∧ tk.isFlowClose = false := by
      rcases htk with h1 | h1 <;> cases tk <;>
        simp_all [YamlToken.isNodeBody, YamlToken.isNodeProperty,
                  YamlToken.isFlowOpen, YamlToken.isFlowClose]
    exact keep (ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h_d)
      (ha.pushInert htok hnb.1 hnb.2
        (L4YAML.Proofs.FlowIndentStable.dispatchContent_preserves_indents hina h_d)
        (ScannerCorrectness.dispatchContent_preserves_simpleKeyStack sa c s' h_d)
        (dispatchContent_pending_cases h_d))
/-- **The base open stands on a slot** (item 775): its column is one of the stack's and the run in
front of it is `SlotFace`'s; `SlotHeld.ofOpen`'s two premises, read off the step's two states. -/
@[expose] def SlotStand (s_prep s' : ScannerState) : Prop :=
  s_prep.indents.any (fun e => e.column == (s'.tokens[s_prep.tokens.size]!.pos.col : Int)) = true ∧
    SlotFace s_prep.tokens

/-- **The base open stands behind a property the scanner reads as dangling** (item 810;
`a: b⏎&x [c]: d`), mid-line: `AnchorHeld.ofOpen`'s premises, read off the landing. -/
@[expose] def PropOpen (s_prep : ScannerState) : Prop :=
  (∃ k, prevRealIdx? s_prep.tokens s_prep.tokens.size = some k ∧
      s_prep.tokens[k]!.val.isNodeProperty = true) ∧
    s_prep.simpleKeyAllowed = false ∧ danglingNodePos? s_prep ≠ none

/-- **The base open is a key only** (items 775, 810): on a slot, or behind a dangling property. -/
@[expose] def SlotOpen (s_prep s' : ScannerState) : Prop :=
  SlotStand s_prep s' ∨ PropOpen s_prep

/-- **The fold's state inside a flow collection that is a key only** (items 775, 810): no route
frozen, the slot or the dangling property's park held from the base open; its base close is not
`ParkClear`. -/
@[expose] def FlowKeyOnly (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  FlowInvR (fun _ _ _ => True) sp_start sc ∧
    ∃ sc0, SlotHeld sc0 sc (sc.flowLevel - 1) ∨ AnchorHeld sc0 sc (sc.flowLevel - 1)

/-- What a base open leaves owed (item 775): behind a finished node or under the park's floor, and
on no slot. -/
@[expose] def OpenOwed (sp_start : SurfPos) (sc s' : ScannerState) : Prop :=
  (OpenFinished sp_start sc ∨
      ∃ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) ∧ OpenUnderRun sp_start sc s_prep c) ∧
    ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ¬ SlotOpen s_prep s'

/-- The base open on a slot holds it. -/
lemma slotHeld_of_open {sc s_prep s' : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) (hs : SlotStand s_prep s') :
    SlotHeld s_prep s' (s'.flowLevel - 1) := by
  obtain ⟨sp, c', h_pre', -, h_d⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h_ok
  rw [h_pre] at h_pre'
  simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h_pre'
  obtain ⟨rfl, rfl⟩ := h_pre'
  have hfl : s_prep.flowLevel = 0 := (preprocess_preserves_flowLevel sc s_prep c h_pre).trans h0
  have hnf : s_prep.inFlow = false := by unfold ScannerState.inFlow; simp [hfl]
  rcases h_d with h_d | ⟨sa, hsa, h_d⟩
  · have := ScannerCorrectness.dispatchStructural_preserves_flowLevel _ _ _ h_d
    omega
  have hfa : sa.flowLevel = 0 := by rcases hsa with rfl | rfl <;> exact hfl
  have hta : sa.tokens = s_prep.tokens := by rcases hsa with rfl | rfl <;> rfl
  have hia : sa.indents = s_prep.indents := by rcases hsa with rfl | rfl <;> rfl
  have opn : ∀ {p : Positioned YamlToken}, s'.flowLevel = sa.flowLevel + 1 →
      s'.tokens = sa.tokens.push p → p.val.isFlowOpen = true → s'.indents = sa.indents →
      s'.simpleKey.possible = false → SlotHeld s_prep s' (s'.flowLevel - 1) := fun e htok hop hind hposs => by
    have : s'.flowLevel - 1 = 0 := by omega
    rw [this]
    rw [hta] at htok
    refine SlotHeld.ofOpen htok hop (hind.trans hia) hnf ?_ hs.2 hposs
    have := hs.1
    rwa [htok, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push_size] at this
  rcases h_d with h_d | h_d | h_d
  · have hc := flow_dispatch_bracket h_d hfa
    unfold scanNextToken_dispatchFlowIndicators at h_d
    simp only [bind, Except.bind, pure, Except.pure] at h_d
    split at h_d
    · cases h_d
    · repeat' split at h_d
      all_goals first
        | cases h_d
        | (simp only [Except.ok.injEq, Option.some.injEq] at h_d; subst h_d)
        | skip
      · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel sa)
          (scanFlowSequenceStart_tokens sa) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowSequenceStart_preserves_indents sa)
          (ScannerCorrectness.scanFlowSequenceStart_simpleKey_cleared sa)
      · rcases hc with rfl | rfl <;> simp_all
      · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel sa)
          (scanFlowMappingStart_tokens sa) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowMappingStart_preserves_indents sa)
          (ScannerCorrectness.scanFlowMappingStart_simpleKey_cleared sa)
      · rcases hc with rfl | rfl <;> simp_all
      · rcases hc with rfl | rfl <;> simp_all
  · have := ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ h_d
    omega
  · have := ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h_d
    omega

/-- The base open behind a dangling property holds its park (item 810). -/
lemma anchorHeld_of_open {sc s_prep s' : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) (hs : PropOpen s_prep) :
    AnchorHeld s_prep s' (s'.flowLevel - 1) := by
  obtain ⟨sp, c', h_pre', -, h_d⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h_ok
  rw [h_pre] at h_pre'
  simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h_pre'
  obtain ⟨rfl, rfl⟩ := h_pre'
  have hfl : s_prep.flowLevel = 0 := (preprocess_preserves_flowLevel sc s_prep c h_pre).trans h0
  have hnf : s_prep.inFlow = false := by unfold ScannerState.inFlow; simp [hfl]
  rcases h_d with h_d | ⟨sa, hsa, h_d⟩
  · have := ScannerCorrectness.dispatchStructural_preserves_flowLevel _ _ _ h_d
    omega
  have hfa : sa.flowLevel = 0 := by rcases hsa with rfl | rfl <;> exact hfl
  have hta : sa.tokens = s_prep.tokens := by rcases hsa with rfl | rfl <;> rfl
  have hia : sa.indents = s_prep.indents := by rcases hsa with rfl | rfl <;> rfl
  have opn : ∀ {p : Positioned YamlToken}, s'.flowLevel = sa.flowLevel + 1 →
      s'.tokens = sa.tokens.push p → p.val.isFlowOpen = true → s'.indents = sa.indents →
      s'.simpleKey.possible = false → AnchorHeld s_prep s' (s'.flowLevel - 1) := fun e htok hop hind hposs => by
    have : s'.flowLevel - 1 = 0 := by omega
    rw [this]
    rw [hta] at htok
    exact AnchorHeld.ofOpen htok hop (hind.trans hia) hnf hs.1 hs.2.1 hs.2.2 hposs
  rcases h_d with h_d | h_d | h_d
  · have hc := flow_dispatch_bracket h_d hfa
    unfold scanNextToken_dispatchFlowIndicators at h_d
    simp only [bind, Except.bind, pure, Except.pure] at h_d
    split at h_d
    · cases h_d
    · repeat' split at h_d
      all_goals first
        | cases h_d
        | (simp only [Except.ok.injEq, Option.some.injEq] at h_d; subst h_d)
        | skip
      · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel sa)
          (scanFlowSequenceStart_tokens sa) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowSequenceStart_preserves_indents sa)
          (ScannerCorrectness.scanFlowSequenceStart_simpleKey_cleared sa)
      · rcases hc with rfl | rfl <;> simp_all
      · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel sa)
          (scanFlowMappingStart_tokens sa) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowMappingStart_preserves_indents sa)
          (ScannerCorrectness.scanFlowMappingStart_simpleKey_cleared sa)
      · rcases hc with rfl | rfl <;> simp_all
      · rcases hc with rfl | rfl <;> simp_all
  · have := ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ h_d
    omega
  · have := ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h_d
    omega

/-- **The base open of a key-only flow collection** (item 775): the depth-0 state gives every side
of the open but a route, and none is frozen. -/
lemma flowKeyOnly_open {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hD : Depth0 sp_start sc) (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel) (h_res : ¬ OpenResidue sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) (hs : SlotOpen s_prep s') :
    FlowKeyOnly sp_start s' := by
  refine ⟨flow_open_step sp_start sc s' h_ok h0 h1 fun s_prep c h_pre => ?_,
    s_prep, hs.imp (slotHeld_of_open h_ok h0 h1 h_pre) (anchorHeld_of_open h_ok h0 h1 h_pre)⟩
  obtain ⟨⟨bT, sp_blockT, sp_scan, ev_c, ev, p, hS, hP, h_corr, hdT⟩,
    ⟨bS, sp_gram, sp_block, sp_flow, sp_scan', h_stream, h_flow, h_pending, hdS, h_corr', h_stack⟩, hB⟩ := hD
  obtain rfl := ScannerSurfCorr_unique h_corr' h_corr
  cases bT with
  | true => exact absurd (.inl (hdT rfl)) h_res
  | false =>
  cases bS with
  | true => exact absurd (.inl (hdS rfl)) h_res
  | false =>
  have hp : p = [] := Classical.byContradiction fun hp =>
    h_res (.inr (by rw [hS.events]; exact hp))
  subst hp
  exact ⟨sp_gram, sp_block, sp_block, sp_flow, sp_scan', sp_blockT, ev_c, ev, 0, h_stream, h_stack,
    tflowStackK_of_depth0 h0 h_flow, h_pending, h_corr, hB, hS.stream,
    (preprocess_goOut h_pre).trans hS.events, fun _ _ _ => ⟨trivial, Nat.zero_le _⟩⟩

/-- **One fold step inside a key-only flow collection** (item 775): the state rides it; the base
close leaves the closed collection, not `ParkClear`. -/
lemma flowKeyOnly_fold_step {sp_start : SurfPos} {sc s' : ScannerState}
    (h_ok : scanNextToken sc = .ok (some s')) (h1 : 1 ≤ sc.flowLevel)
    (hF : FlowKeyOnly sp_start sc) :
    (1 ≤ s'.flowLevel → FlowKeyOnly sp_start s') ∧
      (s'.flowLevel = 0 → FlowClosedR (fun _ _ _ => True) sp_start s' ∧ ¬ ParkClear s') := by
  obtain ⟨hI, sc0, hS⟩ := hF
  have h_ad : sc.allowDirectives = false := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, ⟨-, -, h⟩, -⟩ := hI; exact h
  have h := flow_fold_step sp_start sc s' h_ok h1 hI
  rcases hS with hS | hS
  · have hs := slotHeld_of_flow_step h_ok h1 h_ad hS
    exact ⟨fun h1' => ⟨h.1 h1', sc0, .inl (hs.1 h1')⟩, fun h0' => ⟨h.2 h0', hs.2 h0'⟩⟩
  · have hs := anchorHeld_of_flow_step h_ok h1 h_ad hS
    exact ⟨fun h1' => ⟨h.1 h1', sc0, .inr (hs.1 h1')⟩, fun h0' => ⟨h.2 h0', hs.2 h0'⟩⟩

/-- The base close that is not `ParkClear` lands on `Depth0`: the finished park's close is waived. -/
lemma depth0_of_flowClosed_held {R : SurfPos → Nat → List Event → Prop} {sp_start : SurfPos}
    {s' : ScannerState} (hC : FlowClosedR R sp_start s') (h_pc : ¬ ParkClear s') : Depth0 sp_start s' := by
  obtain ⟨sp_base, sp_tok, sp_blockT, ev_c, ev_o, evs, m, hS, -, -, hct, h_gate, h_off, h_nodir, hSD, hb', -, h_last⟩ := hC
  exact ⟨⟨false, sp_blockT, sp_tok, ev_c, ev_o ++ evs, [], hS,
    .pendingContent sp_blockT sp_tok sp_tok ev_c _ (fun h => absurd h h_pc)
      (GStar.nil _) (fun _ => h_gate) h_off h_nodir (.inl h_last), hct, nofun⟩, hSD, hb'⟩

/-- The base close that is not `ParkClear` returns the frames' state, whatever the levels. -/
lemma frames0_of_flowClosed_held {R : SurfPos → Nat → List Event → Prop} {sp_start : SurfPos}
    {s' : ScannerState} (hC : FlowClosedR R sp_start s') (h_pc : ¬ ParkClear s')
    (h_ls : s'.col = 0 → s'.simpleKeyAllowed = true) : TFrames0 sp_start s' := by
  obtain ⟨sp_base, sp_tok, sp_blockT, ev_c, ev_o, evs, m, hS, -, -, hct, h_gate, h_off, h_nodir, -, hb', -, h_last⟩ := hC
  refine ⟨false, sp_blockT, sp_tok, ev_c, ev_o ++ evs, [], hS,
    .pendingContent sp_blockT sp_tok sp_tok ev_c _ (fun h => absurd h h_pc)
      (GStar.nil _) (fun _ => h_gate) h_off h_nodir (.inl h_last), hct, nofun, ?_, hb'.base, hb'.mono, h_ls⟩
  intro h
  rw [h_nodir] at h
  cases h

/-- The fold's state inside a flow node opened off the frames' state (item 652): the route frozen at
the open, into the scanner's levels. -/
@[expose] def FlowFramesInv (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  FlowInvR (FlowFramesRoute sp_start (pendLevels sc)) sp_start sc

/-- **One fold step inside a flow node** (item 652): the levels ride it; behind the base close the
frames' state is back, or the close stands at a line's start with no key allowed. -/
lemma flowFrames_fold_step {sp_start : SurfPos} {sc s' : ScannerState}
    (h_ok : scanNextToken sc = .ok (some s')) (h1 : 1 ≤ sc.flowLevel)
    (hF : FlowFramesInv sp_start sc) :
    (1 ≤ s'.flowLevel → FlowFramesInv sp_start s') ∧
      (s'.flowLevel = 0 → TFrames0 sp_start s' ∨ (s'.col = 0 ∧ s'.simpleKeyAllowed = false)) := by
  have hB : ScanBundle sc ∧ sc.allowDirectives = false := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, ⟨-, -, h_ad⟩, -, hB, -⟩ := hF; exact ⟨hB, h_ad⟩
  have h_lv : pendLevels s' = pendLevels sc := by
    obtain ⟨hi, hp⟩ := flow_step_marks h_ok h1 hB.2
    unfold pendLevels; rw [levelsOf_flow_step h_ok h1 (walkKept_of_flow_step hB.1 h_ok h1), hi, hp]
  have h := flow_fold_step sp_start sc s' h_ok h1 hF
  refine ⟨fun h1' => ?_, fun h0' => ?_⟩
  · unfold FlowFramesInv; rw [h_lv]; exact h.1 h1'
  · by_cases h_ls : s'.col = 0 → s'.simpleKeyAllowed = true
    · exact .inl (frames0_of_flowClosed (h.2 h0') h_lv h_ls)
    · obtain ⟨hc, hk⟩ := Classical.not_imp.mp h_ls
      exact .inr ⟨hc, by simpa using hk⟩

end ContentFold

/-- The end of input is preprocessing's: every later arm returns a token or an error. -/
lemma preprocess_none_of_scan_none {sc : ScannerState} (h_ok : scanNextToken sc = .ok none) :
    scanNextToken_preprocess sc = .ok none := by
  unfold scanNextToken at h_ok
  simp only [bind, Except.bind, pure, Except.pure] at h_ok
  split at h_ok
  · simp at h_ok
  · split at h_ok
    · assumption
    · split at h_ok
      · simp at h_ok
      split at h_ok
      · simp at h_ok
      split at h_ok
      · simp at h_ok
      · split at h_ok
        · exact absurd (Except.ok.inj h_ok) nofun
        · split at h_ok
          · simp at h_ok
          split at h_ok
          · simp at h_ok
          · split at h_ok
            · simp at h_ok
            · split at h_ok
              · exact absurd (Except.ok.inj h_ok) nofun
              · split at h_ok
                · simp at h_ok
                · split at h_ok
                  · exact absurd (Except.ok.inj h_ok) nofun
                  · split at h_ok
                    · simp at h_ok
                    · split at h_ok
                      · simp at h_ok
                      · exact absurd (Except.ok.inj h_ok) nofun

/-- The end of the input adds no event: the unwind's `blockEnd`s and `streamEnd` are silent. -/
lemma goOut_finish (sc : ScannerState) :
    goOut ((unwindIndents sc (-1)).emit .streamEnd).tokens.toList [] = goOut sc.tokens.toList [] := by
  obtain ⟨ends, he, hall⟩ := unwindIndents_tokens_append sc (-1)
  obtain ⟨t, h_emit, ht⟩ : ∃ t : Positioned YamlToken, ((unwindIndents sc (-1)).emit .streamEnd).tokens.toList =
      (unwindIndents sc (-1)).tokens.toList ++ [t] ∧ t.val = .streamEnd := by
    unfold ScannerState.emit
    exact ⟨_, Array.toList_push, rfl⟩
  rw [h_emit, he, List.append_assoc, goOut_append,
    goOut_blockEnds ends hall _ _, goOut_silent t (by rw [ht]; rfl) (by rw [ht]; simp) (by intro h pfx; rw [ht]; simp)]
  simp [goOut]

/-- At depth zero the scanner's dangling-node check and the pending node
already suffice to close the stream. No extra field of the gap is needed. -/
lemma finish_of_tdepth0 {sp_start : SurfPos} {sc : ScannerState}
    (hT : TDepth0 sp_start sc) (h_ok : scanNextToken sc = .ok none)
    (h_dp : sc.directivesPresent = false) (h_dng : scanLoop_checkDanglingNode sc = .ok ())
    (h_fv : scanLoop_checkFlowValueIndent sc = .ok ()) :
    ∃ col, TLYamlStream sp_start ⟨[], col⟩
      (tokenEvents ((unwindIndents sc (-1)).emit .streamEnd).tokens) := by
  obtain ⟨b, _, sp_scan, _, _, _, hS, hP, hcorr, hb⟩ := hT
  have hbf : b = false := by
    cases b
    · rfl
    · rw [hb rfl] at h_dp; cases h_dp
  subst hbf
  have h_dn : ParkClear sc := ⟨L4YAML.Proofs.StreamAccum.dangling_none_of_eof h_dng, by
    unfold scanLoop_checkFlowValueIndent at h_fv
    cases h : underIndentedFlowValuePos? sc with
    | none => rfl
    | some p => rw [h] at h_fv; cases h_fv⟩
  have hn := preprocess_none_of_scan_none h_ok
  obtain ⟨⟨cs, col⟩, h_from, h_e, h_okc⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_none_ssl_comments sc sp_scan hcorr hn
  change cs = [] at h_e
  subst cs
  obtain ⟨rfl, ht⟩ := TPendingNode.close_landing hS hP hcorr
    h_dn (sp_mid := ⟨[], col⟩)
    (fun _ hw hg => L4YAML.Proofs.PreprocessProduction.SSLCommentsFrom_at_park hcorr hw hg h_from h_okc)
  refine ⟨col, ?_⟩
  rw [tokenEvents_eq_goOut, goOut_finish, hS.events]
  simpa using ht (L4YAML.Proofs.StreamAccum.preprocess_none_docFree hcorr hn)

/-- **What `scan_trace` still owes.**  `B` is what the block steps need beside `TDepth0` (the
frames tied to `sc.indents`, the saved key's slots); `BF` is the part of it frozen across a flow
collection.  Both must be projections of the scanner state (Rule 8); neither is chosen here.  The
fold's state inside a flow collection is `FlowInv ∧ BF`, at depth 0 `Depth0 ∧ B`; the flow step, the
`Depth0` half of its close, and the S side and the bundle of a block step are the fold's. -/
structure ScanTraceGap (B BF : ScannerState → Prop) (input : String) : Prop where
  /-- The seed satisfies the block side's extra invariant. -/
  seed : B (scanSeed input)
  /-- A step that starts and ends in block context; the T side of a `%` step, of a `---` / `...`
  step and of a content step off a park at its floor is the fold's (`directive_of_depth0`,
  `marker_of_depth0`, `content_of_depth0`); a content step is owed only on its `ContentResidue`. -/
  block : ∀ sc s', scanNextToken sc = .ok (some s') → sc.flowLevel = 0 → s'.flowLevel = 0 →
    Depth0 ⟨input.toList, 0⟩ sc ∧ B sc →
    ((∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, '%')) → s_prep.col = 0 →
        scanDirective s_prep ≠ .ok s') →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ¬ MarkerStep s_prep s') →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
        ContentResidue ⟨input.toList, 0⟩ sc s_prep c) →
      TDepth0 ⟨input.toList, 0⟩ s') ∧ B s'
  /-- `[` / `{` at depth 0, over `flow_open_of_depth0`: the block side owes the step off a finished
  content node or an under-run park (the implicit-key open); `OpenFacts`, the bracket and the absence
  of a residue are the fold's (item 573). -/
  flowOpen : ∀ sc s', scanNextToken sc = .ok (some s') → sc.flowLevel = 0 → 1 ≤ s'.flowLevel →
    Depth0 ⟨input.toList, 0⟩ sc ∧ B sc →
    (OpenOwed ⟨input.toList, 0⟩ sc s' → FlowInv ⟨input.toList, 0⟩ s') ∧ BF s'
  flowStep : ∀ sc s', scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel → 1 ≤ s'.flowLevel →
    BF sc → BF s'
  /-- The `]` / `}` that returns to depth 0: the block side thaws. -/
  flowClose : ∀ sc s', scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel → s'.flowLevel = 0 →
    Depth0 ⟨input.toList, 0⟩ s' → BF sc → B s'

/-- The loop: the state rides every step, the end of input closes it. -/
lemma scanLoop_trace_of_gap {B BF : ScannerState → Prop} {input : String}
    (g : ScanTraceGap B BF input) (fuel : Nat) : ∀ (sc : ScannerState)
    (tokens : Array (Positioned YamlToken)),
    L4YAML.Proofs.ScannerCorrectness.AllKeysValid sc → L4YAML.Proofs.DirectiveRuns.DirInv sc →
    (sc.flowLevel = 0 → Depth0 ⟨input.toList, 0⟩ sc ∧ B sc) →
    (1 ≤ sc.flowLevel → (FlowInv ⟨input.toList, 0⟩ sc ∨ FlowKeyOnly ⟨input.toList, 0⟩ sc) ∧ BF sc) →
    scanLoop sc fuel = .ok tokens →
    ∃ col, TLYamlStream ⟨input.toList, 0⟩ ⟨[], col⟩ (tokenEvents tokens) := by
  induction fuel with
  | zero => intro sc tokens _ _ _ _ h; simp [scanLoop] at h
  | succ fuel ih =>
    intro sc tokens hA hI h0 hF h
    simp only [scanLoop] at h
    split at h
    · simp at h
    · rename_i h_none
      split at h
      · simp at h
      rename_i h_fl
      split at h
      · simp at h
      rename_i h_dir
      split at h
      · simp at h
      rename_i u1 h_dn
      split at h
      · simp at h
      rename_i u2 h_fv
      cases u1; cases u2
      have h_fl0 : sc.flowLevel = 0 := by omega
      have := finish_of_tdepth0 (h0 h_fl0).1.1 h_none (by simpa using h_dir) h_dn h_fv
      simp only [Except.ok.injEq] at h
      rw [← h]; exact this
    · rename_i s' h_some
      refine ih s' tokens (L4YAML.Proofs.ScannerCorrectness.scanNextToken_preserves_AllKeysValid sc s' hA h_some)
        (L4YAML.Proofs.DirectiveRuns.DirInv_scanNextToken sc s' hA hI h_some) (fun h' => ?_) (fun h' => ?_) h
      · rcases Nat.eq_zero_or_pos sc.flowLevel with h_sc | h_sc
        · obtain ⟨h_d, h_B⟩ := h0 h_sc
          obtain ⟨h_t', h_B'⟩ := g.block sc s' h_some h_sc h' ⟨h_d, h_B⟩
          have h_t' : TDepth0 ⟨input.toList, 0⟩ s' := by
            by_cases hdir : ∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, '%')) → s_prep.col = 0 →
                scanDirective s_prep ≠ .ok s'
            · by_cases hm : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ¬ MarkerStep s_prep s'
              · by_cases hc : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
                    ContentStep s_prep s' c → ContentResidue ⟨input.toList, 0⟩ sc s_prep c
                · exact h_t' hdir hm hc
                · obtain ⟨s_prep, hc⟩ := Classical.not_forall.mp hc
                  obtain ⟨c, hc⟩ := Classical.not_forall.mp hc
                  obtain ⟨hp, hc⟩ := Classical.not_imp.mp hc
                  obtain ⟨hcs, hc⟩ := Classical.not_imp.mp hc
                  exact ((content_of_depth0 h_d h_sc hp hcs).resolve_right hc).back
                    (by obtain ⟨⟨_, _, _, _, _, _, _, _, h_corr, _⟩, _⟩ := id h_d
                        exact docFree_back h_corr h_some hp hcs.not_boundary)
              · obtain ⟨s_prep, hm⟩ := Classical.not_forall.mp hm
                obtain ⟨c, hm⟩ := Classical.not_forall.mp hm
                obtain ⟨hp, hm⟩ := Classical.not_imp.mp hm
                exact marker_of_depth0 h_d hI h_sc hp (Classical.not_not.mp hm) (dangling_none_of_step h_some hp)
            · obtain ⟨s_prep, hdir⟩ := Classical.not_forall.mp hdir
              obtain ⟨hp, hdir⟩ := Classical.not_imp.mp hdir
              obtain ⟨hc, hdir⟩ := Classical.not_imp.mp hdir
              exact directive_of_depth0 h_d h_sc hp hc (Classical.not_not.mp hdir)
          exact ⟨⟨h_t', h_d.2.1.step h_some h_sc h' h_d.2.2, h_d.2.2.step h_some⟩, h_B'⟩
        · have h_d : Depth0 ⟨input.toList, 0⟩ s' := (hF h_sc).1.elim
            (fun hI => depth0_of_flowClosed ((flow_fold_step _ sc s' h_some h_sc hI).2 h'))
            (fun hK => depth0_of_flowClosed_held ((flowKeyOnly_fold_step h_some h_sc hK).2 h').1
              ((flowKeyOnly_fold_step h_some h_sc hK).2 h').2)
          exact ⟨h_d, g.flowClose sc s' h_some h_sc h' h_d (hF h_sc).2⟩
      · rcases Nat.eq_zero_or_pos sc.flowLevel with h_sc | h_sc
        · obtain ⟨h_fin, h_bf⟩ := g.flowOpen sc s' h_some h_sc h' (h0 h_sc)
          have h_res := open_no_residue hI h_some h_sc h'
          refine ⟨?_, h_bf⟩
          rcases flow_open_of_depth0 h_some h_sc h' (h0 h_sc).1 (open_step_bracket h_some h_sc h').2 with
            h | h | h
          · exact .inl h
          · exact absurd h h_res
          · by_cases hs : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
                ¬ SlotOpen s_prep s'
            · exact .inl (h_fin ⟨h, hs⟩)
            · obtain ⟨s_prep, hs⟩ := Classical.not_forall.mp hs
              obtain ⟨c, hs⟩ := Classical.not_forall.mp hs
              obtain ⟨hp, hs⟩ := Classical.not_imp.mp hs
              exact .inr (flowKeyOnly_open (h0 h_sc).1 h_some h_sc h' h_res hp (Classical.not_not.mp hs))
        · exact ⟨(hF h_sc).1.imp (fun hI => (flow_fold_step _ sc s' h_some h_sc hI).1 h')
              (fun hK => (flowKeyOnly_fold_step h_some h_sc hK).1 h'),
            g.flowStep sc s' h_some h_sc h' (hF h_sc).2⟩

/-- The seed is at depth 0 with nothing open: `streamStart` is silent, the park is `noPending`; the
S side and the bundle are the accumulation's own seeds. -/
lemma scanSeed_depth0 (input : String) :
    (scanSeed input).flowLevel = 0 ∧ Depth0 ⟨input.toList, 0⟩ (scanSeed input) := by
  have h_dir : (scanSeed input).allowDirectives = true := by
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  have h_key : (scanSeed input).simpleKeyAllowed = true := by
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  obtain ⟨sp, _, h_corr, h_col, h_prefix⟩ := L4YAML.Proofs.StreamAccum.initial_stream_and_prefix input
  obtain ⟨sp_s, s1, s_kbc, s_scf, s_fl, s_pn, s_corr, _, s_base, s_mono, s_sound, s_cf, s_lkt⟩ :=
    L4YAML.Proofs.StreamAccum.seed_accum input (scanSeed input) rfl
  obtain ⟨s_fpsv, s_fni, s_akpi⟩ := L4YAML.Proofs.ScannerPlainScalarValid.seed_flow_inv input (scanSeed input) rfl
  have h_nic0 : (scanSeed input).needIndentCheck = true := by
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  have h_top0 : (scanSeed input).currentIndent < 0 := by
    rw [s_base.currentIndent_of_size_le_one (by
      unfold scanSeed
      split
      · simp only [ScannerState.consumeBOM, ScannerState.advance]
        repeat' split
        all_goals exact Nat.le_refl 1
      · exact Nat.le_refl 1)]
    decide
  refine ⟨?_, ⟨false, sp, sp, [], [], [], ⟨?_, ?_⟩, .noPending sp [] h_col h_prefix rfl h_dir h_key h_top0 h_nic0, h_corr, nofun⟩,
    ⟨false, sp_s, sp_s, sp_s, sp_s, s1, s_fl, s_pn, nofun, s_corr, .nil sp_s⟩,
    ⟨s_kbc, s_scf, s_base, s_mono, s_sound, s_cf, s_lkt, s_akpi, s_fpsv, s_fni,
      StreamAccum.SavedKey.initial input _ rfl, fun hm => by
        have h0 : (scanSeed input).flowLevel = 0 := by
          have : ∀ sc : ScannerState, sc.flowLevel = 0 → (sc.emit .streamStart).flowLevel = 0 := by
            intro sc hsc; simp [ScannerState.emit, hsc]
          unfold scanSeed
          split
          · rw [CouplingBridge.consumeBOM_flowLevel]; exact this _ (by simp [ScannerState.mk'])
          · exact this _ (by simp [ScannerState.mk'])
        have := s_lkt.2.2; omega⟩⟩
  · have : ∀ sc : ScannerState, sc.flowLevel = 0 → (sc.emit .streamStart).flowLevel = 0 := by
      intro sc hsc; simp [ScannerState.emit, hsc]
    unfold scanSeed
    split
    · rw [CouplingBridge.consumeBOM_flowLevel]; exact this _ (by simp [ScannerState.mk'])
    · exact this _ (by simp [ScannerState.mk'])
  · exact .single _ sp sp sp [] [] h_prefix (.none _) (.nil _)
  · have h_toks : ∀ sc : ScannerState, sc.tokens.toList = [] →
        goOut (sc.emit .streamStart).tokens.toList [] = ([], []) := by
      intro sc hsc
      simpa using (TSLYamlStream.seed input.toList (sc.emit .streamStart)
        (by intro t ht; simp [ScannerState.emit, hsc] at ht; simp [ht])).events
    unfold scanSeed
    split
    · rw [L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens]
      exact h_toks _ (by simp [ScannerState.mk'])
    · exact h_toks _ (by simp [ScannerState.mk'])

lemma finish_of_frames0 {sp_start : SurfPos} {sc : ScannerState}
    (hT : TFrames0 sp_start sc) (h_ok : scanNextToken sc = .ok none)
    (h_dp : sc.directivesPresent = false) (h_dng : scanLoop_checkDanglingNode sc = .ok ())
    (h_fv : scanLoop_checkFlowValueIndent sc = .ok ()) :
    ∃ col, TLYamlStream sp_start ⟨[], col⟩
      (tokenEvents ((unwindIndents sc (-1)).emit .streamEnd).tokens) :=
  finish_of_tdepth0 hT.depth0 h_ok h_dp h_dng h_fv

/-- **What the frames stay owed at a `-` / `?`** (items 689, 693, 729), by the route that leaves it: right
of the top level, `IndicatorOpenResidue`; at or left of it, no level of the indicator's kind at its
column and no `SeqAt`, `StayResidue` at such a level, or `SeqAtResidue` on `SeqAt`. -/
@[expose] def IndicatorOwed (sp_start : SurfPos) (sc s_prep : ScannerState) (c : Char) : Prop :=
  (s_prep.currentIndent < (s_prep.col : Int) ∧ IndicatorOpenResidue sp_start sc s_prep c) ∨
    ((s_prep.col : Int) ≤ s_prep.currentIndent ∧
      (((¬ ∃ ks, StayTop s_prep c ks) ∧ ¬ SeqAt sc s_prep c) ∨
        ((∃ ks, StayTop s_prep c ks) ∧ StayResidue sp_start sc s_prep c) ∨
        (SeqAt sc s_prep c ∧ SeqAtResidue sc s_prep)))

/-- **The `-` / `?` off the frames' depth-0 state, by its route** (item 689): `indicatorOpen_of_frames0`
right of the top level, `resumeStay_of_frames0` at a level of its kind; the rest is `IndicatorOwed`. -/
lemma indicator_of_frames0 {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?')
    (h_nd : s_prep.simpleKeyAllowed = true → ParkClear sc) :
    TFrames0At sp_start sc s' ∨ IndicatorOwed sp_start sc s_prep c := by
  by_cases h_left : (s_prep.col : Int) ≤ s_prep.currentIndent
  · by_cases h_top : ∃ ks, StayTop s_prep c ks
    · obtain ⟨ks, h_top⟩ := h_top
      exact (resumeStay_of_frames0 hT h0 h_pre h_c hc h_left h_top h_nd).imp id fun h =>
        .inr ⟨h_left, .inr (.inl ⟨⟨ks, h_top⟩, h⟩)⟩
    · by_cases h_sa : SeqAt sc s_prep c
      · obtain ⟨rfl, h_keep, ks, h_top'⟩ := h_sa
        exact (seqAt_of_frames0 hT h0 h_pre h_c h_left h_keep h_top').imp id fun h =>
          .inr ⟨h_left, .inr (.inr ⟨⟨rfl, h_keep, ks, h_top'⟩, h⟩)⟩
      · exact .inr (.inr ⟨h_left, .inl ⟨h_top, h_sa⟩⟩)
  · rcases indicatorOpen_of_frames0 hT h0 h_pre h_c hc with h | h | h
    · exact .inl h
    · exact .inr (.inl ⟨by omega, h⟩)
    · exact absurd h h_left

/-- **What the fold owes once its block state is the frames' state** (item 651): `ScanTraceGap` at
`B := TFrames0 ∧ K`, a block step owed only where no frames' producer concludes; `K` is what the
key's `:` reads beside the frames (not chosen here). -/
structure FramesGap (K BF : ScannerState → Prop) (input : String) : Prop where
  seed : K (scanSeed input)
  /-- A block step: the frames are owed on a marker behind a directive run, a content step on its
  residue or at or left of the top level, a `-` / `?` on its residue or there, and every other step. -/
  block : ∀ sc s', scanNextToken sc = .ok (some s') → sc.flowLevel = 0 → s'.flowLevel = 0 →
    Depth0 ⟨input.toList, 0⟩ sc → TFrames0 ⟨input.toList, 0⟩ sc → K sc →
    ((∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, '%')) → s_prep.col = 0 →
        scanDirective s_prep = .ok s' → s'.col = 0 ∧ s'.simpleKeyAllowed = false) →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → MarkerStep s_prep s' →
        sc.directivesPresent = true) →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
        ContentOwed ⟨input.toList, 0⟩ sc s_prep c) →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → IndicatorStep s_prep s' c →
        c = '-' ∨ c = '?' →
        IndicatorOwed ⟨input.toList, 0⟩ sc s_prep c) →
      TFrames0 ⟨input.toList, 0⟩ s') ∧ K s'
  flowOpen : ∀ sc s', scanNextToken sc = .ok (some s') → sc.flowLevel = 0 → 1 ≤ s'.flowLevel →
    Depth0 ⟨input.toList, 0⟩ sc → TFrames0 ⟨input.toList, 0⟩ sc → K sc →
    (OpenOwed ⟨input.toList, 0⟩ sc s' → FlowInv ⟨input.toList, 0⟩ s') ∧ BF s'
  flowStep : ∀ sc s', scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel → 1 ≤ s'.flowLevel →
    BF sc → BF s'
  flowClose : ∀ sc s', scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel → s'.flowLevel = 0 →
    Depth0 ⟨input.toList, 0⟩ s' → BF sc → TFrames0 ⟨input.toList, 0⟩ s' ∧ K s'

/-- The seed has no open level and may save a key. -/
lemma scanSeed_frames0 (input : String) : TFrames0 ⟨input.toList, 0⟩ (scanSeed input) := by
  obtain ⟨-, h_d, -, h_b⟩ := scanSeed_depth0 input
  have h_lv : levelsOf (scanSeed input) = [] := by
    unfold levelsOf scanSeed
    split
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  have h_key : (scanSeed input).simpleKeyAllowed = true := by
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  exact TFrames0.of_depth0 h_d h_lv h_b.base h_b.mono fun _ => h_key

/-- **The fold's gap at the frames' state** (item 651): the marker, content and `-` / `?` steps are
the frames' producers'; what stays owed is `FramesGap`. -/
lemma FramesGap.gap {K BF : ScannerState → Prop} {input : String} (g : FramesGap K BF input) :
    ScanTraceGap (fun sc => TFrames0 ⟨input.toList, 0⟩ sc ∧ K sc) BF input where
  seed := ⟨scanSeed_frames0 input, g.seed⟩
  block := fun sc s' h_ok h0 h0' ⟨hD, hT, hK⟩ => by
    obtain ⟨h_t, h_k⟩ := g.block sc s' h_ok h0 h0' hD hT hK
    have h_t' : TFrames0 ⟨input.toList, 0⟩ s' := by
      by_cases hdir : ¬ ∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, '%')) → s_prep.col = 0 →
          scanDirective s_prep = .ok s' → s'.col = 0 ∧ s'.simpleKeyAllowed = false
      · obtain ⟨s_prep, hdir⟩ := Classical.not_forall.mp hdir
        obtain ⟨hp, hdir⟩ := Classical.not_imp.mp hdir
        obtain ⟨hcol, hdir⟩ := Classical.not_imp.mp hdir
        obtain ⟨hs, hdir⟩ := Classical.not_imp.mp hdir
        exact (directive_of_frames0 hD hT h0 hp hcol hs).resolve_right hdir
      replace h_t := h_t (Classical.not_not.mp hdir)
      by_cases hm : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → MarkerStep s_prep s' →
          sc.directivesPresent = true
      · by_cases hc : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
            ContentOwed ⟨input.toList, 0⟩ sc s_prep c
        · by_cases hi : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
              IndicatorStep s_prep s' c → c = '-' ∨ c = '?' →
              IndicatorOwed ⟨input.toList, 0⟩ sc s_prep c
          · exact h_t hm hc hi
          · obtain ⟨s_prep, hi⟩ := Classical.not_forall.mp hi
            obtain ⟨c, hi⟩ := Classical.not_forall.mp hi
            obtain ⟨hp, hi⟩ := Classical.not_imp.mp hi
            obtain ⟨his, hi⟩ := Classical.not_imp.mp hi
            obtain ⟨hcc, hi⟩ := Classical.not_imp.mp hi
            exact ((indicator_of_frames0 hT h0 hp his hcc (dangling_none_of_step h_ok hp)).resolve_right hi).back_step hT h_ok hp (his.not_boundary hp)
        · obtain ⟨s_prep, hc⟩ := Classical.not_forall.mp hc
          obtain ⟨c, hc⟩ := Classical.not_forall.mp hc
          obtain ⟨hp, hc⟩ := Classical.not_imp.mp hc
          obtain ⟨hcs, hc⟩ := Classical.not_imp.mp hc
          exact ((contentOwed_of_frames0 hT h0 hp hcs).resolve_right hc).back_step hT h_ok hp hcs.not_boundary
      · obtain ⟨s_prep, hm⟩ := Classical.not_forall.mp hm
        obtain ⟨c, hm⟩ := Classical.not_forall.mp hm
        obtain ⟨hp, hm⟩ := Classical.not_imp.mp hm
        obtain ⟨hms, hm⟩ := Classical.not_imp.mp hm
        exact (marker_of_frames0 hT h0 hp hms (dangling_none_of_step h_ok hp)).resolve_right hm
    exact ⟨fun _ _ _ => h_t'.depth0, h_t', h_k⟩
  flowOpen := fun sc s' h_ok h0 h1 ⟨hD, hT, hK⟩ => g.flowOpen sc s' h_ok h0 h1 hD hT hK
  flowStep := g.flowStep
  flowClose := g.flowClose

/-- **What the fold owes once its flow state is the frames' flow state** (item 654): `FramesGap` at
`BF := FlowFramesInv ∧ KF`.  The frames are owed at an open only on one of `flowOpen_of_frames0`'s
sides, at the base close only at a line's start with no key allowed; `KF` is what `K` freezes across
the collection (not chosen here). -/
structure FramesFlowGap (K KF : ScannerState → Prop) (input : String) : Prop where
  seed : K (scanSeed input)
  block : ∀ sc s', scanNextToken sc = .ok (some s') → sc.flowLevel = 0 → s'.flowLevel = 0 →
    Depth0 ⟨input.toList, 0⟩ sc → TFrames0 ⟨input.toList, 0⟩ sc → K sc →
    ((∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, '%')) → s_prep.col = 0 →
        scanDirective s_prep = .ok s' → s'.col = 0 ∧ s'.simpleKeyAllowed = false) →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → MarkerStep s_prep s' →
        sc.directivesPresent = true) →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
        ContentOwed ⟨input.toList, 0⟩ sc s_prep c) →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → IndicatorStep s_prep s' c →
        c = '-' ∨ c = '?' →
        IndicatorOwed ⟨input.toList, 0⟩ sc s_prep c) →
      TFrames0 ⟨input.toList, 0⟩ s') ∧ K s'
  /-- `[` / `{` at depth 0: both flow states are owed only on a side of the open. -/
  flowOpen : ∀ sc s', scanNextToken sc = .ok (some s') → sc.flowLevel = 0 → 1 ≤ s'.flowLevel →
    Depth0 ⟨input.toList, 0⟩ sc → TFrames0 ⟨input.toList, 0⟩ sc → K sc →
    (OpenOwed ⟨input.toList, 0⟩ sc s' → FlowInv ⟨input.toList, 0⟩ s') ∧
    (OpenResidue sc ∨ OpenOwed ⟨input.toList, 0⟩ sc s' → FlowFramesInv ⟨input.toList, 0⟩ s') ∧ KF s'
  flowStep : ∀ sc s', scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel → 1 ≤ s'.flowLevel →
    KF sc → KF s'
  /-- The base `]` / `}`: the frames are owed only at a line's start with no key allowed. -/
  flowClose : ∀ sc s', scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel → s'.flowLevel = 0 →
    Depth0 ⟨input.toList, 0⟩ s' → KF sc →
    (s'.col = 0 ∧ s'.simpleKeyAllowed = false → TFrames0 ⟨input.toList, 0⟩ s') ∧ K s'

/-- **The frames' gap at the frames' flow state** (item 654): the open is `flowOpen_of_frames0`'s,
the step and the base close `flowFrames_fold_step`'s; what stays owed is `FramesFlowGap`. -/
lemma FramesFlowGap.framesGap {K KF : ScannerState → Prop} {input : String} (g : FramesFlowGap K KF input) :
    FramesGap K (fun sc => (FlowFramesInv ⟨input.toList, 0⟩ sc ∨ FlowKeyOnly ⟨input.toList, 0⟩ sc) ∧
      KF sc) input where
  seed := g.seed
  block := g.block
  flowOpen := fun sc s' h_ok h0 h1 hD hT hK => by
    obtain ⟨h_fin, h_fr, h_kf⟩ := g.flowOpen sc s' h_ok h0 h1 hD hT hK
    refine ⟨h_fin, ?_, h_kf⟩
    rcases flowOpen_of_frames0 hT hD.2.1 hD.2.2 h_ok h0 h1 (open_step_bracket h_ok h0 h1).2 with h | h | h
    · exact .inl h
    · exact .inl (h_fr (.inl h))
    · by_cases h_res : OpenResidue sc
      · exact .inl (h_fr (.inl h_res))
      by_cases hs : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ¬ SlotOpen s_prep s'
      · exact .inl (h_fr (.inr ⟨h, hs⟩))
      · obtain ⟨s_prep, hs⟩ := Classical.not_forall.mp hs
        obtain ⟨c, hs⟩ := Classical.not_forall.mp hs
        obtain ⟨hp, hs⟩ := Classical.not_imp.mp hs
        exact .inr (flowKeyOnly_open hD h_ok h0 h1 h_res hp (Classical.not_not.mp hs))
  flowStep := fun sc s' h_ok h1 h1' ⟨hF, hK⟩ =>
    ⟨hF.imp (fun hF => (flowFrames_fold_step h_ok h1 hF).1 h1')
        (fun hF => (flowKeyOnly_fold_step h_ok h1 hF).1 h1'),
      g.flowStep sc s' h_ok h1 h1' hK⟩
  flowClose := fun sc s' h_ok h1 h0' hD ⟨hF, hK⟩ => by
    obtain ⟨h_ls, h_k⟩ := g.flowClose sc s' h_ok h1 h0' hD hK
    refine ⟨?_, h_k⟩
    rcases hF with hF | hF
    · exact ((flowFrames_fold_step h_ok h1 hF).2 h0').elim id h_ls
    · by_cases h_l : s'.col = 0 → s'.simpleKeyAllowed = true
      · exact frames0_of_flowClosed_held ((flowKeyOnly_fold_step h_ok h1 hF).2 h0').1
          ((flowKeyOnly_fold_step h_ok h1 hF).2 h0').2 h_l
      · obtain ⟨hc, hk⟩ := Classical.not_imp.mp h_l
        exact h_ls ⟨hc, by simpa using hk⟩

/-- The sequence at its key's column stands open at the cursor's column (item 731). -/
@[expose] def SeqTop (s_prep : ScannerState) : Prop :=
  ∃ ks, levelsOf s_prep = FrameLevel.seq s_prep.col :: FrameLevel.map s_prep.col :: ks

/-- The flow key between its base brackets, over the scanner's levels (item 656): `FlowKeyInv` at the
key's column, its levels being the scanner's (the key opens a mapping level) or the ones below the
top mapping level at the key's column (the key is a later entry). -/
@[expose] def FlowKeyOn (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ s_key k ks s_m, L4YAML.Proofs.PendingKeySound.MarksLe sc s_m ∧
    FlowKeyInv sp_start s_key k (ks.map (markPend s_m.indents s_m.pendingKeys)) sc ∧
    ((levelsOf sc = ks ∧ ∀ l ks', ks = l :: ks' → l.width < k) ∨
      levelsOf sc = FrameLevel.map k :: ks ∨
      levelsOf sc = FrameLevel.seq k :: FrameLevel.map k :: ks)

/-- The key's state behind a property run (`&x`, `!t`), over the scanner's levels or below a mapping
level at the key's column. -/
@[expose] def PropKey (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  TKeyFrames0 true sp_start sc ∨ TKeyStay0 true sp_start sc

/-- The sides on which a base open behind a key's property run freezes no route (item 806): the open
on a later line, the run at a line's start, the open right behind the run, or the key saved on
another line.  Facts of the two states. -/
@[expose] def PropOpenOwed (sc s_prep : ScannerState) : Prop :=
  sc.line < s_prep.line ∨ sc.col = 0 ∨ s_prep.offset = sc.offset ∨ sc.simpleKey.pos.line ≠ s_prep.line

/-- What the frames' state alone does not give a flow key's open (item 775): at a mapping level's
column the later entry's residue; off one, the key's residue or a landing at or left of the top level. -/
@[expose] def KeyOpenResidue (sp_start : SurfPos) (sc s_prep : ScannerState) : Prop :=
  (((∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks) ∨ SeqTop s_prep) ∧
      KeyStayResidue sc s_prep) ∨
    ((¬ ∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks) ∧ ¬ SeqTop s_prep ∧
      (KeyResidue sp_start sc s_prep ∨ (s_prep.col : Int) ≤ s_prep.currentIndent))

/-- **What a flow key's open is left owing** (items 775, 806): `KeyOpenResidue`, and behind a key's
property run `PropOpenOwed`. -/
@[expose] def FlowKeyResidue (sp_start : SurfPos) (sc s_prep : ScannerState) : Prop :=
  KeyOpenResidue sp_start sc s_prep ∧ (PropKey sp_start sc → PropOpenOwed sc s_prep)

/-- **The flow key's open behind a key's property run, into the scanner's levels** (item 806):
`flowKeyOpen_of_props` over either reading of `PropKey`. -/
lemma flowKeyOn_of_propKey {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hK : PropKey sp_start sc) (hSD : SDepth0 sp_start sc) (hB : ScanBundle sc)
    (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    FlowKeyOn sp_start s' ∨ sc.directivesPresent = true ∨ PropOpenOwed sc s_prep := by
  have h_lv := levelsOf_flow_open h_ok h0 h1 h_pre
  have hM' : L4YAML.Proofs.PendingKeySound.MarksLe s' s_prep :=
    .of_eq (flow_open_marks h_ok h0 h1 h_pre).1 (flow_open_marks h_ok h0 h1 h_pre).2
  have hM := hM'.trans (L4YAML.Proofs.PendingKeySound.preprocess_marksLe h_pre)
  have h_in := L4YAML.Proofs.TabIndentBridge.preprocess_input h_pre
  have h_pk := L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre
  have res : ((∃ sp_scan sp_mid sp_prep, ScannerSurfCorr sc sp_scan ∧ SSLComments sp_scan sp_mid ∧
        sp_mid.col = 0 ∧ GStar SSWhite sp_mid sp_prep ∧ ScannerSurfCorr s_prep sp_prep) ∨
      (∃ sp_scan, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_scan) ∨
      sc.simpleKey.pos.line ≠ s_prep.line) → PropOpenOwed sc s_prep := by
    rintro (⟨sp_scan, sp_mid, sp_prep, h₁, h_ssl, -, h_ws, h₂⟩ | ⟨sp_scan, h₁, h₂⟩ | h)
    · have h_suf := L4YAML.Proofs.SurfaceSpan.gstar_suffix
        (fun _ _ => L4YAML.Proofs.SurfaceSpan.sswhite_suffix) h_ws
      rcases L4YAML.Proofs.SurfaceSpan.sslComments_inline_or_breakOrEnd h_ssl with ⟨-, hz⟩ | hb
      · exact .inr (.inl (by rw [← h₁.col_eq]; exact hz))
      · rcases L4YAML.Proofs.SurfaceSpan.breakOrEnd_extend_right h_suf hb with hb | he
        · by_cases hl : s_prep.line ≤ sc.line
          · exact absurd hb (not_breakBetween_of_line h₁ h₂ h_in hl)
          · exact .inl (by omega)
        · have := L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr h₂
          have he : sp_prep.chars = [] := he
          rw [h_pk, he] at this
          cases this
    · obtain ⟨pre, hpre, hb⟩ := h₁.input_prefix
      obtain ⟨pre', hpre', hb'⟩ := h₂.input_prefix
      have : pre' = pre := by
        apply List.append_cancel_right (bs := sp_scan.chars)
        rw [← hpre', h_in, hpre]
      exact .inr (.inr (.inl (by rw [← hb, ← hb', this])))
    · exact .inr (.inr (.inr h))
  rcases hK with hK | ⟨ks, hK, hl⟩
  · rcases flowKeyOpen_of_props hK.1 hSD hB h_ok h0 h1 h_pre with ⟨hF, hlv⟩ | hd | hr
    · exact .inl ⟨s_prep, _, levelsOf sc, sc, hM, hF, .inl ⟨h_lv.trans hlv, hK.2⟩⟩
    · exact .inr (.inl hd)
    · exact .inr (.inr (res hr))
  · rcases flowKeyOpen_of_props hK hSD hB h_ok h0 h1 h_pre with ⟨hF, hlv⟩ | hd | hr
    · exact .inl ⟨s_prep, _, ks, sc, hM, hF, .inr ((by rw [h_lv, hlv]; exact hl))⟩
    · exact .inr (.inl hd)
    · exact .inr (.inr (res hr))

/-- **The flow key's open off the frames' state, into the scanner's levels** (item 656):
`flowKeyOpen_of_frames0` right of the top level, `flowKeyStay_of_frames0` at a mapping level's
column; the last side is a landing at or left of the top level that is not a mapping's column. -/
lemma flowKeyOn_open {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (hSD : SDepth0 sp_start sc) (hB : ScanBundle sc)
    (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    FlowKeyOn sp_start s' ∨ sc.directivesPresent = true ∨ FlowKeyResidue sp_start sc s_prep := by
  have h_nb := flow_open_not_boundary h_ok h0 h1 h_pre
  by_cases hP : PropKey sp_start sc → PropOpenOwed sc s_prep
  rotate_left
  · obtain ⟨hK, hno⟩ := Classical.not_imp.mp hP
    exact (flowKeyOn_of_propKey hK hSD hB h_ok h0 h1 h_pre).imp_right (·.imp_right fun h => absurd h hno)
  suffices h : FlowKeyOn sp_start s' ∨ sc.directivesPresent = true ∨ KeyOpenResidue sp_start sc s_prep from
    h.imp_right (·.imp_right fun h => ⟨h, hP⟩)
  have h_lv := levelsOf_flow_open h_ok h0 h1 h_pre
  have hM' : L4YAML.Proofs.PendingKeySound.MarksLe s' s_prep :=
    .of_eq (flow_open_marks h_ok h0 h1 h_pre).1 (flow_open_marks h_ok h0 h1 h_pre).2
  have hM := hM'.trans (L4YAML.Proofs.PendingKeySound.preprocess_marksLe h_pre)
  by_cases h_top : ∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks
  · obtain ⟨ks, h_top⟩ := h_top
    rcases flowKeyStay_of_frames0 (kq := []) hT hSD hB h_ok h0 h1 h_pre h_top with h | h | h
    · exact .inl ⟨s_prep, _, ks, s_prep, hM', h, .inr (.inl (h_lv.trans h_top))⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨.inl ⟨ks, h_top⟩, h⟩))
  by_cases h_seq : SeqTop s_prep
  · obtain ⟨ks, h_sq⟩ := id h_seq
    rcases flowKeyStay_of_frames0 (kq := [FrameLevel.seq s_prep.col]) hT hSD hB h_ok h0 h1 h_pre h_sq
      with h | h | h
    · exact .inl ⟨s_prep, _, ks, s_prep, hM', h, .inr (.inr (h_lv.trans h_sq))⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨.inr h_seq, h⟩))
  by_cases h_left : (s_prep.col : Int) ≤ s_prep.currentIndent
  · exact .inr (.inr (.inr ⟨h_top, h_seq, .inr h_left⟩))
  rcases flowKeyOpen_of_frames0 hT hSD hB h_ok h0 h1 h_pre with h | h | h | h
  · have h_ind : s_prep.indents = sc.indents := by
      rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := h_nb) h_pre with h | h
      · exact h
      · omega
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_base, h_mono, -⟩ := id hT
    exact .inl ⟨s_prep, _, levelsOf sc, sc, hM, h, .inl ⟨by rw [h_lv]; exact levelsOf_congr h_ind fun _ => L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk h_pre, fun l ks' hl => by
      have hw := levelsOf_head_width h_base h_mono hl
      have := L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq h_ind
      omega⟩⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr ⟨h_top, h_seq, .inl h⟩))
  · exact absurd h h_left

/-- **One step of the flow key's fold over the scanner's levels** (item 656): the levels ride it;
behind the base close a confirmed `:` stands on the key's state over the scanner's levels
(`TKeyFrames0`, `TKeyStay0`), or on one of `flowKey_fold_step`'s two sides. -/
lemma flowKeyOn_fold_step {sp_start : SurfPos} {sc s' : ScannerState}
    (h_ok : scanNextToken sc = .ok (some s')) (h1 : 1 ≤ sc.flowLevel)
    (hF : FlowKeyOn sp_start sc) :
    (1 ≤ s'.flowLevel → FlowKeyOn sp_start s') ∧
      (s'.flowLevel = 0 → ∀ s_prep s'' : ScannerState,
        scanNextToken_preprocess s' = .ok (some (s_prep, ':')) → IndicatorStep s_prep s'' ':' →
        TKeyFrames0 false sp_start s' ∨ TKeyStay0 false sp_start s' ∨
          s_prep.simpleKey.pos.offset = s_prep.offset ∨
          ∃ l, s_prep.explicitKeyLine = some l ∧ l ≠ s_prep.line ∧ s_prep.simpleKey.pos.line = l) := by
  obtain ⟨s_key, k, ks, s_m, hM, hF, hl⟩ := hF
  have hS := flowKey_fold_step h_ok h1 hF
  have hB : ScanBundle sc ∧ sc.allowDirectives = false := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, ⟨-, -, h_ad⟩, -, hB, -⟩ := hF.1; exact ⟨hB, h_ad⟩
  obtain ⟨hB, h_ad⟩ := hB
  have hlv := levelsOf_flow_step h_ok h1 (walkKept_of_flow_step hB h_ok h1)
  have hM : L4YAML.Proofs.PendingKeySound.MarksLe s' s_m :=
    (L4YAML.Proofs.PendingKeySound.MarksLe.of_eq (flow_step_marks h_ok h1 h_ad).1
      (flow_step_marks h_ok h1 h_ad).2).trans hM
  refine ⟨fun h => ⟨s_key, k, ks, s_m, hM, hS.1 h, by rw [hlv]; exact hl⟩, fun h s_prep s'' h_pre h_c => ?_⟩
  rcases hS.2 h s_prep s'' h_pre h_c with hk | hr | hr
  · have hk := hk.remark hM
    obtain ⟨_, _, _, _, _, _, _, _, ⟨-, -, h_col, -⟩, -⟩ := (flow_fold_step sp_start sc s' h_ok h1 hF.1).2 h
    have h_key := ((flowKeyBase_step h_ok h1 hF.1 hF.2).2 h).2
    rcases hl with ⟨hl, hw⟩ | hl | hl
    · exact .inl ⟨by rw [pendLevels_of_eq (hlv.trans hl)]; exact hk, fun l ks' hl' => by
        rw [hlv, hl] at hl'; rw [h_key, h_col]; exact hw l ks' hl'⟩
    · exact .inr (.inl ⟨ks, hk, .inl (by rw [hlv, hl, h_key, h_col])⟩)
    · exact .inr (.inl ⟨ks, hk, .inr (by rw [hlv, hl, h_key, h_col])⟩)
  · exact .inr (.inr (.inl hr))
  · exact .inr (.inr (.inr hr))

/-- **What the fold owes once a base `[` / `{` is also read as a key** (item 656): `FramesFlowGap` at
`KF := KR ∧ (FlowKeyOn ∨ KS)`.  `KR` is what `K` freezes across the collection; `KS` stands for the
key's state where the open left none, owed only on one of `flowKeyOn_open`'s sides; the base close
hands `K` what a confirmed `:` behind it stands on. -/
structure FramesKeyGap (K KR KS : ScannerState → Prop) (input : String) : Prop where
  seed : K (scanSeed input)
  block : ∀ sc s', scanNextToken sc = .ok (some s') → sc.flowLevel = 0 → s'.flowLevel = 0 →
    Depth0 ⟨input.toList, 0⟩ sc → TFrames0 ⟨input.toList, 0⟩ sc → K sc →
    ((∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, '%')) → s_prep.col = 0 →
        scanDirective s_prep = .ok s' → s'.col = 0 ∧ s'.simpleKeyAllowed = false) →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → MarkerStep s_prep s' →
        sc.directivesPresent = true) →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
        ContentOwed ⟨input.toList, 0⟩ sc s_prep c) →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → IndicatorStep s_prep s' c →
        c = '-' ∨ c = '?' →
        IndicatorOwed ⟨input.toList, 0⟩ sc s_prep c) →
      TFrames0 ⟨input.toList, 0⟩ s') ∧ K s'
  /-- `[` / `{` at depth 0: `KS` is owed only on a side of the key's open. -/
  flowOpen : ∀ sc s', scanNextToken sc = .ok (some s') → sc.flowLevel = 0 → 1 ≤ s'.flowLevel →
    Depth0 ⟨input.toList, 0⟩ sc → TFrames0 ⟨input.toList, 0⟩ sc → K sc →
    (OpenOwed ⟨input.toList, 0⟩ sc s' → FlowInv ⟨input.toList, 0⟩ s') ∧
    (OpenResidue sc ∨ OpenOwed ⟨input.toList, 0⟩ sc s' → FlowFramesInv ⟨input.toList, 0⟩ s') ∧ KR s' ∧
    (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
      sc.directivesPresent = true ∨ FlowKeyResidue ⟨input.toList, 0⟩ sc s_prep →
      KS s')
  flowStep : ∀ sc s', scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel → 1 ≤ s'.flowLevel →
    KR sc → KR s' ∧ (KS sc → KS s')
  /-- The base `]` / `}`: `K` off `KR` and `KS`, or what a confirmed `:` behind the close stands on. -/
  flowClose : ∀ sc s', scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel → s'.flowLevel = 0 →
    Depth0 ⟨input.toList, 0⟩ s' → KR sc →
    (KS sc ∨ ∀ s_prep s'' : ScannerState,
      scanNextToken_preprocess s' = .ok (some (s_prep, ':')) → IndicatorStep s_prep s'' ':' →
      TKeyFrames0 false ⟨input.toList, 0⟩ s' ∨ TKeyStay0 false ⟨input.toList, 0⟩ s' ∨
        s_prep.simpleKey.pos.offset = s_prep.offset ∨
        ∃ l, s_prep.explicitKeyLine = some l ∧ l ≠ s_prep.line ∧ s_prep.simpleKey.pos.line = l) →
    (s'.col = 0 ∧ s'.simpleKeyAllowed = false → TFrames0 ⟨input.toList, 0⟩ s') ∧ K s'

/-- **The frames' flow gap with the key route joined** (item 656): the key's open is
`flowKeyOn_open`'s, its step and base close `flowKeyOn_fold_step`'s. -/
lemma FramesKeyGap.framesFlowGap {K KR KS : ScannerState → Prop} {input : String}
    (g : FramesKeyGap K KR KS input) :
    FramesFlowGap K (fun sc => KR sc ∧ (FlowKeyOn ⟨input.toList, 0⟩ sc ∨ KS sc)) input where
  seed := g.seed
  block := g.block
  flowOpen := fun sc s' h_ok h0 h1 hD hT hK => by
    obtain ⟨h_fin, h_fr, h_kr, h_ks⟩ := g.flowOpen sc s' h_ok h0 h1 hD hT hK
    obtain ⟨s_prep, c, h_pre, -⟩ := scanNextToken_keyStack h_ok
    exact ⟨h_fin, h_fr, h_kr,
      (flowKeyOn_open hT hD.2.1 hD.2.2 h_ok h0 h1 h_pre).imp_right (h_ks s_prep c h_pre)⟩
  flowStep := fun sc s' h_ok h1 h1' ⟨hR, hK⟩ =>
    ⟨(g.flowStep sc s' h_ok h1 h1' hR).1,
      hK.imp (fun h => (flowKeyOn_fold_step h_ok h1 h).1 h1')
        (g.flowStep sc s' h_ok h1 h1' hR).2⟩
  flowClose := fun sc s' h_ok h1 h0' hD ⟨hR, hK⟩ =>
    g.flowClose sc s' h_ok h1 h0' hD hR (hK.symm.imp_right fun h =>
      (flowKeyOn_fold_step h_ok h1 h).2 h0')

/-- **What the key's `:` reads at depth 0** (item 658): before an implicit key's `:`, the key's state
over the scanner's levels (`TKeyFrames0`, `TKeyStay0`), or the `:` is no inherited key's: its key is
saved at the `:` itself, none is possible, or it is saved on the line of a `?` pending on another line
(item 747: `scanValueClearKey` clears it).  A proposition of the
scanner state and its next landing; no index. -/
@[expose] def ColonKey (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∀ s_prep s'' : ScannerState, scanNextToken_preprocess sc = .ok (some (s_prep, ':')) →
    IndicatorStep s_prep s'' ':' →
    (∃ pr, TKeyFrames0 pr sp_start sc) ∨ (∃ pr, TKeyStay0 pr sp_start sc) ∨
      s_prep.simpleKey.pos.offset = s_prep.offset ∨ s_prep.simpleKey.possible = false ∨
      ∃ l, s_prep.explicitKeyLine = some l ∧ l ≠ s_prep.line ∧ s_prep.simpleKey.pos.line = l

/-- The sides on which the frames behind a `:` stay owed (items 659, 671, 694, 696), by the route that
leaves each.  At or left of the top level: `StayResidue`, or no mapping level at the `:`'s column, the sequence at
its key's column above it or not (item 745).
Right of it: `ColonOpenResidue` where the `:` reads the frames themselves (its key saved at the `:`,
or none possible), a `?` pending on another line, the key's state on the wrong side of the key's
column (its key not saved at the `:`: item 745), or `keyColon_of_keyFramesOn`'s residue (the `:` on its line's indentation, its key not at
the `:`). -/
@[expose] def ColonOwed (sp_start : SurfPos) (sc s_prep : ScannerState) : Prop :=
  ((s_prep.col : Int) ≤ s_prep.currentIndent ∧
      (StayResidue sp_start sc s_prep ':' ∨ ¬ ∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks ∨
        levelsOf s_prep = FrameLevel.seq s_prep.col :: FrameLevel.map s_prep.col :: ks)) ∨
    (s_prep.currentIndent < (s_prep.col : Int) ∧
      ((ColonOpenResidue sp_start sc s_prep ∧
          (s_prep.simpleKey.pos.offset = s_prep.offset ∨ s_prep.simpleKey.possible = false)) ∨
        (∃ l, s_prep.explicitKeyLine = some l ∧ l ≠ s_prep.line ∧
          (s_prep.simpleKey.pos.offset = s_prep.offset ∨ s_prep.simpleKey.possible = false ∨
            s_prep.simpleKey.pos.line = l)) ∨
        ((∃ pr, TKeyFrames0 pr sp_start sc) ∧ s_prep.simpleKey.pos.offset ≠ s_prep.offset ∧
          ¬ s_prep.currentIndent < (s_prep.simpleKey.pos.col : Int)) ∨
        ((∃ pr, TKeyStay0 pr sp_start sc) ∧ s_prep.simpleKey.pos.offset ≠ s_prep.offset ∧
          ¬ (s_prep.simpleKey.pos.col : Int) = s_prep.currentIndent) ∨
        (s_prep.simpleKey.pos.offset ≠ s_prep.offset ∧ LineStartLanding sc s_prep)))

/-- `ColonOwed`'s two sides on the key's state (item 820): right of the top level, the key saved
before the `:`, and the key's state on the wrong side of the key's column. -/
@[expose] def ColonKeySide (sp_start : SurfPos) (sc s_prep : ScannerState) : Prop :=
  s_prep.currentIndent < (s_prep.col : Int) ∧
    (((∃ pr, TKeyFrames0 pr sp_start sc) ∧ s_prep.simpleKey.pos.offset ≠ s_prep.offset ∧
        ¬ s_prep.currentIndent < (s_prep.simpleKey.pos.col : Int)) ∨
      ((∃ pr, TKeyStay0 pr sp_start sc) ∧ s_prep.simpleKey.pos.offset ≠ s_prep.offset ∧
        ¬ (s_prep.simpleKey.pos.col : Int) = s_prep.currentIndent))

/-- `ColonOwed`'s side on a pending `?` (item 822): right of the top level, a `?` pending on another
line, and no key the `:` can read (saved at the `:` behind a started node, none possible, or saved
on the `?`'s line).  A key saved at the `:` behind no node is §8.2.1's empty key (`emptyKeyNested`). -/
@[expose] def ColonExplicitSide (s_prep : ScannerState) : Prop :=
  s_prep.currentIndent < (s_prep.col : Int) ∧
    ∃ l, s_prep.explicitKeyLine = some l ∧ l ≠ s_prep.line ∧
      ((s_prep.simpleKey.pos.offset = s_prep.offset ∧ emptyKeyNested s_prep = false) ∨
        s_prep.simpleKey.possible = false ∨ s_prep.simpleKey.pos.line = l)

/-- `ColonOwed`'s side on a line start (item 827): right of the top level, the key not saved at the
`:`, and the `:` first on a line at or behind the park's cursor. -/
@[expose] def ColonLineSide (sc s_prep : ScannerState) : Prop :=
  s_prep.currentIndent < (s_prep.col : Int) ∧ s_prep.simpleKey.pos.offset ≠ s_prep.offset ∧
    LineStartLanding sc s_prep

/-- `ColonOwed`'s side on no key (item 829): right of the top level, `ColonOpenResidue`, and no key
possible. -/
@[expose] def ColonNoKeySide (sp_start : SurfPos) (sc s_prep : ScannerState) : Prop :=
  s_prep.currentIndent < (s_prep.col : Int) ∧ ColonOpenResidue sp_start sc s_prep ∧
    s_prep.simpleKey.possible = false

/-- `ColonOwed`'s other sides (items 820, 822, 827, 829), and the `:` on §8.2.1's empty key under a
`?` pending on another line (item 826: the scanner opens a level there; the frames' step is not proved). -/
@[expose] def ColonOwedRest (sp_start : SurfPos) (sc s_prep : ScannerState) : Prop :=
  ((s_prep.col : Int) ≤ s_prep.currentIndent ∧
      (StayResidue sp_start sc s_prep ':' ∨ ¬ ∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks ∨
        levelsOf s_prep = FrameLevel.seq s_prep.col :: FrameLevel.map s_prep.col :: ks)) ∨
    (s_prep.currentIndent < (s_prep.col : Int) ∧ ColonOpenResidue sp_start sc s_prep ∧
      s_prep.simpleKey.pos.offset = s_prep.offset) ∨
    (s_prep.currentIndent < (s_prep.col : Int) ∧ (∃ l, s_prep.explicitKeyLine = some l ∧ l ≠ s_prep.line) ∧
      s_prep.simpleKey.pos.offset = s_prep.offset ∧ emptyKeyNested s_prep = true)

lemma ColonOwed.split {sp_start : SurfPos} {sc s_prep : ScannerState} (h : ColonOwed sp_start sc s_prep) :
    ColonKeySide sp_start sc s_prep ∨ ColonExplicitSide s_prep ∨ ColonLineSide sc s_prep ∨
      ColonNoKeySide sp_start sc s_prep ∨ ColonOwedRest sp_start sc s_prep := by
  rcases h with h | ⟨hr, ⟨h, h' | h'⟩ | ⟨l, hl, hne, ho | hk⟩ | h | h | h⟩
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hr, h, h'⟩)))))
  · exact .inr (.inr (.inr (.inl ⟨hr, h, h'⟩)))
  · cases hn : emptyKeyNested s_prep
    · exact .inr (.inl ⟨hr, l, hl, hne, .inl ⟨ho, hn⟩⟩)
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨hr, ⟨l, hl, hne⟩, ho, hn⟩)))))
  · exact .inr (.inl ⟨hr, l, hl, hne, .inr hk⟩)
  · exact .inl ⟨hr, .inl h⟩
  · exact .inl ⟨hr, .inr h⟩
  · exact .inr (.inr (.inl ⟨hr, h⟩))

lemma ColonKeySide.owed {sp_start : SurfPos} {sc s_prep : ScannerState}
    (h : ColonKeySide sp_start sc s_prep) : ColonOwed sp_start sc s_prep :=
  .inr ⟨h.1, h.2.elim (fun h => .inr (.inr (.inl h))) (fun h => .inr (.inr (.inr (.inl h))))⟩

lemma ColonExplicitSide.owed {sp_start : SurfPos} {sc s_prep : ScannerState}
    (h : ColonExplicitSide s_prep) : ColonOwed sp_start sc s_prep :=
  .inr ⟨h.1, .inr (.inl (h.2.imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp_left And.left⟩))⟩

lemma ColonLineSide.owed {sp_start : SurfPos} {sc s_prep : ScannerState}
    (h : ColonLineSide sc s_prep) : ColonOwed sp_start sc s_prep :=
  .inr ⟨h.1, .inr (.inr (.inr (.inr h.2)))⟩

lemma ColonNoKeySide.owed {sp_start : SurfPos} {sc s_prep : ScannerState}
    (h : ColonNoKeySide sp_start sc s_prep) : ColonOwed sp_start sc s_prep :=
  .inr ⟨h.1, .inl ⟨h.2.1, .inr h.2.2⟩⟩

lemma ColonOwedRest.owed {sp_start : SurfPos} {sc s_prep : ScannerState}
    (h : ColonOwedRest sp_start sc s_prep) : ColonOwed sp_start sc s_prep := by
  rcases h with h | ⟨hr, h, h'⟩ | ⟨hr, ⟨l, hl, hne⟩, ho, -⟩
  · exact .inl h
  · exact .inr ⟨hr, .inl ⟨h, .inl h'⟩⟩
  · exact .inr ⟨hr, .inr (.inl ⟨l, hl, hne, .inl ho⟩)⟩

/-- Outside a flow, a preprocess that ends with the key flag up saved its key at the cursor. -/
lemma preprocess_fresh_of_flag {sc s_prep : ScannerState} {c : Char}
    (h_a : s_prep.simpleKeyAllowed = true) (h_noflow : s_prep.inFlow = false)
    (h : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    s_prep.simpleKey.pos = s_prep.currentPos := by
  obtain ⟨s_u, s_skip, -, h_save, -⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have h_al : s_u.simpleKeyAllowed = true := by
    rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
      L4YAML.Proofs.StreamAccum.saveSimpleKey_allowed] at h_a
    exact h_a
  have h_fl : s_u.inFlow = false := by
    rw [← L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_inFlow s_u,
      ← L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_inFlow, ← h_save]
    exact h_noflow
  rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
    L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_currentPos]
  unfold saveSimpleKey
  rw [ite_eq_right (by simp [h_fl]), ite_eq_left h_al]
  rfl

/-- **The block token first on its line has its key saved at it** (item 827): from a park at column 0
the flag is up (`h_ls`); from one off it, the walk crossed a break, which raises the flag
(`preprocess_some_ssl_comments_anyCol`), and a white run alone reaches no line start. -/
lemma lineStart_fresh {sc s_prep : ScannerState} {c : Char}
    (h_ls : sc.col = 0 → sc.simpleKeyAllowed = true) (h_nf : s_prep.inFlow = false)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h : LineStartLanding sc s_prep) : s_prep.simpleKey.pos.offset = s_prep.offset := by
  have h_in := L4YAML.Proofs.TabIndentBridge.preprocess_input h_pre
  have h_le := h.offset_le h_in
  suffices s_prep.simpleKey.pos = s_prep.currentPos by rw [this]; rfl
  by_cases h0 : sc.col = 0
  · exact (L4YAML.Proofs.EntryBoundaryLayout.preprocess_saved_key_fresh (h_ls h0) h_nf h_pre).2
  obtain ⟨sp_scan, -, -, h₁, -⟩ := h
  obtain ⟨sp_mid, sp_ws, sp_prep, h_d, hws, -, h₂, h_pk, -⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol sc sp_scan s_prep c h₁ h_pre
  rcases h_d with ⟨-, -, -, h_f⟩ | ⟨rfl, -⟩
  · exact preprocess_fresh_of_flag (h_f (by rw [h₁.col_eq]; exact h0) h_nf).2.2.1 h_nf h_pre
  · exfalso
    rcases h_pk with rfl | h_pk
    · obtain ⟨ws, hws', hcol, hbs⟩ := whites_bytes hws
      obtain ⟨pre, hpre, hb⟩ := h₁.input_prefix
      obtain ⟨pre', hpre', hb'⟩ := h₂.input_prefix
      have : pre' = pre ++ ws := by
        apply List.append_cancel_right (bs := sp_prep.chars)
        rw [← hpre', h_in, hpre, hws']; simp
      have e : s_prep.col + sc.offset = sc.col + s_prep.offset := by
        rw [← hb, ← hb', this, listByteSize_append, ← h₂.col_eq, ← h₁.col_eq, hcol, hbs]; omega
      omega
    · rw [L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre] at h_pk; cases h_pk

/-- `scanValueValidate` refuses a `:` right of the top level with a `?` pending on another line and
no key possible (`misindentedExplicitValue`). -/
lemma validate_explicit_refused {t : ScannerState} {l : Nat} (hp : t.simpleKey.possible = false)
    (hnf : t.inFlow = false) (hek : t.explicitKeyLine = some l) (hl : l ≠ t.line)
    (hr : t.currentIndent < (t.col : Int)) : scanValueValidate t ≠ .ok () := by
  intro h
  unfold scanValueValidate at h
  simp only [hp, hnf, hek, bind, Except.bind, pure, Except.pure, Bool.false_and, Bool.not_false,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h
  have h1 : (t.line == l) = false := by simpa using fun e => hl e.symm
  have h2 : ((t.col : Int) != t.currentIndent) = true := by simp; omega
  simp [h1, h2] at h

/-- **No block `:` right of the top level reads a key under a `?` pending on another line** (item
822): `scanValueClearKey` clears a key saved at the `:` or on the `?`'s line, and with none possible
`scanValueValidate` refuses the `:` off the `?`'s column. -/
lemma colon_explicit_refused {s s' : ScannerState}
    (h : scanNextToken_dispatchBlockIndicators s ':' = .ok (some s')) (hnf : s.inFlow = false)
    (hr : s.currentIndent < (s.col : Int)) {l : Nat} (hek : s.explicitKeyLine = some l) (hl : l ≠ s.line)
    (hk : (s.simpleKey.pos.offset = s.offset ∧ emptyKeyNested s = false) ∨
      s.simpleKey.possible = false ∨ s.simpleKey.pos.line = l) :
    False := by
  have hv := L4YAML.Proofs.EntryBoundaryLayout.scanValue_ok_validate_ok
    (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h)
  have hc := L4YAML.Proofs.PendingKeySound.scanValueClearKey_core s
  have hf := L4YAML.Proofs.StreamAccum.scanValueClearKey_fields s
  have hline : (scanValueClearKey s).line = s.line := by
    rcases L4YAML.Proofs.StreamAccum.scanValueClearKey_cases s with e | e <;> rw [e]
  have hp : (scanValueClearKey s).simpleKey.possible = false := by
    cases hpp : s.simpleKey.possible with
    | false =>
      rcases L4YAML.Proofs.StreamAccum.scanValueClearKey_cases s with e | e <;> rw [e]
      exact hpp
    | true =>
      have hl' : (s.line != l) = true := by simpa using fun e => hl e.symm
      unfold scanValueClearKey
      rw [hek]
      rcases hk with hk | hk | hk
      · simp [hpp, hk.1, hk.2, hl']
      · rw [hpp] at hk; cases hk
      · simp only [hpp, hk, hl', hnf, Bool.true_and, beq_self_eq_true, Bool.not_false, Bool.and_true]
        split <;> simp
  exact validate_explicit_refused hp
    (by unfold ScannerState.inFlow at hnf ⊢; rw [hc.2.2.1]; exact hnf)
    (hc.2.2.2.1.trans hek) (by rw [hline]; exact hl)
    (by unfold ScannerState.currentIndent; rw [hc.1, hf.2.1]; exact hr) hv

/-- The top level under a width every level is under. -/
lemma currentIndent_of_levels {sc : ScannerState} (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc) {k : Nat}
    (h : ∀ l ks, levelsOf sc = l :: ks → l.width < k) : sc.currentIndent < (k : Int) := by
  cases hl : levelsOf sc with
  | nil =>
    have hn := levelsOf_eq_nil_iff.mp hl
    have h_sz : sc.indents.size ≤ 1 := by
      have := congrArg List.length hn
      simp only [List.length_drop, Array.length_toList, List.length_nil] at this
      omega
    have hb := h_base
    unfold L4YAML.Proofs.IndentStackBase.SentinelBase at hb
    have hp := h_base.size_pos
    unfold ScannerState.currentIndent
    have : sc.indents.back? = some { column := -1, isSequence := false } := by
      rw [Array.back?_eq_getElem?, show sc.indents.size - 1 = 0 by omega]; exact hb
    rw [this]; simp; omega
  | cons l ks =>
    have := levelsOf_head_width h_base h_mono hl
    have := h l ks hl
    omega

/-- **The key's state stands on its side of the key's column at the key's `:`** (item 820): right
of the top level the preprocess popped nothing, and a key not saved at the `:` is the one behind it. -/
lemma colon_keyCol {sp_start : SurfPos} {sc s_prep : ScannerState}
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_right : s_prep.currentIndent < (s_prep.col : Int))
    (h_off : s_prep.simpleKey.pos.offset ≠ s_prep.offset) :
    ((∃ pr, TKeyFrames0 pr sp_start sc) → s_prep.currentIndent < (s_prep.simpleKey.pos.col : Int)) ∧
      ((∃ pr, TKeyStay0 pr sp_start sc) → (s_prep.simpleKey.pos.col : Int) = s_prep.currentIndent) := by
  have h_ind : s_prep.indents = sc.indents :=
    (L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0
      (fun _ => not_boundary_of_peek (L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre) (by decide) (by decide))) h_pre).resolve_right (by omega)
  have h_ci : s_prep.currentIndent = sc.currentIndent := by
    unfold ScannerState.currentIndent; rw [h_ind]
  have h_key : s_prep.simpleKey = sc.simpleKey := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape h_pre with ⟨-, h⟩ | h
    · exact absurd (by rw [h]; rfl) h_off
    · exact h
  rw [h_ci, h_key]
  refine ⟨fun ⟨pr, _, hk⟩ => currentIndent_of_levels h_base h_mono hk, fun ⟨pr, ks, _, hl⟩ => ?_⟩
  rcases hl with hl | hl <;> exact levelsOf_head_width h_base h_mono hl

/-- **`ColonWalk` PAID at every block `:`** (item 733), off the scanner's bundle: the preprocess
leaves the key's slots reserved with no `-` behind them (`SavedKey.Inv`, `AllKeysPlaceholderInv`), the
stack ordered with its top at or left of the cursor (`Mono`, `ColFloor`) and at or left of a key on
the cursor's line (`LiveKeyTop`); `scanValue` refuses a key off that line. -/
lemma colonWalk_of_step {sc s_prep s' : ScannerState} (b : ScanBundle sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':') : ColonWalk s_prep s' := by
  have h_fl : s_prep.flowLevel = 0 := by
    rw [L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have h_noflow : s_prep.inFlow = false := by unfold ScannerState.inFlow; rw [h_fl]; rfl
  have hr := b.saved.1.preprocess h_pre
  have hph := (L4YAML.Proofs.ScannerPlainScalarValid.preprocess_preserves_AllKeysPlaceholderInv _ _ _ h_pre b.akpi).1
  have hm := L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre b.mono
  have hfloor : s_prep.currentIndent ≤ (s_prep.col : Int) :=
    (L4YAML.Proofs.ColFloor.preprocess_colfloor h_pre b.cf b.base).floor
      (L4YAML.Proofs.StreamAccum.preprocess_nic_false_of_noflow _ _ _ h_pre h_noflow)
  have hlk := (L4YAML.Proofs.ColFloor.preprocess_LiveKeyTop h_pre b.lkt b.cf).1
  have main : ∀ sd : ScannerState, sd.simpleKey = s_prep.simpleKey → sd.line = s_prep.line →
      sd.col = s_prep.col → sd.indents = s_prep.indents → sd.tokens = s_prep.tokens →
      sd.simpleKeyStack = s_prep.simpleKeyStack → sd.explicitKeyLine = s_prep.explicitKeyLine →
      sd.offset = s_prep.offset → sd.inFlow = false →
      scanNextToken_dispatchBlockIndicators sd ':' = .ok (some s') → ColonWalk s_prep s' := by
    intro sd hsk hln hcl hin htk hst hek hof hfl hdd
    have hv := L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue hdd
    have hci : sd.currentIndent = s_prep.currentIndent := by simp [ScannerState.currentIndent, hin]
    have hck : (scanValueClearKey sd).simpleKey = (scanValueClearKey s_prep).simpleKey := by
      have hen : emptyKeyNested sd = emptyKeyNested s_prep := by
        unfold emptyKeyNested
        rw [hci, hsk, hcl, htk, show sd.inFlow = s_prep.inFlow by rw [hfl, h_noflow]]
      unfold scanValueClearKey
      rw [hek, hsk, hln, hof, hen, show sd.inFlow = s_prep.inFlow by rw [hfl, h_noflow]]
      repeat' split
      all_goals first | rfl | exact hsk
    have hkt : (scanValueClearKey sd).simpleKey.possible = true →
        sd.currentIndent ≤ ((scanValueClearKey sd).simpleKey.pos.col : Int) := by
      intro hp
      have he := clearKey_possible hp
      have hline := L4YAML.Proofs.StreamAccum.scanValueValidate_ok_keyLine
        (L4YAML.Proofs.EntryBoundaryLayout.scanValue_ok_validate_ok hv)
        (by rw [(L4YAML.Proofs.PreprocessIndentStable.scanValueClearKey_fields sd).2.2.1]; exact hfl) hp
      rw [(L4YAML.Proofs.PreprocessIndentStable.scanValueClearKey_fields sd).2.2.2.2.2.1, he, hsk, hln] at hline
      rw [he, hsk] at hp ⊢
      rw [hci]
      rcases hlk hp hline with h | h
      · rw [h]; exact hfloor
      · exact h.1
    have hfr := scanValue_frames hv hfl
      ⟨fun hp => by rw [hsk] at hp ⊢; unfold L4YAML.Proofs.DirectiveRuns.vals; rw [htk]; exact hr.1 hp,
        by unfold L4YAML.Proofs.DirectiveRuns.vals; rw [htk, hst]; exact hr.2⟩
      (fun hp => by rw [hsk] at hp ⊢; rw [htk]; exact hph hp)
      (by unfold L4YAML.Proofs.IndentStackMono.Mono; rw [hin]; exact hm)
      (by rw [hci, hcl]; exact hfloor) hkt
    have hshut : ColonShut sd ↔ ColonShut s_prep := by
      unfold ColonShut; rw [hck, hci, hcl]
    have hws : WalkShut sd s' ↔ WalkShut s_prep s' := by unfold WalkShut; rw [hin, htk]
    have hwk : WalkKept sd s' ↔ WalkKept s_prep s' := by unfold WalkKept; rw [hin, htk]
    unfold ColonWalk
    split
    · rename_i h; exact hws.mp (hfr.1 (hshut.mpr h))
    · rename_i h; exact hwk.mp (hfr.2 fun h' => h (hshut.mp h'))
  exact main _ (by split <;> rfl) (by split <;> rfl) (by split <;> rfl) (by split <;> rfl)
    (by split <;> rfl) (by split <;> rfl) (by split <;> rfl) (by split <;> rfl)
    (by unfold ScannerState.inFlow at h_noflow ⊢; split <;> exact h_noflow) h_c.2

/-- **The `:` off `ColonKey` and the frames' state** (items 658, 659): the frames' state behind the
`:` — the implicit key's by its key's state, the `:` that saves its own key or has none by
`colonStay_of_frames0` at a mapping level's column and `colonOpen_of_frames0` right of the top level —
or `ColonOwed`. -/
lemma keyColon_of_colonKey {sp_start : SurfPos} {sc s_prep s' : ScannerState}
    (hT : TFrames0 sp_start sc) (hK : ColonKey sp_start sc) (h0 : sc.flowLevel = 0)
    (h_akpi : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv sc)
    (h_sound : L4YAML.Proofs.PendingKeySound.Sound sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, ':')))
    (h_c : IndicatorStep s_prep s' ':') (h_walk : ColonWalk s_prep s') (h_ok : scanNextToken sc = .ok (some s')) :
    TFrames0 sp_start s' ∨ ColonOwed sp_start sc s_prep := by
  have hb : TFrames0At sp_start sc s' → TFrames0 sp_start s' :=
    TFrames0At.back_step hT h_ok h_pre (h_c.not_boundary h_pre)
  by_cases h_left : (s_prep.col : Int) ≤ s_prep.currentIndent
  · by_cases h_top : ∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks ∨
        levelsOf s_prep = FrameLevel.seq s_prep.col :: FrameLevel.map s_prep.col :: ks
    · obtain ⟨ks, h_top⟩ := h_top
      exact (colonStay_of_frames0 hT h0 h_akpi h_sound h_pre h_c h_walk h_left h_top (dangling_none_of_step h_ok h_pre)).imp hb
        fun h => .inl ⟨h_left, .inl h⟩
    · exact .inr (.inl ⟨h_left, .inr h_top⟩)
  have h_rightc : s_prep.currentIndent < (s_prep.col : Int) := by omega
  have h_open : s_prep.simpleKey.pos.offset = s_prep.offset ∨ s_prep.simpleKey.possible = false →
      TFrames0 sp_start s' ∨ ColonOwed sp_start sc s_prep := fun hg => by
    rcases colonOpen_of_frames0 hT h0 h_akpi h_sound h_pre h_c h_walk with h | h | h | ⟨l, hl, hne⟩
    · exact .inl (hb h)
    · exact .inr (.inr ⟨h_rightc, .inl ⟨h, hg⟩⟩)
    · exact absurd h_left (fun _ => h_left h)
    · exact .inr (.inr ⟨h_rightc, .inr (.inl ⟨l, hl, hne,
        hg.elim .inl (fun h => .inr (.inl h))⟩)⟩)
  by_cases h_behind : s_prep.simpleKey.pos.offset = s_prep.offset
  · exact h_open (.inl h_behind)
  -- item 747: a `?` pending on another line leaves a key saved off its line and off the `:`
  by_cases h_ek : ∃ l, s_prep.explicitKeyLine = some l ∧ l ≠ s_prep.line ∧ s_prep.simpleKey.pos.line = l
  · obtain ⟨l, hl, hne, hkl⟩ := h_ek
    exact .inr (.inr ⟨h_rightc, .inr (.inl ⟨l, hl, hne, .inr (.inr hkl)⟩)⟩)
  have h_nek : KeyKept s_prep := fun l hl =>
    Classical.byContradiction fun hn => h_ek ⟨l, hl, fun h => hn (.inl h),
      Classical.byContradiction fun h => hn (.inr ⟨h_behind, h⟩)⟩
  rcases hK s_prep s' h_pre h_c with ⟨pr, hF⟩ | ⟨pr, hS⟩ | h | h | h
  · by_cases h_right : s_prep.currentIndent < (s_prep.simpleKey.pos.col : Int)
    · exact (keyColon_of_keyFrames0 hF h0 h_akpi h_sound h_pre h_c h_walk h_behind h_rightc h_right h_nek).imp hb
        fun h => .inr ⟨h_rightc, .inr (.inr (.inr (.inr ⟨h_behind, h⟩)))⟩
    · exact .inr (.inr ⟨h_rightc, .inr (.inr (.inl ⟨⟨pr, hF⟩, h_behind, h_right⟩))⟩)
  · by_cases h_at : (s_prep.simpleKey.pos.col : Int) = s_prep.currentIndent
    · exact (keyColon_of_keyStay0 hS h0 h_akpi h_sound h_pre h_c h_walk h_behind h_rightc h_at h_nek).imp hb
        fun h => .inr ⟨h_rightc, .inr (.inr (.inr (.inr ⟨h_behind, h⟩)))⟩
    · exact .inr (.inr ⟨h_rightc, .inr (.inr (.inr (.inl ⟨⟨pr, hS⟩, h_behind, h_at⟩)))⟩)
  · exact absurd h h_behind
  · exact h_open (.inr h)
  · exact absurd h h_ek

/-- **`ColonKey` where a key may be saved** (item 659): at depth 0 with `simpleKeyAllowed`, the next
landing saves its key at the cursor, so a `:` there has its key at the `:` itself.  Every block
indicator and both markers leave the flag up. -/
lemma colonKey_of_allowed {sp_start : SurfPos} {sc : ScannerState}
    (h0 : sc.flowLevel = 0) (h_a : sc.simpleKeyAllowed = true) : ColonKey sp_start sc := by
  intro s_prep _ h_pre _
  have h_fl : s_prep.inFlow = false := by
    have := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre
    simp [ScannerState.inFlow, this, h0]
  exact .inr (.inr (.inl (by
    rw [(L4YAML.Proofs.EntryBoundaryLayout.preprocess_saved_key_fresh h_a h_fl h_pre).2]; rfl)))

/-- **A landing behind a tab** (item 678): a tab among the landing's column of characters before it in
the scanner's input.  What a line start's white run with a tab in it leaves on the state. -/
@[expose] def LandingBehindTab (s : ScannerState) : Prop :=
  ∃ pre ws rest, s.input.toList = pre ++ ws ++ rest ∧ listByteSize (pre ++ ws) = s.offset ∧
    ws.length = s.col ∧ '\t' ∈ ws

/-- **`KeyWhiteRun` is the scanner's to refute** (item 672, in the library at item 678): on it the
landing is on the park's line across white space (column and offset move together, the park off
column 0), or a line start of the park's input stands between. -/
lemma KeyWhiteRun.offsets {sc s_prep : ScannerState} (h : KeyWhiteRun sc s_prep)
    (h_in : s_prep.input = sc.input) :
    (sc.col ≠ 0 ∧ s_prep.col + sc.offset = sc.col + s_prep.offset) ∨
      sc.offset + s_prep.col ≤ s_prep.offset := by
  obtain ⟨sp_scan, sp_prep, sp_l, h₁, h₂, hw, ⟨rfl, hc⟩ | ⟨h0, ⟨t, ht⟩, -⟩⟩ := h
  · obtain ⟨ws, hws, hcol, hbs⟩ := whites_bytes hw
    obtain ⟨pre, hpre, hb⟩ := h₁.input_prefix
    obtain ⟨pre', hpre', hb'⟩ := h₂.input_prefix
    have : pre' = pre ++ ws := by
      apply List.append_cancel_right (bs := sp_prep.chars)
      rw [← hpre', h_in, hpre, hws]; simp
    refine .inl ⟨by rw [← h₁.col_eq]; exact hc, ?_⟩
    rw [← hb, ← hb', this, listByteSize_append, ← h₂.col_eq, ← h₁.col_eq, hcol, hbs]
    omega
  · exact .inr (LineStartLanding.offset_le ⟨sp_scan, sp_prep, sp_l, h₁, h₂, h0, ⟨t, ht⟩, hw⟩ h_in)

/-- **`StayResidue`'s white-run side is the scanner's to refute** (item 689): on it the indicator is on
the finished node's line (column and offset move together, the node's end off column 0). -/
lemma stayRun_offsets {sc s_prep : ScannerState}
    (h : ∃ sp_scan sp_prep, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_prep ∧
      GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0)
    (h_in : s_prep.input = sc.input) :
    sc.col ≠ 0 ∧ s_prep.col + sc.offset = sc.col + s_prep.offset := by
  obtain ⟨sp_scan, sp_prep, h₁, h₂, hw, hc⟩ := h
  obtain ⟨ws, hws, hcol, hbs⟩ := whites_bytes hw
  obtain ⟨pre, hpre, hb⟩ := h₁.input_prefix
  obtain ⟨pre', hpre', hb'⟩ := h₂.input_prefix
  have : pre' = pre ++ ws := by
    apply List.append_cancel_right (bs := sp_prep.chars)
    rw [← hpre', h_in, hpre, hws]; simp
  refine ⟨by rw [← h₁.col_eq]; exact hc, ?_⟩
  rw [← hb, ← hb', this, listByteSize_append, ← h₂.col_eq, ← h₁.col_eq, hcol, hbs]
  omega

/-- Off the park's line, `KeyWhiteRun` leaves a tab in the landing's column of characters. -/
lemma KeyWhiteRun.tab {sc s_prep : ScannerState} (h : KeyWhiteRun sc s_prep)
    (h_off : sc.col = 0 ∨ s_prep.col + sc.offset ≠ sc.col + s_prep.offset)
    (h_in : s_prep.input = sc.input) : LandingBehindTab s_prep := by
  obtain ⟨sp_scan, sp_prep, sp_l, h₁, h₂, hw, ⟨rfl, hc⟩ | ⟨h0, ⟨t, ht⟩, sa, sb, hw1, hs, hh, hw2⟩⟩ := id h
  · rcases h.offsets h_in with ⟨h1, h2⟩ | h1
    · rcases h_off with h3 | h3
      · exact absurd h3 h1
      · exact absurd h2 h3
    · rcases h_off with h3 | h3
      · exact absurd (by rw [h₁.col_eq]; exact h3) hc
      · obtain ⟨ws, hws, hcol, hbs⟩ := whites_bytes hw
        obtain ⟨pre, hpre, hb⟩ := h₁.input_prefix
        obtain ⟨pre', hpre', hb'⟩ := h₂.input_prefix
        have : pre' = pre ++ ws := by
          apply List.append_cancel_right (bs := sp_prep.chars)
          rw [← hpre', h_in, hpre, hws]; simp
        refine absurd ?_ h3
        rw [← hb, ← hb', this, listByteSize_append, ← h₂.col_eq, ← h₁.col_eq, hcol, hbs]; omega
  · obtain ⟨w1, hw1c, -, -⟩ := whites_bytes hw1
    obtain ⟨w2, hw2c, -, -⟩ := whites_bytes hw2
    obtain ⟨pre, hpre, -⟩ := h₁.input_prefix
    obtain ⟨pre', hpre', hb'⟩ := h₂.input_prefix
    have hsa : sa.chars = '\t' :: sb.chars := by
      cases hs with
      | space rest col => simp at hh
      | tab rest col => rfl
    obtain ⟨wl, hwl, hcl, -⟩ := whites_bytes hw
    have hwl' : wl = w1 ++ '\t' :: w2 := by
      apply List.append_cancel_right (bs := sp_prep.chars)
      rw [← hwl, hw1c, hsa, hw2c]; simp
    have hp : pre' = (pre ++ t) ++ wl := by
      apply List.append_cancel_right (bs := sp_prep.chars)
      rw [← hpre', h_in, hpre, ← ht, hwl]; simp
    exact ⟨pre ++ t, wl, sp_prep.chars, by rw [← hp]; exact hpre', by rw [← hp]; exact hb',
      by rw [← h₂.col_eq, hcl, h0]; omega, by rw [hwl']; simp⟩

/-- An indentation run's characters: its width in spaces. -/
lemma sindent_chars {j : Nat} {a b : SurfPos} (h : SIndent j a b) :
    a.chars = List.replicate j ' ' ++ b.chars := by
  induction h with
  | zero => rfl
  | succ n rest col s' _ ih => simp only at ih; simp [List.replicate_succ, ih]

/-- An under-run landing stands left of the floor, or behind a tab (items 678, 723). -/
lemma underRun_landing {m : Nat} {sc s_prep : ScannerState} {sp_scan sp_prep sp_mid : SurfPos}
    (hfl : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m) (h₁ : ScannerSurfCorr sc sp_scan)
    (h₂ : ScannerSurfCorr s_prep sp_prep) (hssl : SSLComments sp_scan sp_mid) (h0 : sp_mid.col = 0)
    (hu : L4YAML.Proofs.FlowIndexLift.WhiteRunUnderRun m sp_mid sp_prep)
    (h_in : s_prep.input = sc.input) :
    s_prep.col < L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf sc ∨ LandingBehindTab s_prep := by
  obtain ⟨j, sx, hj, hi, hw, hd⟩ := hu
  have hcx : sx.col = j := by rw [L4YAML.Proofs.LandingTab.SIndent_col' hi, h0]; omega
  obtain ⟨ws, hws, hcol, -⟩ := whites_bytes hw
  cases ws with
  | nil =>
    refine .inl ?_
    have := hfl.2
    rw [← h₂.col_eq, hcol, hcx]; simp only [List.length_nil]; omega
  | cons w ws =>
    rcases hd with rfl | hd
    · simp at hcol
    have hwt : w = '\t' := by rw [hws] at hd; simpa using hd
    obtain ⟨t, ht⟩ := sslComments_suffix hssl
    obtain ⟨pre, hpre, -⟩ := h₁.input_prefix
    obtain ⟨pre', hpre', hb'⟩ := h₂.input_prefix
    have hp : pre' = (pre ++ t) ++ (List.replicate j ' ' ++ w :: ws) := by
      apply List.append_cancel_right (bs := sp_prep.chars)
      rw [← hpre', h_in, hpre, ← ht, sindent_chars hi, hws]; simp
    exact .inr ⟨pre ++ t, List.replicate j ' ' ++ w :: ws, sp_prep.chars, by rw [← hp]; exact hpre',
      by rw [← hp]; exact hb', by rw [← h₂.col_eq, hcol, hcx]; simp, by rw [hwt]; simp⟩

/-- **A landing right of the top level stands at or right of every park's floor** (item 755), for
every input: the preprocess that lands right of the top level popped nothing
(`preprocess_indents_or_underIndent`), and the floor is one past the top level. -/
lemma floor_of_right {sc s_prep : ScannerState} {c : Char}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_nb : ¬ (s_prep.col = 0 ∧ atDocumentBoundary s_prep = true))
    (h_right : s_prep.currentIndent < (s_prep.col : Int)) :
    L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf sc ≤ s_prep.col := by
  rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := h_nb) h_pre with h | h
  · have := L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq h
    unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf
    omega
  · omega

/-- **`OpenUnderRun` is the scanner's to refute** (item 678): on it a level is open and the landing
stands left of the park's floor, or behind a tab. -/
lemma OpenUnderRun.landing {sp_start : SurfPos} {sc s_prep : ScannerState} {c : Char}
    (h : OpenUnderRun sp_start sc s_prep c) (h_in : s_prep.input = sc.input) :
    s_prep.col < L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf sc ∨ LandingBehindTab s_prep := by
  obtain ⟨m, sp_scan, sp_prep, sp_mid, -, -, -, hfl, -, h₁, h₂, hssl, h0, hu⟩ := h
  exact underRun_landing hfl h₁ h₂ hssl h0 hu h_in

/-- **`PropUnderRun` is the scanner's to refute** (item 723). -/
lemma PropUnderRun.landing {sc s_prep : ScannerState}
    (h : PropUnderRun sc s_prep) (h_in : s_prep.input = sc.input) :
    s_prep.col < L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf sc ∨ LandingBehindTab s_prep := by
  obtain ⟨m, sp_scan, sp_prep, sp_mid, hfl, h₁, h₂, hssl, h0, hu⟩ := h
  exact underRun_landing hfl h₁ h₂ hssl h0 hu h_in

/-- **An under-run's landing stands left of the floor** (item 857): from a park off its line's start,
or with no level open, the tab half of `WhiteRunUnderRun` is §6.1's refusal (`flowInterior_underRunTab_refuted`). -/
lemma underRun_col {m : Nat} {sc s_prep : ScannerState} {c : Char} {sp_scan sp_prep sp_mid : SurfPos}
    (hfl : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m) (h₁ : ScannerSurfCorr sc sp_scan)
    (h₂ : ScannerSurfCorr s_prep sp_prep) (hssl : SSLComments sp_scan sp_mid) (h0 : sp_mid.col = 0)
    (hu : L4YAML.Proofs.FlowIndexLift.WhiteRunUnderRun m sp_mid sp_prep)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) (h_c : c ≠ '#')
    (h_col : 0 < sc.col ∨ sc.currentIndent < 0) :
    s_prep.col < L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf sc := by
  obtain ⟨j, sx, hj, hi, hw, hd⟩ := hu
  have h_col : 0 < sc.col := by
    rcases h_col with h | h
    · exact h
    · exfalso
      have := hfl.2
      unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf at this
      omega
  have hcx : sx.col = j := by rw [L4YAML.Proofs.LandingTab.SIndent_col' hi, h0]; omega
  obtain ⟨ws, hws, hcol, -⟩ := whites_bytes hw
  rcases hd with rfl | hd
  · have := hfl.2
    rw [← h₂.col_eq]; omega
  exfalso
  obtain ⟨sp_mid', sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk, h_lt⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol sc sp_scan s_prep c h₁ h_pre
  obtain rfl := ScannerSurfCorr_unique h₂ h_corr_p
  obtain rfl : sp_prep = sp_ws := by
    cases h_pk with
    | inl h => exact h
    | inr h => rw [L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre] at h; cases h
  obtain ⟨ws', hws', hcol', -⟩ := whites_bytes h_ws
  obtain ⟨t, ht⟩ := sslComments_suffix hssl
  have hmc := sindent_chars hi
  have hsc : sp_scan.col = sc.col := h₁.col_eq
  have hlen := congrArg List.length ht
  rw [hmc, hws] at hlen
  simp only [List.length_append, List.length_replicate] at hlen
  rcases h_disj with ⟨h_from, hc0, -⟩ | ⟨rfl, -⟩
  · obtain ⟨t', ht'⟩ := L4YAML.Proofs.StreamAccum.sslCommentsFrom_suffix h_from
    have hlen' := congrArg List.length ht'
    rw [hws'] at hlen'
    simp only [List.length_append] at hlen'
    have he : sp_mid' = sp_mid := by
      apply L4YAML.Proofs.LandingTab.surfpos_eq _ (by rw [hc0, h0])
      have hl : t'.length = t.length := by omega
      have := ht'.trans ht.symm
      exact (List.append_inj this hl).2
    subst he
    exact L4YAML.Proofs.StreamAccum.flowInterior_underRunTab_refuted hfl.2
      (h_lt) (fun h => by rw [h] at h0; omega) h0 hj hi hd h_c h_pre
  · have hlen' := congrArg List.length hws'
    simp only [List.length_append] at hlen'
    omega

/-- **`OpenUnderRun` off a park right of its line's start** (item 857): the landing stands left of the
park's floor. -/
lemma OpenUnderRun.col {sp_start : SurfPos} {sc s_prep : ScannerState} {c : Char}
    (h : OpenUnderRun sp_start sc s_prep c)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) (h_c : c ≠ '#')
    (h_col : 0 < sc.col ∨ sc.currentIndent < 0) :
    s_prep.col < L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf sc := by
  obtain ⟨m, sp_scan, sp_prep, sp_mid, -, -, -, hfl, -, h₁, h₂, hssl, h0, hu⟩ := h
  exact underRun_col hfl h₁ h₂ hssl h0 hu h_pre h_c h_col

/-- **`PropUnderRun` off a park right of its line's start** (item 857). -/
lemma PropUnderRun.col {sc s_prep : ScannerState} {c : Char}
    (h : PropUnderRun sc s_prep)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) (h_c : c ≠ '#')
    (h_col : 0 < sc.col ∨ sc.currentIndent < 0) :
    s_prep.col < L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf sc := by
  obtain ⟨m, sp_scan, sp_prep, sp_mid, hfl, h₁, h₂, hssl, h0, hu⟩ := h
  exact underRun_col hfl h₁ h₂ hssl h0 hu h_pre h_c h_col

/-- A body whose key was saved at its start and that keys no `:` (items 759, 761, 765): over a line
break (`colonKey_of_multiline`), on an implicit value's line (`colonKey_of_valueLine`), or at the top
sequence level's column (`colonKey_of_seqColumn`).  There `ColonKey` holds with no key's state.
Reads two states. -/
@[expose] def SavedBody (s_prep s' : ScannerState) (c : Char) : Prop :=
  c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!' ∧ s_prep.simpleKeyAllowed = true ∧
    (s'.line ≠ s_prep.line ∨ s_prep.implicitValueLine = some s_prep.line ∨
      ∃ top, s_prep.indents.back? = some top ∧ top.isSequence = true ∧ top.column = (s_prep.col : Int))

/-- The sides on which `ColonKey` stays owed behind a content step: a block scalar; or,
off `SavedBody` (items 759, 761), a node over a line break, at a mapping level's column the later
entry's residue (`keyStay_of_frames0`), elsewhere a residue of `keyContent_of_frames0` (item 679). -/
@[expose] def KeyOwed (sp_start : SurfPos) (sc s_prep s' : ScannerState) (c : Char) : Prop :=
  c = '|' ∨ c = '>' ∨
    (¬ SavedBody s_prep s' c ∧ (s'.line ≠ s_prep.line ∨
      (s'.line = s_prep.line ∧
        (((∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks) ∧ KeyStayResidue sc s_prep) ∨
        ((¬ ∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks) ∧ ¬ SeqTop s_prep ∧
          (KeyResidue sp_start sc s_prep ∨
            (s_prep.col : Int) ≤ s_prep.currentIndent)) ∨
        (SeqTop s_prep ∧ KeyStayResidue sc s_prep)))))

/-- `SavedBody` owes no key's state (items 759, 761). -/
lemma SavedBody.not_keyOwed {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (h : SavedBody s_prep s' c) (h1 : c ≠ '|') (h2 : c ≠ '>') : ¬ KeyOwed sp_start sc s_prep s' c := by
  rintro (hc | hc | ⟨hn, -⟩)
  · exact h1 hc
  · exact h2 hc
  · exact hn h

/-- **`KeyOwed` is the scanner's to refute** (items 678, 679): a one-line node that is no block
scalar or property, its landing off the park's line and behind no tab, owes nothing at a mapping
level's column; elsewhere, where its park is behind no finished node and off a closed line start and
its landing is right of the top level and at or right of the park's floor. -/
lemma not_keyOwed {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_nb : ¬ (s_prep.col = 0 ∧ atDocumentBoundary s_prep = true))
    (h_c : c ≠ '|' ∧ c ≠ '>')
    (h_line : s'.line = s_prep.line)
    (h_same : (sc.col = 0 ∨ s_prep.col + sc.offset ≠ sc.col + s_prep.offset) ∨
      (sc.allowDirectives = false ∧ EntryLast sc ∧ s_prep.line ≤ sc.line ∧ ¬ RunTab sc s_prep ∧
        ¬ ∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks))
    (h_tab : ¬ LandingBehindTab s_prep)
    (h_route : ((∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks) ∨ SeqTop s_prep) ∨
      ((sc.offset = 0 ∨ ¬ FinishedLast sc) ∧ (sc.col ≠ 0 ∨ sc.allowDirectives = true) ∧
        s_prep.currentIndent < (s_prep.col : Int)))
    (h_sq : SeqTop s_prep → sc.col = 0 ∨ s_prep.col + sc.offset ≠ sc.col + s_prep.offset) :
    ¬ KeyOwed sp_start sc s_prep s' c := by
  replace h_route : ((∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks) ∨ SeqTop s_prep) ∨
      ((sc.offset = 0 ∨ ¬ FinishedLast sc) ∧ (sc.col ≠ 0 ∨ sc.allowDirectives = true) ∧
        s_prep.currentIndent < (s_prep.col : Int) ∧
        L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf sc ≤ s_prep.col) :=
    h_route.imp id fun ⟨a, b, c', ⟩ => ⟨a, b, c', floor_of_right (h_nb := h_nb) h_pre c'⟩
  have h_in := L4YAML.Proofs.TabIndentBridge.preprocess_input h_pre
  have h_pk := L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre
  have h_white : (sc.col = 0 ∨ s_prep.col + sc.offset ≠ sc.col + s_prep.offset) → ¬ KeyWhiteRun sc s_prep :=
    fun h_same h => by
    rcases h.offsets h_in with ⟨h1, h2⟩ | -
    · rcases h_same with h3 | h3
      · exact h1 h3
      · exact h3 h2
    · exact h_tab (h.tab h_same h_in)
  have h_guard : KeyWhiteRun sc s_prep ∧ CompactGuard sc s_prep → False := fun ⟨hw, hg⟩ => by
    rcases h_same with h_same | ⟨h1, h2, h3, h4, h5⟩
    · exact h_white h_same hw
    · rcases hg h1 h2 h5 with h | h
      · omega
      · exact h4 h
  rintro (h | h | ⟨-, h | ⟨-, ⟨h_t, h⟩ | ⟨h_nt, h_nst, h⟩ | ⟨h_st, h⟩⟩⟩)
  rotate_right 1
  · exact h_white (h_sq h_st) h
  · exact h_c.1 h
  · exact h_c.2 h
  · exact h h_line
  · rcases h_same with h_same | ⟨-, -, -, -, h5⟩
    · exact h_white h_same h
    · exact h5 h_t
  · rcases h_route with h_top | ⟨h_fin, h_ls, h_right, h_floor⟩
    · exact h_top.elim h_nt h_nst
    have h_of : ¬ OpenFinished sp_start sc := fun ⟨_, _, _, _, _, h_off, h_last⟩ => by
      rcases h_fin with h | h
      · omega
      · exact h h_last
    rcases h with h | h
    · rcases h with h | ⟨_, h_corr, hz, h_nd⟩ | h | h
      · exact h_of h
      · rcases h_ls with h | h
        · exact h (by rw [← h_corr.col_eq]; exact hz)
        · rw [h] at h_nd; cases h_nd
      · exact h_guard h
      · exact h_nt h.2.2
    · omega

/-- A body's dispatch leaves a possible saved key where it stood (item 759): the scalar scans keep
`simpleKey`, the quoted ones up to `endLine`, and a block scalar clears it. -/
lemma dispatchContent_key_pos {s s' : ScannerState} {c : Char}
    (hok : scanNextToken_dispatchContent s c = .ok s')
    (h1 : c ≠ '&') (h2 : c ≠ '*') (h3 : c ≠ '!') (hp : s'.simpleKey.possible = true) :
    s'.simpleKey.pos = s.simpleKey.pos := by
  by_cases hbs : c = '|' ∨ c = '>'
  · rw [L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_simpleKey_false hbs hok] at hp; cases hp
  unfold scanNextToken_dispatchContent at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · rename_i heq; exact absurd (by simpa using heq) h1
  split at hok
  · rename_i heq; exact absurd (by simpa using heq) h2
  split at hok
  · rename_i heq; exact absurd (by simpa using heq) h3
  split at hok
  · rename_i heq
    exact absurd (by simpa using heq) hbs
  split at hok
  · split at hok
    · cases hok
    · rename_i s₁ h_s
      have hk := L4YAML.Proofs.ScannerCorrectness.scanDoubleQuoted_preserves_simpleKey _ _ h_s
      have h := Except.ok.inj hok; subst h
      split
      · show s₁.simpleKey.pos = _; rw [hk]
      · rw [hk]
  split at hok
  · split at hok
    · cases hok
    · rename_i s₁ h_s
      have hk := L4YAML.Proofs.ScannerCorrectness.scanSingleQuoted_preserves_simpleKey _ _ h_s
      have h := Except.ok.inj hok; subst h
      split
      · show s₁.simpleKey.pos = _; rw [hk]
      · rw [hk]
  split at hok
  · rw [L4YAML.Proofs.ScannerCorrectness.scanPlainScalar_preserves_simpleKey _ _ hok]
  · cases hok

/-- A later cursor of one input stands on no earlier line. -/
lemma line_le_of_corr {s₁ s₂ : ScannerState} {a b : SurfPos}
    (h₁ : ScannerSurfCorr s₁ a) (h₂ : ScannerSurfCorr s₂ b)
    (h_in : s₂.input = s₁.input) (h_off : s₁.offset ≤ s₂.offset) : s₁.line ≤ s₂.line := by
  obtain ⟨mid, hmid⟩ := corr_suffix_of_offset_le h₁ h₂ h_in h_off
  obtain ⟨pre, hpre, -⟩ := h₁.input_prefix
  have e₁ := (h₁.line_col pre hpre).2.2.2.1
  have e₂ := (h₂.line_col (pre ++ mid) (by rw [h_in, hpre, hmid, List.append_assoc])).2.2.2.1
  have := lineBreaks_le_append pre mid
  omega

/-- **The column grows along a line** (item 765): of two cursors of one input on one line, the later
stands at no smaller column (`ColAt`; strictly greater off a stream's byte-order mark). -/
lemma col_le_of_corr {s₁ s₂ : ScannerState} {a b : SurfPos}
    (h₁ : ScannerSurfCorr s₁ a) (h₂ : ScannerSurfCorr s₂ b)
    (h_in : s₂.input = s₁.input) (h_off : s₁.offset < s₂.offset) (h_line : s₂.line = s₁.line) :
    s₁.col ≤ s₂.col := by
  obtain ⟨mid, hmid⟩ := corr_suffix_of_offset_le h₁ h₂ h_in (Nat.le_of_lt h_off)
  obtain ⟨pre, hpre, hz⟩ := h₁.input_prefix
  have hs₂ : s₂.input.toList = (pre ++ mid) ++ b.chars := by rw [h_in, hpre, hmid, List.append_assoc]
  have l₁ := h₁.line_col pre hpre
  have l₂ := h₂.line_col (pre ++ mid) hs₂
  have hmne : 1 ≤ mid.length := by
    cases mid with
    | cons x xs => simp
    | nil =>
      exfalso
      obtain ⟨p2, e2, z2⟩ := h₂.input_prefix
      have : p2 = pre := List.append_cancel_right (by rw [← e2, hs₂]; simp)
      subst this; omega
  have hnb : ∀ ch ∈ mid, (ch == '\n' || ch == '\r') = false := fun ch hm => by
    cases hx : (ch == '\n' || ch == '\r') with
    | false => rfl
    | true =>
      exfalso
      have hb : L4YAML.CharPredicates.isLineBreakProp ch := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with rfl | rfl
        · exact .inl (by simp [L4YAML.CharPredicates.isLineFeedProp])
        · exact .inr (by simp [L4YAML.CharPredicates.isCarriageReturnProp])
      have := lineBreaks_lt_of_break pre mid ⟨ch, hm, hb⟩ (fun h => l₁.2.2.2.2.1 ⟨h.1, by
        rw [hmid]
        cases mid with
        | nil => cases hm
        | cons x xs => simpa using h.2⟩)
      have e₁ := l₁.2.2.2.1
      have e₂ := l₂.2.2.2.1
      omega
  have hcol := colOf_append pre mid hnb
  have hle := colOf_le_length pre
  rcases l₁.2.2.2.2.2 with c1 | ⟨-, b1, c1⟩ <;> rcases l₂.2.2.2.2.2 with c2 | ⟨-, b2, c2⟩ <;>
    (try simp only [List.length_append] at *) <;> omega

/-- §8.2.1's check, read backwards: a `:` whose key stands at the top sequence level's column, on
the `:`'s line, is refused. -/
lemma scanValueValidate_not_ok_of_seqCol {s : ScannerState} {top : IndentEntry}
    (h_flow : s.inFlow = false) (h_poss : s.simpleKey.possible = true)
    (h_line : s.simpleKey.pos.line = s.line)
    (h_back : s.indents.back? = some top) (h_seq : top.isSequence = true)
    (h_col : top.column = (s.simpleKey.pos.col : Int)) :
    ∀ u, scanValueValidate s ≠ .ok u := by
  intro u h
  have h_ci : s.currentIndent = (s.simpleKey.pos.col : Int) := by
    unfold ScannerState.currentIndent; rw [h_back]; exact h_col
  unfold scanValueValidate at h
  simp [h_flow, h_poss, h_line, h_ci, h_back, h_seq, h_col, bind, Except.bind, ScannerState.isInFlowSequence,
    throw, throwThe, MonadExceptOf.throw] at h
  first | (split at h <;> cases h) | done

/-- **A body whose key was saved at its start keys no `:` that its own line refuses** (items 759,
761): at a later `:` the key is the `:`'s own, impossible, cleared by a pending `?`, or inherited —
and then `colon_key_line` puts the `:` on the body's first line, at or past the body's end.  `h_ref`
is what refuses a `:` there. -/
lemma colonKey_of_savedBody {sp_start sp_scan : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_ok : scanNextToken sc = .ok (some s'))
    (hc : c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!')
    (h_a : s_prep.simpleKeyAllowed = true)
    (h_ref : ∀ p s'', scanNextToken_preprocess s' = .ok (some (p, ':')) → IndicatorStep p s'' ':' →
      p.inFlow = false → s_prep.line ≤ s'.line → s'.line ≤ p.line → p.line = s_prep.line →
      (p.simpleKey.possible = true ∧ KeyKept p ∧ p.simpleKey.pos = s_prep.simpleKey.pos ∧
        s_prep.col ≤ p.col) → False) :
    ColonKey sp_start s' := by
  intro p s'' hp hi
  obtain ⟨sp_prep, hcp⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep c h_pre
  obtain ⟨sp', hc'⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_corr sc sp_scan h_corr s' h_ok
  obtain ⟨sp_p, hcpp⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s' sp' hc' p ':' hp
  have h_fl : s_prep.flowLevel = 0 := by rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  have hnb := h_c.not_boundary
  obtain ⟨-, h_not_doc, h_dispatch⟩ := h_c
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s_ad
      at h_not_doc h_dispatch
  have h3 : s_ad.flowLevel = 0 ∧ s_ad.simpleKey = s_prep.simpleKey ∧ s_ad.offset = s_prep.offset ∧
      s_ad.peek? = s_prep.peek? := by
    rw [← h_ad]; split <;> exact ⟨h_fl, rfl, rfl, rfl⟩
  obtain ⟨h_fla, h_ska, h_offa, h_pka⟩ := h3
  have h_fl' : s'.flowLevel = 0 := by
    rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h_dispatch]; exact h_fla
  have h_nfp : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h_fl']; rfl
  have h_kl : s_prep.simpleKey.pos.line = s_prep.line :=
    preprocess_saved_key_line_post h_a (by unfold ScannerState.inFlow; rw [h_fl]; rfl) h_pre
  rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hp with h | h
  · exact .inr (.inr (.inl (by rw [h.2]; rfl)))
  by_cases hposs : p.simpleKey.possible = false
  · exact .inr (.inr (.inr (.inl hposs)))
  replace hposs : p.simpleKey.possible = true := by simpa using hposs
  by_cases h_beh : p.simpleKey.pos.offset = p.offset
  · exact .inr (.inr (.inl h_beh))
  by_cases h_ek : ∃ l, p.explicitKeyLine = some l ∧ l ≠ p.line ∧ p.simpleKey.pos.line = l
  · exact .inr (.inr (.inr (.inr h_ek)))
  exfalso
  have h_kk : KeyKept p := fun l hl =>
    Classical.byContradiction fun hn => h_ek ⟨l, hl, fun h => hn (.inl h),
      Classical.byContradiction fun h => hn (.inr ⟨h_beh, h⟩)⟩
  have h_cl := colon_key_line hi h_nfp hposs h_kk
  have h_pos : p.simpleKey.pos = s_prep.simpleKey.pos := by
    rw [h, dispatchContent_key_pos h_dispatch hc.1 hc.2.1 hc.2.2 (by rw [← h]; exact hposs), h_ska]
  have h_in' : s'.input = sc.input := scanNextToken_input h_corr h_ok
  have h_inp : s_prep.input = sc.input := L4YAML.Proofs.TabIndentBridge.preprocess_input h_pre
  have h_gt : s_prep.offset < s'.offset := by
    have := L4YAML.Proofs.ScannerCorrectness.dispatchContent_offset_gt s_ad s' c
      (L4YAML.Proofs.ScalarWalkColFloor.peek_some_lt
        (by rw [h_pka]; exact L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre))
      (by rw [h_pka]; exact L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre)
      (by by_cases h : s_ad.col = 0
          · simp [h_not_doc h]
          · simp [h]) h_dispatch
    omega
  have h_le1 : s_prep.line ≤ s'.line := line_le_of_corr hcp hc' (by rw [h_in', h_inp]) (Nat.le_of_lt h_gt)
  have h_le2 : s'.line ≤ p.line := line_le_of_corr hc' hcpp
    (L4YAML.Proofs.TabIndentBridge.preprocess_input hp)
    (L4YAML.Proofs.ScannerCorrectness.preprocess_offset_ge _ _ _ hp)
  rw [h_pos, h_kl] at h_cl
  have h_ge := L4YAML.Proofs.ScannerCorrectness.preprocess_offset_ge _ _ _ hp
  exact h_ref p s'' hp hi h_nfp h_le1 h_le2 h_cl.symm ⟨hposs, h_kk, h_pos,
    col_le_of_corr hcp hcpp
      (by rw [L4YAML.Proofs.TabIndentBridge.preprocess_input hp, h_in', h_inp]) (by omega) h_cl.symm⟩


/-- **A body over a line break keys no `:`** (item 759; `a⏎a:`): a `:` on the body's first line would
stand before the body's end. -/
lemma colonKey_of_multiline {sp_start sp_scan : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_ok : scanNextToken sc = .ok (some s'))
    (hc : c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!')
    (h_a : s_prep.simpleKeyAllowed = true)
    (h_line : s'.line ≠ s_prep.line) : ColonKey sp_start s' :=
  colonKey_of_savedBody h_corr h0 h_pre h_c h_ok hc h_a fun _ _ _ _ _ h1 h2 h3 _ => by omega

/-- **A body on an implicit value's line keys no `:`** (item 761; `: a:`, `k: v: w`): the scanner
refuses a second block `:` on that line (`nestedMappingOnLine`), and the dispatch and the preprocess
keep `implicitValueLine`. -/
lemma colonKey_of_valueLine {sp_start sp_scan : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_ok : scanNextToken sc = .ok (some s'))
    (hc : c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!')
    (h_a : s_prep.simpleKeyAllowed = true)
    (h_ivl : s_prep.implicitValueLine = some s_prep.line) : ColonKey sp_start s' := by
  refine colonKey_of_savedBody h_corr h0 h_pre h_c h_ok hc h_a fun p s'' hp hi h_nf _ _ h_ln _ => ?_
  have h1 : p.implicitValueLine = some p.line := by
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hp,
      L4YAML.Proofs.StreamAccum.dispatchContent_implicitValueLine h_c.2.2, h_ln]
    split <;> exact h_ivl
  have hmain : ∀ sd : ScannerState, sd.implicitValueLine = p.implicitValueLine → sd.line = p.line →
      sd.inFlow = false → scanNextToken_dispatchBlockIndicators sd ':' = .ok (some s'') → False := by
    intro sd h_i h_l h_f hdd
    have := (L4YAML.Proofs.StreamAccum.scanValue_ok_sameLine_false
      (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue hdd) h_f).1
    rw [h_i, h_l, h1] at this
    simp at this
  exact hmain _ (by split <;> rfl) (by split <;> rfl)
    (by unfold ScannerState.inFlow at h_nf ⊢; split <;> exact h_nf) hi.2

/-- A landing outside flow that keeps the flag saved its key at the cursor's column. -/
lemma preprocess_saved_key_col_post {sc s_prep : ScannerState} {c : Char}
    (h_a : s_prep.simpleKeyAllowed = true) (h_noflow : s_prep.inFlow = false)
    (h : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    s_prep.simpleKey.pos.col = s_prep.col := by
  obtain ⟨s_u, s_skip, _, h_save, _⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have h_fl : s_u.inFlow = false := by
    rw [← L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_inFlow s_u,
      ← L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_inFlow, ← h_save]; exact h_noflow
  have h_al : s_u.simpleKeyAllowed = true := by
    cases h_s : s_u.simpleKeyAllowed with
    | true => rfl
    | false =>
      rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
        L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_id_of_not_allowed h_s, h_s] at h_a
      exact absurd h_a (by simp)
  rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
    L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_col,
    L4YAML.Proofs.PreprocessIndentStable.saveSimpleKey_col]
  unfold saveSimpleKey
  rw [ite_eq_right (by simp [h_fl]), ite_eq_left h_al]
  rfl

/-- **A body at the top sequence level's column keys no `:`** (item 765; `-⏎a:`): the `:` on its
line stands at no smaller column (`col_le_of_corr`), so its preprocess pops nothing and §8.2.1's
check refuses it. -/
lemma colonKey_of_seqColumn {sp_start sp_scan : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    {top : IndentEntry}
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_ok : scanNextToken sc = .ok (some s'))
    (hc : c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!')
    (h_a : s_prep.simpleKeyAllowed = true)
    (h_back : s_prep.indents.back? = some top) (h_seq : top.isSequence = true)
    (h_col : top.column = (s_prep.col : Int)) : ColonKey sp_start s' := by
  refine colonKey_of_savedBody h_corr h0 h_pre h_c h_ok hc h_a
    fun p s'' hp hi h_nf _ _ h_ln ⟨h_poss, h_kk, h_pos, h_le⟩ => ?_
  have h_fl : s_prep.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl
  have h_kc := preprocess_saved_key_col_post h_a h_fl h_pre
  have h_kl := preprocess_saved_key_line_post h_a h_fl h_pre
  have h_ind' : s'.indents = s_prep.indents := by
    rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents h_c.2.2]; split <;> rfl
  have h_mono' : L4YAML.Proofs.IndentStackMono.Mono s' :=
    (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).of_indents_eq h_ind'
  have h_ci' : s'.currentIndent = (s_prep.col : Int) := by
    unfold ScannerState.currentIndent; rw [h_ind', h_back]; exact h_col
  have h_indp : p.indents = s'.indents := by
    by_cases h_ge : s'.currentIndent ≤ p.currentIndent
    · exact L4YAML.Proofs.StreamAccum.preprocess_indents_eq_of_le hp h_mono' h_ge
    · rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 (hi.not_boundary hp)) hp with h | h
      · exact h
      · omega
  have hmain : ∀ sd : ScannerState, sd.simpleKey = p.simpleKey → sd.line = p.line →
      sd.explicitKeyLine = p.explicitKeyLine → sd.inFlow = false → sd.offset = p.offset →
      sd.indents = p.indents → scanNextToken_dispatchBlockIndicators sd ':' = .ok (some s'') → False := by
    intro sd hsk hln hek hfl hoff hin hdd
    have h := L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue hdd
    have h_id : scanValueClearKey sd = sd :=
      KeyKept.clearKey (fun l hl => by rw [hsk, hln, hoff]; exact h_kk l (by rw [← hek]; exact hl))
    unfold scanValue at h
    simp only [bind, Except.bind] at h
    split at h
    case h_1 => cases h
    case h_2 u hval =>
      rw [h_id] at hval
      exact scanValueValidate_not_ok_of_seqCol (s := sd) (top := top) hfl (by rw [hsk]; exact h_poss)
        (by rw [hsk, hln, h_pos, h_kl, h_ln]) (by rw [hin, h_indp, h_ind']; exact h_back) h_seq
        (by rw [hsk, h_pos, h_kc]; exact h_col) u hval
  exact hmain _ (by split <;> rfl) (by split <;> rfl) (by split <;> rfl)
    (by unfold ScannerState.inFlow at h_nf ⊢; split <;> exact h_nf) (by split <;> rfl)
    (by split <;> rfl) hi.2

/-- `ColonKey` behind a `SavedBody` (items 759, 761). -/
lemma colonKey_of_saved {sp_start sp_scan : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_ok : scanNextToken sc = .ok (some s'))
    (h : SavedBody s_prep s' c) : ColonKey sp_start s' := by
  obtain ⟨h1, h2, h3, ha, hl | hv | ⟨top, hb, hs, hcol⟩⟩ := h
  · exact colonKey_of_multiline h_corr h0 h_pre h_c h_ok ⟨h1, h2, h3⟩ ha hl
  · exact colonKey_of_valueLine h_corr h0 h_pre h_c h_ok ⟨h1, h2, h3⟩ ha hv
  · exact colonKey_of_seqColumn h_corr h0 h_mono h_pre h_c h_ok ⟨h1, h2, h3⟩ ha hb hs hcol

/-- **The key's state behind a content step** (items 658, 681): a one-line node right of the top level
or at a mapping level's column leaves the key's state (behind a property run where the node is a
property), or `KeyOwed`. -/
lemma keyAt_of_content {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_ok : scanNextToken sc = .ok (some s')) :
    (TKeyFrames0 (c == '&' || c == '!') sp_start s' ∨ TKeyStay0 (c == '&' || c == '!') sp_start s') ∨
      KeyOwed sp_start sc s_prep s' c ∨ SavedBody s_prep s' c := by
  have h_back : ∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e := by
    obtain ⟨_, _, _, _, _, _, _, _, h_corr, _⟩ := id hT
    exact docFree_back h_corr h_ok h_pre h_c.not_boundary
  by_cases h2 : c = '|'
  · exact .inr (.inl (.inl h2))
  by_cases h3 : c = '>'
  · exact .inr (.inl (.inr (.inl h3)))
  by_cases h_sb : SavedBody s_prep s' c
  · exact .inr (.inr h_sb)
  by_cases h_line : s'.line ≠ s_prep.line
  · exact .inr (.inl (.inr (.inr ⟨h_sb, .inl h_line⟩)))
  have h_line : s'.line = s_prep.line := Classical.not_not.mp h_line
  by_cases h_top : ∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks
  · obtain ⟨ks, h_top'⟩ := id h_top
    rcases keyStay_of_frames0 hT h0 h_pre h_back h_c ⟨h2, h3⟩ h_line h_top'
        (dangling_none_of_step h_ok h_pre)
        (fun _ hc => h_c.laterColonOk hc (L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre)) with hK | hr
    · exact .inl (.inr hK)
    · exact .inr (.inl (.inr (.inr ⟨h_sb, .inr ⟨h_line, .inl ⟨h_top, hr⟩⟩⟩)))
  by_cases h_st : SeqTop s_prep
  · obtain ⟨ks, h_top'⟩ := id h_st
    rcases keyStayAt_of_frames0 (kq := [FrameLevel.seq s_prep.col]) hT h0 h_pre h_back h_c ⟨h2, h3⟩ h_line
        (.inr rfl) h_top' (dangling_none_of_step h_ok h_pre)
        (fun _ hc => h_c.laterColonOk hc (L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre)) with hK | hr
    · exact .inl (.inr hK)
    · exact .inr (.inl (.inr (.inr ⟨h_sb, .inr ⟨h_line, .inr (.inr ⟨h_st, hr⟩)⟩⟩)))
  rcases keyOnly_of_frames0 hT h0 h_pre h_back h_c ⟨h2, h3⟩ h_line with hK | hr | hl
  · exact .inl (.inl hK)
  · exact .inr (.inl (.inr (.inr ⟨h_sb, .inr ⟨h_line, .inr (.inl ⟨h_top, h_st, .inl hr⟩)⟩⟩)))
  · exact .inr (.inl (.inr (.inr ⟨h_sb, .inr ⟨h_line, .inr (.inl ⟨h_top, h_st, .inr hl⟩)⟩⟩)))

/-- **`ColonKey` behind a content step** (item 658): `keyAt_of_content` read at the `:`. -/
lemma colonKey_of_content {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_ok : scanNextToken sc = .ok (some s')) :
    ColonKey sp_start s' ∨ KeyOwed sp_start sc s_prep s' c := by
  rcases keyAt_of_content hT h0 h_pre h_c h_ok with h | h | hm
  · exact .inl fun _ _ _ _ => h.elim (fun h => .inl ⟨_, h⟩) (fun h => .inr (.inl ⟨_, h⟩))
  · exact .inr h
  · obtain ⟨_, _, _, _, _, _, _, _, h_corr, -, -, -, h_mono, -⟩ := id hT
    exact .inl (colonKey_of_saved h_corr h0 h_mono h_pre h_c h_ok hm)

/-- The seed holds no key: a `:` first has its key saved at the `:` or none. -/
lemma scanSeed_colonKey (input : String) : ColonKey ⟨input.toList, 0⟩ (scanSeed input) := by
  intro s_prep s'' h_pre _
  have h_key : (scanSeed input).simpleKey.possible = false := by
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape h_pre with h | h
  · exact .inr (.inr (.inl (by rw [h.2]; rfl)))
  · exact .inr (.inr (.inr (.inl (by rw [h]; exact h_key))))

/-- The seed's keys are valid and its directive run is closed (`scan_inv`'s seed, named). -/
lemma scanSeed_dirInv (input : String) :
    L4YAML.Proofs.ScannerCorrectness.AllKeysValid (scanSeed input) ∧ L4YAML.Proofs.DirectiveRuns.DirInv (scanSeed input) := by
  have hA0 := L4YAML.Proofs.DirectiveRuns.AllKeysValid_init input
  have hI0 := L4YAML.Proofs.DirectiveRuns.DirInv_init input
  unfold scanSeed
  split
  · have h_tok := L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens ((ScannerState.mk' input).emit .streamStart)
    exact ⟨L4YAML.Proofs.ScannerCorrectness.AllKeysValid_mono _ _ hA0 (L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_simpleKey _) (L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_simpleKeyStack _)
      (by simp [h_tok]) (fun i hi => by simp [h_tok]), L4YAML.Proofs.DirectiveRuns.DirInv_consumeBOM _ hA0 hI0⟩
  · exact ⟨hA0, hI0⟩

/-- Successful scanner prefixes from this input. A pending content park
can promise closure from any stream start when its comment premise is
impossible. Carry the source through both block and flow transitions. -/
inductive ScanPrefix (input : String) : ScannerState → Prop where
  | seed : ScanPrefix input (scanSeed input)
  | step {s t} : ScanPrefix input s → scanNextToken s = .ok (some t) → ScanPrefix input t

/-- A scan prefix's keys are valid and its directive runs are closed (item 722): the seed's, kept by
every step. -/
lemma dirInv_of_prefix {input : String} {sc : ScannerState} (path : ScanPrefix input sc) :
    L4YAML.Proofs.ScannerCorrectness.AllKeysValid sc ∧ L4YAML.Proofs.DirectiveRuns.DirInv sc := by
  induction path with
  | seed => exact scanSeed_dirInv input
  | step _ h_ok ih =>
    exact ⟨L4YAML.Proofs.ScannerCorrectness.scanNextToken_preserves_AllKeysValid _ _ ih.1 h_ok,
      L4YAML.Proofs.DirectiveRuns.DirInv_scanNextToken _ _ ih.1 ih.2 h_ok⟩

/-- **`K` for the key's `:` with the property run carried** (item 681): `ColonKey`, or the key's
state behind a property run, which the next content step turns into `ColonKey`. -/
@[expose] def PropColonKey (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  PropKey sp_start sc ∨ ColonKey sp_start sc

lemma PropColonKey.colonKey {sp_start : SurfPos} {sc : ScannerState} (h : PropColonKey sp_start sc) :
    ColonKey sp_start sc :=
  h.elim (fun h _ _ _ _ => h.elim (fun h => .inl ⟨_, h⟩) (fun h => .inr (.inl ⟨_, h⟩))) id

/-- The sides on which `ColonKey` stays owed behind a content step off a property run: a node that is
no one-line scalar, the scalar on a later line, the run at a line's start, or the scalar right behind
the run.  Facts of the three states. -/
@[expose] def PropOwed (sc s_prep s' : ScannerState) (c : Char) : Prop :=
  c = '&' ∨ c = '*' ∨ c = '!' ∨ c = '|' ∨ c = '>' ∨ s'.line ≠ s_prep.line ∨
    sc.line < s_prep.line ∨ sc.col = 0 ∨ s_prep.offset = sc.offset

/-- The landing behind a property run that is not across whites on the run's line: on a later line,
the run at a line's start, or right behind the run. -/
lemma propLanding_sides {sc s_prep : ScannerState} {c : Char}
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h : (∃ sp_scan sp_mid sp_prep, ScannerSurfCorr sc sp_scan ∧ SSLComments sp_scan sp_mid ∧
        sp_mid.col = 0 ∧ GStar SSWhite sp_mid sp_prep ∧ ScannerSurfCorr s_prep sp_prep) ∨
      ∃ sp_scan, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_scan) :
    sc.line < s_prep.line ∨ sc.col = 0 ∨ s_prep.offset = sc.offset := by
  have h_in := L4YAML.Proofs.TabIndentBridge.preprocess_input h_pre
  have h_pk := L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre
  rcases h with ⟨sp_scan, sp_mid, sp_prep, h₁, h_ssl, -, h_ws, h₂⟩ | ⟨sp_scan, h₁, h₂⟩
  · have h_suf := L4YAML.Proofs.SurfaceSpan.gstar_suffix
      (fun _ _ => L4YAML.Proofs.SurfaceSpan.sswhite_suffix) h_ws
    rcases L4YAML.Proofs.SurfaceSpan.sslComments_inline_or_breakOrEnd h_ssl with ⟨-, hz⟩ | hb
    · exact .inr (.inl (by rw [← h₁.col_eq]; exact hz))
    · rcases L4YAML.Proofs.SurfaceSpan.breakOrEnd_extend_right h_suf hb with hb | he
      · by_cases hl : s_prep.line ≤ sc.line
        · exact absurd hb (not_breakBetween_of_line h₁ h₂ h_in hl)
        · exact .inl (by omega)
      · have := L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr h₂
        have he : sp_prep.chars = [] := he
        rw [h_pk, he] at this
        cases this
  · obtain ⟨pre, hpre, hb⟩ := h₁.input_prefix
    obtain ⟨pre', hpre', hb'⟩ := h₂.input_prefix
    have : pre' = pre := by
      apply List.append_cancel_right (bs := sp_scan.chars)
      rw [← hpre', h_in, hpre]
    exact .inr (.inr (by rw [← hb, ← hb', this]))

/-- **The scalar behind a property run leaves `ColonKey`** (item 681): `keyContentOn_of_props` over
the scanner's levels. -/
lemma colonKey_of_propKey {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (hK : PropKey sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_ok : scanNextToken sc = .ok (some s')) :
    ColonKey sp_start s' ∨ PropOwed sc s_prep s' c := by
  have h_back : ∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e := by
    obtain ⟨_, _, _, _, _, _, _, _, h_corr, _⟩ := id hT
    exact docFree_back h_corr h_ok h_pre h_c.not_boundary
  have hMc := (ContentStep.marksLe_prep h_c).trans (L4YAML.Proofs.PendingKeySound.preprocess_marksLe h_pre)
  by_cases h1 : c = '&'
  · exact .inr (.inl h1)
  by_cases h2 : c = '*'
  · exact .inr (.inr (.inl h2))
  by_cases h3 : c = '!'
  · exact .inr (.inr (.inr (.inl h3)))
  by_cases h4 : c = '|'
  · exact .inr (.inr (.inr (.inr (.inl h4))))
  by_cases h5 : c = '>'
  · exact .inr (.inr (.inr (.inr (.inr (.inl h5)))))
  by_cases h_line : s'.line ≠ s_prep.line
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h_line))))))
  have h_line : s'.line = s_prep.line := Classical.not_not.mp h_line
  have res : ((∃ sp_scan sp_mid sp_prep, ScannerSurfCorr sc sp_scan ∧ SSLComments sp_scan sp_mid ∧
        sp_mid.col = 0 ∧ GStar SSWhite sp_mid sp_prep ∧ ScannerSurfCorr s_prep sp_prep) ∨
      ∃ sp_scan, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_scan) →
      ColonKey sp_start s' ∨ PropOwed sc s_prep s' c :=
    fun h => .inr (.inr (.inr (.inr (.inr (.inr (.inr (propLanding_sides h_pre h)))))))
  rcases hK with hK | ⟨ks, hK, hl⟩
  · rcases keyContentOn_of_props hK.1 h0 h_pre h_c ⟨h1, h2, h3, h4, h5⟩ h_line h_back with ⟨hK', hcol, hlv⟩ | hr | hr
    · exact .inl fun _ _ _ _ => .inl ⟨false, by rw [pendLevels_of_eq hlv]; exact hK'.remark hMc _, fun l ks hl => by
        rw [hlv] at hl; rw [hcol]; exact hK.2 l ks hl⟩
    · exact res (.inl hr)
    · exact res (.inr hr)
  · rcases keyContentOn_of_props hK h0 h_pre h_c ⟨h1, h2, h3, h4, h5⟩ h_line h_back with ⟨hK', hcol, hlv⟩ | hr | hr
    · exact .inl fun _ _ _ _ => .inr (.inl ⟨false, ks, hK'.remark hMc _, by rw [hlv, hcol]; exact hl⟩)
    · exact res (.inl hr)
    · exact res (.inr hr)

/-- The sides on which a property behind a key's property run does not extend it (item 839): on a
later line, the run at a line's start, right behind the run, the run full, or of the property's kind.
Facts of the two states. -/
@[expose] def PropRunOwed (sc s_prep : ScannerState) (c : Char) : Prop :=
  sc.line < s_prep.line ∨ sc.col = 0 ∨ s_prep.offset = sc.offset ∨
    PropFull sc ∨ (c = '&' ∧ AnchorLast sc) ∨ (c = '!' ∧ TagLast sc)

/-- **The second property of a key's run keeps `PropKey`** (item 839): `keyProps_of_props` over the
scanner's levels. -/
lemma propKey_of_propKey {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (hK : PropKey sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_ok : scanNextToken sc = .ok (some s')) (hc : c = '&' ∨ c = '!') :
    PropKey sp_start s' ∨ PropRunOwed sc s_prep c := by
  have h_back : ∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e := by
    obtain ⟨_, _, _, _, _, _, _, _, h_corr, _⟩ := id hT
    exact docFree_back h_corr h_ok h_pre h_c.not_boundary
  have hMc := (ContentStep.marksLe_prep h_c).trans (L4YAML.Proofs.PendingKeySound.preprocess_marksLe h_pre)
  have res : ∀ {ks}, TKeyFramesOn true ks sp_start sc →
      (TKeyFramesOn true ks sp_start s' ∧ s'.simpleKey.pos.col = sc.simpleKey.pos.col ∧
        levelsOf s' = levelsOf sc) ∨ PropRunOwed sc s_prep c := fun hK => by
    rcases keyProps_of_props hK h0 h_pre h_c hc h_back with h | hr | hr | hr
    · exact .inl h
    · rcases propLanding_sides h_pre (.inl hr) with h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    · rcases propLanding_sides h_pre (.inr hr) with h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr hr)))
  rcases hK with hK | ⟨ks, hK, hl⟩
  · rcases res hK.1 with ⟨hK', hcol, hlv⟩ | hr
    · exact .inl (.inl ⟨by rw [pendLevels_of_eq hlv]; exact hK'.remark hMc _, fun l ks hl => by
        rw [hlv] at hl; rw [hcol]; exact hK.2 l ks hl⟩)
    · exact .inr hr
  · rcases res hK with ⟨hK', hcol, hlv⟩ | hr
    · exact .inl (.inr ⟨ks, hK'.remark hMc _, by rw [hlv, hcol]; exact hl⟩)
    · exact .inr hr

/-- **What a state promises the scalar behind a property run** (item 725): where its last token is
a property and `PropOwed` fails at the next content step, that step leaves `ColonKey`. -/
@[expose] def PropAheadFree (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∀ s_prep c s', scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
    scanNextToken sc = .ok (some s') → s'.simpleKeyAllowed = false → PropLast sc →
    ¬ PropOwed sc s_prep s' c → ColonKey sp_start s'

/-- The key's state behind a property run, or `PropAheadFree` (item 725). -/
@[expose] def PropAhead (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  PropKey sp_start sc ∨ PropAheadFree sp_start sc

/-- The seed's last token is no property. -/
lemma scanSeed_propAhead (input : String) : PropAhead ⟨input.toList, 0⟩ (scanSeed input) := by
  refine .inr fun _ _ _ _ _ _ _ hpl _ => absurd hpl ?_
  rintro ⟨t, ht, hv⟩
  have h_tok : (scanSeed input).tokens = ((ScannerState.mk' input).emit .streamStart).tokens := by
    unfold scanSeed
    split
    · exact L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens _
    · rfl
  rw [h_tok] at ht
  simp only [ScannerState.emit, Array.back?_push, Option.some.injEq] at ht
  subst ht
  cases hv

/-- **`PropColonKey` behind a content step** (items 681, 725): a one-line node leaves the key's state
(`keyAt_of_content`) unless `KeyOwed`; on `KeyOwed`, the scalar behind a property run leaves it
(`colonKey_of_propKey`, or the state's own promise) unless `PropOwed`. -/
lemma propColonKey_of_content {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (hA : PropAhead sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_ok : scanNextToken sc = .ok (some s'))
    (h_ska : s'.simpleKeyAllowed = false) :
    PropColonKey sp_start s' ∨
      (KeyOwed sp_start sc s_prep s' c ∧ (PropLast sc → PropOwed sc s_prep s' c)) := by
  rcases keyAt_of_content hT h0 h_pre h_c h_ok with h | h | hm
  rotate_left 2
  · obtain ⟨_, _, _, _, _, _, _, _, h_corr, -, -, -, h_mono, -⟩ := id hT
    exact .inl (.inr (colonKey_of_saved h_corr h0 h_mono h_pre h_c h_ok hm))
  · by_cases hp : (c == '&' || c == '!') = true
    · rw [hp] at h; exact .inl (.inl h)
    · exact .inl (.inr fun _ _ _ _ => h.elim (fun h => .inl ⟨_, h⟩) (fun h => .inr (.inl ⟨_, h⟩)))
  · by_cases hpo : PropLast sc → PropOwed sc s_prep s' c
    · exact .inr ⟨h, hpo⟩
    · obtain ⟨hpl, hpo⟩ := Classical.not_imp.mp hpo
      rcases hA with hK | hF
      · exact .inl (.inr ((colonKey_of_propKey hT hK h0 h_pre h_c h_ok).resolve_right hpo))
      · exact .inl (.inr (hF _ _ _ h_pre h_c h_ok h_ska hpl hpo))

/-- **`PropAhead` behind a property's step** (item 725): the property leaves the key's state behind
its run unless `KeyOwed`. -/
lemma propAhead_of_prop {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_ok : scanNextToken sc = .ok (some s')) (hc : c = '&' ∨ c = '!') :
    PropKey sp_start s' ∨ KeyOwed sp_start sc s_prep s' c := by
  have hp : (c == '&' || c == '!') = true := by rcases hc with rfl | rfl <;> rfl
  have := keyAt_of_content hT h0 h_pre h_c h_ok
  rw [hp] at this
  rcases this with h | h | ⟨hm1, -, hm3, -⟩
  · exact .inl h
  · exact .inr h
  · exact (hc.elim hm1 hm3).elim

/-- The scan's steps from one state to a later one. -/
inductive ScanReach : ScannerState → ScannerState → Prop where
  | refl (a) : ScanReach a a
  | head {a t b} : scanNextToken a = .ok (some t) → ScanReach t b → ScanReach a b

lemma ScanReach.tail {a b t : ScannerState} (h : ScanReach a b) (h_ok : scanNextToken b = .ok (some t)) :
    ScanReach a t := by
  induction h with
  | refl a => exact .head h_ok (.refl _)
  | head h' _ ih => exact .head h' (ih h_ok)

lemma ScanReach.offset_le {a b : ScannerState} (h : ScanReach a b) : a.offset ≤ b.offset := by
  induction h with
  | refl a => exact Nat.le_refl _
  | head h' _ ih =>
    have := L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress _ _ h'
    omega

/-- Two states of one scan are in order (item 806). -/
lemma ScanPrefix.reach {input : String} {a b : ScannerState} (ha : ScanPrefix input a)
    (hb : ScanPrefix input b) : ScanReach a b ∨ ScanReach b a := by
  induction ha generalizing b with
  | seed =>
    left
    induction hb with
    | seed => exact .refl _
    | step _ h_ok ih => exact ih.tail h_ok
  | @step s t _ h_ok ih =>
    rcases ih hb with h | h
    · cases h with
      | refl => exact .inr (.head h_ok (.refl _))
      | head h' hr =>
        obtain rfl : t = _ := by
          have := h_ok.symm.trans h'
          simpa using this
        exact .inl hr
    · exact .inr (h.tail h_ok)

/-- **A scan's state has one predecessor** (item 806). -/
lemma ScanPrefix.pred_unique {input : String} {a b t : ScannerState} (ha : ScanPrefix input a)
    (hb : ScanPrefix input b) (h₁ : scanNextToken a = .ok (some t))
    (h₂ : scanNextToken b = .ok (some t)) : a = b := by
  have key : ∀ {a b : ScannerState}, scanNextToken a = .ok (some t) → scanNextToken b = .ok (some t) →
      ScanReach a b → a = b := fun {a b} h₁ h₂ h => by
    cases h with
    | refl => rfl
    | head h' hr =>
      obtain rfl : t = _ := by
        have := h₁.symm.trans h'
        simpa using this
      have := hr.offset_le
      have := L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress _ _ h₂
      omega
  rcases ha.reach hb with h | h
  · exact key h₁ h₂ h
  · exact (key h₂ h₁ h).symm

/-- The seed has no predecessor in its scan. -/
lemma ScanPrefix.seed_no_pred {input : String} {a : ScannerState} (ha : ScanPrefix input a) :
    scanNextToken a ≠ .ok (some (scanSeed input)) := fun h => by
  have h₁ : ScanReach (scanSeed input) a := by
    clear h
    induction ha with
    | seed => exact .refl _
    | step _ h_ok ih => exact ih.tail h_ok
  have := h₁.offset_le
  have := L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress _ _ h
  omega

/-- **The state stands right behind a property's step that left the key's state** (item 806): the
base step into it is a `&` / `!` content step off `KeyOwed`, or (item 839) one off `PropRunOwed` behind
such a state.  A fact of the scan's path. -/
inductive PropStepClear (input : String) : ScannerState → Prop where
  | first {sc0 s_prep sc : ScannerState} {c : Char} : ScanPrefix input sc0 → scanNextToken sc0 = .ok (some sc) →
      sc0.flowLevel = 0 → scanNextToken_preprocess sc0 = .ok (some (s_prep, c)) → ContentStep s_prep sc c →
      (c = '&' ∨ c = '!') → ¬ KeyOwed ⟨input.toList, 0⟩ sc0 s_prep sc c → PropStepClear input sc
  /-- Item 839: the next property of the run, off `PropRunOwed`. -/
  | more {sc0 s_prep sc : ScannerState} {c : Char} : PropStepClear input sc0 → ScanPrefix input sc0 →
      scanNextToken sc0 = .ok (some sc) → sc0.flowLevel = 0 →
      scanNextToken_preprocess sc0 = .ok (some (s_prep, c)) → ContentStep s_prep sc c →
      (c = '&' ∨ c = '!') → ¬ PropRunOwed sc0 s_prep c → PropStepClear input sc

/-- **What a key's open owes, off the scan's path** (item 806): the directive flag or
`KeyOpenResidue`, and behind a property's step that left the key's state `PropOpenOwed`. -/
@[expose] def KeyOpenOwed (input : String) (sc s_prep : ScannerState) : Prop :=
  sc.directivesPresent = true ∨ (KeyOpenResidue ⟨input.toList, 0⟩ sc s_prep ∧
    (PropStepClear input sc → PropOpenOwed sc s_prep))

/-- `FlowKeyResidue` is `KeyOpenOwed` where the property's step that left the key's state gave it. -/
lemma keyOpenOwed_of_residue {input : String} {sc s_prep : ScannerState}
    (hk : PropStepClear input sc → PropKey ⟨input.toList, 0⟩ sc)
    (h : sc.directivesPresent = true ∨ FlowKeyResidue ⟨input.toList, 0⟩ sc s_prep) :
    KeyOpenOwed input sc s_prep :=
  h.imp_right fun h => ⟨h.1, fun hc => h.2 (hk hc)⟩

/-- **What the fold owes once `K` is `PropColonKey`** (items 658, 681): `FramesKeyGap` at
`K := PropColonKey`.  The frames behind a `:` are owed only on `ColonOwed`; the key's state is owed
behind a content step only on `PropOwed` off a property run and on `KeyOwed` elsewhere (item 903: and,
for a `&` / `!` behind a clear run, on `PropRunOwed`), behind a base close only off `KS`, and behind
every other block step. -/
structure FramesColonGap (KR KS : ScannerState → Prop) (input : String) : Prop where
  block : ∀ sc s', scanNextToken sc = .ok (some s') → sc.flowLevel = 0 → s'.flowLevel = 0 →
    Depth0 ⟨input.toList, 0⟩ sc → TFrames0 ⟨input.toList, 0⟩ sc → PropColonKey ⟨input.toList, 0⟩ sc →
    ScanPrefix input sc →
    ((∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, '%')) → s_prep.col = 0 →
        scanDirective s_prep = .ok s' → s'.col = 0 ∧ s'.simpleKeyAllowed = false) →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ¬ MarkerStep s_prep s') →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
        ContentOwed ⟨input.toList, 0⟩ sc s_prep c) →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → IndicatorStep s_prep s' c →
        c = '-' ∨ c = '?' →
        IndicatorOwed ⟨input.toList, 0⟩ sc s_prep c) →
      (∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, ':')) → IndicatorStep s_prep s' ':' →
        ColonOwed ⟨input.toList, 0⟩ sc s_prep) →
      TFrames0 ⟨input.toList, 0⟩ s') ∧
    ((∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
        KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧ (PropLast sc → PropOwed sc s_prep s' c) ∧
          (c = '&' ∨ c = '!' → PropStepClear input sc → PropRunOwed sc s_prep c)) →
      s'.simpleKeyAllowed = false → PropColonKey ⟨input.toList, 0⟩ s') ∧
    ((∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
        c = '&' ∨ c = '!' → KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧
          (PropStepClear input sc → PropRunOwed sc s_prep c)) →
      PropAheadFree ⟨input.toList, 0⟩ s')
  flowOpen : ∀ sc s', scanNextToken sc = .ok (some s') → sc.flowLevel = 0 → 1 ≤ s'.flowLevel →
    Depth0 ⟨input.toList, 0⟩ sc → TFrames0 ⟨input.toList, 0⟩ sc → PropColonKey ⟨input.toList, 0⟩ sc →
    ScanPrefix input sc →
    (OpenOwed ⟨input.toList, 0⟩ sc s' → FlowInv ⟨input.toList, 0⟩ s') ∧
    (OpenResidue sc ∨ OpenOwed ⟨input.toList, 0⟩ sc s' → FlowFramesInv ⟨input.toList, 0⟩ s') ∧ KR s' ∧
    (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
      KeyOpenOwed input sc s_prep → KS s')
  flowStep : ∀ sc s', scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel → 1 ≤ s'.flowLevel →
    KR sc → KR s' ∧ (KS sc → KS s')
  /-- The base `]` / `}`: `ColonKey` is owed only off `KS` (a key's open on a side). -/
  flowClose : ∀ sc s', scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel → s'.flowLevel = 0 →
    Depth0 ⟨input.toList, 0⟩ s' → KR sc →
    (s'.col = 0 ∧ s'.simpleKeyAllowed = false → TFrames0 ⟨input.toList, 0⟩ s') ∧
    (KS sc → PropColonKey ⟨input.toList, 0⟩ s') ∧ PropAheadFree ⟨input.toList, 0⟩ s'

/-- **The key gap at `K := PropColonKey`** (items 658, 681): the implicit key's `:` is
`keyColon_of_colonKey`'s, the key's state behind a content step `propColonKey_of_content`'s, behind a
base close the flow key's. -/
lemma FramesColonGap.framesKeyGap {KR KS : ScannerState → Prop} {input : String}
    (g : FramesColonGap KR KS input) :
    FramesKeyGap (fun sc => PropColonKey ⟨input.toList, 0⟩ sc ∧ PropAhead ⟨input.toList, 0⟩ sc ∧
        ScanPrefix input sc ∧ (PropStepClear input sc → PropKey ⟨input.toList, 0⟩ sc))
      (fun sc => KR sc ∧ ScanPrefix input sc) KS input where
  seed := ⟨.inr (scanSeed_colonKey input), scanSeed_propAhead input, .seed,
    fun hcl => by
      cases hcl with
      | first p h => exact absurd h p.seed_no_pred
      | more _ p h => exact absurd h p.seed_no_pred⟩
  block := fun sc s' h_ok h0 h0' hD hT ⟨hK, hA, path, hPK⟩ => by
    obtain ⟨h_t, h_k, h_a⟩ := g.block sc s' h_ok h0 h0' hD hT hK path
    refine ⟨fun hdir _ hc hi => ?_, ?_, ?_, path.step h_ok, fun hcl => by
      cases hcl with
      | first p h _ hp hcs hc hno =>
        obtain rfl := p.pred_unique path h h_ok
        exact (propAhead_of_prop hT h0 hp hcs h_ok hc).resolve_right hno
      | more hcl0 p h _ hp hcs hc hno =>
        obtain rfl := p.pred_unique path h h_ok
        exact (propKey_of_propKey hT (hPK hcl0) h0 hp hcs h_ok hc).resolve_right hno⟩
    · by_cases hm : ¬ ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ¬ MarkerStep s_prep s'
      · obtain ⟨s_prep, hm⟩ := Classical.not_forall.mp hm
        obtain ⟨c, hm⟩ := Classical.not_forall.mp hm
        obtain ⟨hp, hm⟩ := Classical.not_imp.mp hm
        exact marker_of_frames0_run hD (dirInv_of_prefix path).2 hT h0 hp (Classical.not_not.mp hm)
          (dangling_none_of_step h_ok hp)
      replace h_t := h_t hdir (Classical.not_not.mp hm)
      by_cases hk : ∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, ':')) →
          IndicatorStep s_prep s' ':' → ColonOwed ⟨input.toList, 0⟩ sc s_prep
      · exact h_t hc hi hk
      · obtain ⟨s_prep, hk⟩ := Classical.not_forall.mp hk
        obtain ⟨hp, hk⟩ := Classical.not_imp.mp hk
        obtain ⟨his, hk⟩ := Classical.not_imp.mp hk
        exact (keyColon_of_colonKey hT hK.colonKey h0 hD.2.2.akpi hD.2.2.sound hp his
          (colonWalk_of_step hD.2.2 h0 hp his) h_ok).resolve_right hk
    · by_cases ha : s'.simpleKeyAllowed = true
      · exact .inr (colonKey_of_allowed h0' ha)
      have ha : s'.simpleKeyAllowed = false := by simpa using ha
      by_cases hc : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
          ContentStep s_prep s' c →
          KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧ (PropLast sc → PropOwed sc s_prep s' c)
      · by_cases hr : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
            ContentStep s_prep s' c → c = '&' ∨ c = '!' → PropStepClear input sc → PropRunOwed sc s_prep c
        · exact h_k (fun s_prep c hp hcs => ⟨(hc _ _ hp hcs).1, (hc _ _ hp hcs).2, hr _ _ hp hcs⟩) ha
        · obtain ⟨s_prep, hr⟩ := Classical.not_forall.mp hr
          obtain ⟨c, hr⟩ := Classical.not_forall.mp hr
          obtain ⟨hp, hr⟩ := Classical.not_imp.mp hr
          obtain ⟨hcs, hr⟩ := Classical.not_imp.mp hr
          obtain ⟨hch, hr⟩ := Classical.not_imp.mp hr
          obtain ⟨hcl, hr⟩ := Classical.not_imp.mp hr
          exact .inl ((propKey_of_propKey hT (hPK hcl) h0 hp hcs h_ok hch).resolve_right hr)
      · obtain ⟨s_prep, hc⟩ := Classical.not_forall.mp hc
        obtain ⟨c, hc⟩ := Classical.not_forall.mp hc
        obtain ⟨hp, hc⟩ := Classical.not_imp.mp hc
        obtain ⟨hcs, hc⟩ := Classical.not_imp.mp hc
        exact (propColonKey_of_content hT hA h0 hp hcs h_ok ha).resolve_right hc
    · by_cases hc : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
          ContentStep s_prep s' c → c = '&' ∨ c = '!' → KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧
            (PropStepClear input sc → PropRunOwed sc s_prep c)
      · exact .inr (h_a hc)
      · obtain ⟨s_prep, hc⟩ := Classical.not_forall.mp hc
        obtain ⟨c, hc⟩ := Classical.not_forall.mp hc
        obtain ⟨hp, hc⟩ := Classical.not_imp.mp hc
        obtain ⟨hcs, hc⟩ := Classical.not_imp.mp hc
        obtain ⟨hcp, hc⟩ := Classical.not_imp.mp hc
        by_cases hko : KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c
        · obtain ⟨hcl, hno⟩ := Classical.not_imp.mp fun h => hc ⟨hko, h⟩
          exact .inl ((propKey_of_propKey hT (hPK hcl) h0 hp hcs h_ok hcp).resolve_right hno)
        · exact .inl ((propAhead_of_prop hT h0 hp hcs h_ok hcp).resolve_right hko)
  flowOpen := fun sc s' h h0 h1 hD hT ⟨hK, _, path, hPK⟩ => by
    obtain ⟨inv, frames, key, slot⟩ := g.flowOpen sc s' h h0 h1 hD hT hK path
    exact ⟨inv, frames, ⟨key, path.step h⟩,
      fun s_prep c hp hres => slot s_prep c hp (keyOpenOwed_of_residue hPK hres)⟩
  flowStep := fun sc s' h h1 h1' ⟨hR, path⟩ => by
    obtain ⟨key, slot⟩ := g.flowStep sc s' h h1 h1' hR
    exact ⟨⟨key, path.step h⟩, slot⟩
  flowClose := fun sc s' h_ok h1 h0' hD ⟨hR, path⟩ hS => by
    obtain ⟨h_t, h_k, h_a⟩ := g.flowClose sc s' h_ok h1 h0' hD hR
    refine ⟨h_t, ?_, .inr h_a, path.step h_ok, fun hcl => by
      cases hcl with
      | first p h hz =>
        obtain rfl := p.pred_unique path h h_ok
        omega
      | more _ p h hz =>
        obtain rfl := p.pred_unique path h h_ok
        omega⟩
    rcases hS with hS | hS
    · exact h_k hS
    · refine .inr fun s_prep s'' hp his => ?_
      rcases hS s_prep s'' hp his with h | h | h | h
      · exact .inl ⟨_, h⟩
      · exact .inr (.inl ⟨_, h⟩)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr h)))

/-- **`scan_trace`, conditionally**: a successful scan's token events are a trace of the input,
given the gap.  On `scan`'s tokens; `scanFiltered` drops placeholders, which carry no event. -/
lemma scan_trace_of_gap (input : String) (tokens : Array (Positioned YamlToken))
    {B BF : ScannerState → Prop} (g : ScanTraceGap B BF input)
    (h : scan input = .ok tokens) : TraceOf input (tokenEvents tokens) := by
  have h' : scanLoop (scanSeed input) ((input.utf8ByteSize + 1) * 4) = .ok tokens := h
  obtain ⟨h_fl, h_d0⟩ := scanSeed_depth0 input
  exact scanLoop_trace_of_gap g _ _ tokens (scanSeed_dirInv input).1 (scanSeed_dirInv input).2
    (fun _ => ⟨h_d0, g.seed⟩) (fun h1 => by omega) h'

/-- The state the dispatch below the structural one runs on. -/
abbrev adOf (s : ScannerState) : ScannerState :=
  if s.allowDirectives then { s with allowDirectives := false, documentEverStarted := true } else s

/-- The dispatch reached the block indicators: no structural step, no flow indicator. -/
@[expose] def BlockGate (s_prep : ScannerState) (c : Char) : Prop :=
  scanNextToken_dispatchStructural s_prep c = .ok none ∧
    scanNextToken_dispatchFlowIndicators (adOf s_prep) c = .ok none

/-- The structural dispatch reached the `%`: no document marker at the cursor. -/
@[expose] def DirectiveGate (s_prep : ScannerState) : Prop :=
  atDocumentStart s_prep = false ∧ atDocumentEnd s_prep = false

/-- No structural step at a line's start: no document marker there. -/
lemma structural_none_boundary {p : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural p c = .ok none) (hcol : p.col = 0) :
    atDocumentBoundary p = false := by
  unfold scanNextToken_dispatchStructural at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | cases h
    | skip
  all_goals simp_all [atDocumentBoundary]

/-- The `%` at a line's start off a document marker is the structural dispatch's. -/
lemma structural_of_directive {p s' : ScannerState} (hcol : p.col = 0) (hg : DirectiveGate p)
    (h : scanDirective p = .ok s') : scanNextToken_dispatchStructural p '%' ≠ .ok none := by
  intro hn
  unfold scanNextToken_dispatchStructural at hn
  simp only [bind, Except.bind, pure, Except.pure, hcol, hg.1, hg.2, h] at hn
  repeat' split at hn
  all_goals first
    | (rename_i hx; exact hx (by decide))
    | cases hn

/-- **The kind of a step** (item 790): a `%` directive, a document marker, a flow indicator, a block
indicator or content; the scanner's own dispatch order. -/
lemma step_kind {sc s' : ScannerState} (h_ok : scanNextToken sc = .ok (some s')) :
    ∃ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) ∧
      ((c = '%' ∧ s_prep.col = 0 ∧ DirectiveGate s_prep ∧ scanDirective s_prep = .ok s') ∨
        MarkerStep s_prep s' ∨
        (s_prep.directivesPresent = false ∧
          scanNextToken_dispatchFlowIndicators (adOf s_prep) c = .ok (some s')) ∨
        (BlockGate s_prep c ∧ IndicatorStep s_prep s' c) ∨
        (BlockGate s_prep c ∧ scanNextToken_dispatchBlockIndicators (adOf s_prep) c = .ok none ∧
          ContentStep s_prep s' c)) := by
  unfold scanNextToken at h_ok
  simp only [bind, Except.bind, pure, Except.pure] at h_ok
  cases hp : scanNextToken_preprocess sc with
  | error e => simp [hp] at h_ok
  | ok o =>
  cases o with
  | none => simp [hp] at h_ok
  | some pc =>
  obtain ⟨p, c⟩ := pc
  refine ⟨p, c, rfl, ?_⟩
  simp only [hp] at h_ok
  cases h1 : scanNextToken_checkDanglingNode sc p with
  | error e => simp [h1] at h_ok
  | ok _ =>
  simp only [h1] at h_ok
  cases h2 : scanNextToken_checkFlowValueIndent sc p with
  | error e => simp [h2] at h_ok
  | ok _ =>
  simp only [h2] at h_ok
  cases h3 : scanNextToken_dispatchStructural p c with
  | error e => simp [h3] at h_ok
  | ok o =>
  cases o with
  | some t =>
    simp only [h3, Except.ok.injEq, Option.some.injEq] at h_ok
    subst h_ok
    unfold scanNextToken_dispatchStructural at h3
    simp only [bind, Except.bind, pure, Except.pure] at h3
    repeat' split at h3
    all_goals first
      | cases h3
      | skip
    · rename_i hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      exact .inr (.inl (.inl ⟨hs.2, rfl⟩))
    · rename_i he _ heq
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      exact .inr (.inl (.inr ⟨he.2, heq⟩))
    · rename_i hs he hc _ heq
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      refine .inl ⟨hc.1, hc.2, ⟨?_, ?_⟩, heq⟩
      · simpa [hc.2] using hs
      · simpa [hc.2] using he
  | none =>
  simp only [h3] at h_ok
  cases h4 : scanNextToken_checkNoPendingDirectives p with
  | error e => simp [h4] at h_ok
  | ok _ =>
  have hd : p.directivesPresent = false := by
    unfold scanNextToken_checkNoPendingDirectives at h4
    split at h4
    · cases h4
    · rename_i hn; simpa using hn
  simp only [h4] at h_ok
  cases h5 : scanNextToken_checkBareDocument p with
  | error e => simp [h5] at h_ok
  | ok _ =>
  simp only [h5] at h_ok
  cases h6 : scanNextToken_dispatchFlowIndicators (adOf p) c with
  | error e => simp [h6] at h_ok
  | ok o =>
  cases o with
  | some t =>
    simp only [h6, Except.ok.injEq, Option.some.injEq] at h_ok
    subst h_ok
    exact .inr (.inr (.inl ⟨hd, rfl⟩))
  | none =>
  simp only [h6] at h_ok
  cases h7 : scanNextToken_dispatchBlockIndicators (adOf p) c with
  | error e => simp [h7] at h_ok
  | ok o =>
  cases o with
  | some t =>
    simp only [h7, Except.ok.injEq, Option.some.injEq] at h_ok
    subst h_ok
    exact .inr (.inr (.inr (.inl ⟨⟨h3, h6⟩, hd, h7⟩)))
  | none =>
  simp only [h7] at h_ok
  cases h8 : scanNextToken_checkAdjacentValue (adOf p) c with
  | error e => simp [h8] at h_ok
  | ok _ =>
  simp only [h8] at h_ok
  cases h9 : scanNextToken_dispatchContent (adOf p) c with
  | error e => simp [h9] at h_ok
  | ok t =>
  simp only [h9, Except.ok.injEq, Option.some.injEq] at h_ok
  subst h_ok
  refine .inr (.inr (.inr (.inr ⟨⟨h3, h6⟩, rfl, hd, fun h0 => ?_, h9⟩)))
  have hcol : p.col = 0 := by
    split at h0 <;> exact h0
  have hb := structural_none_boundary h3 hcol
  split
  · simpa [atDocumentBoundary, atDocumentStart, atDocumentEnd, ScannerState.peekAt?] using hb
  · exact hb

/-- A block indicator's step reads `-`, `?` or `:`. -/
lemma IndicatorStep.char {s_prep s' : ScannerState} {c : Char} (h : IndicatorStep s_prep s' c) :
    c = '-' ∨ c = '?' ∨ c = ':' := by
  have h := h.2
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | cases h
    | skip
  all_goals simp_all

/-- A base step that stays at depth 0 is no flow indicator's. -/
lemma not_flow_of_block {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) (h0 : s.flowLevel = 0) :
    1 ≤ s'.flowLevel := by
  have hc := flow_dispatch_bracket h h0
  unfold scanNextToken_dispatchFlowIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rcases hc with rfl | rfl
    · simp only [beq_self_eq_true, ite_true, Except.ok.injEq, Option.some.injEq] at h
      rw [← h, L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel]; omega
    · simp at h
      rw [← h, L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel]; omega

/-- **The key's open on a side** (item 790): a base open that owed the key's state, and the steps
inside its collection.  `FramesColonGap`'s `KS`, off the scan's path. -/
inductive KeyOpenPath (input : String) : ScannerState → Prop where
  | opened {sc s' s_prep c} : ScanPrefix input sc → scanNextToken sc = .ok (some s') →
      sc.flowLevel = 0 → 1 ≤ s'.flowLevel → scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
      KeyOpenOwed input sc s_prep → KeyOpenPath input s'
  | step {sc s'} : KeyOpenPath input sc → scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel →
      1 ≤ s'.flowLevel → KeyOpenPath input s'

/-- A base step off the frames' state, on the scan's path: what every base side reads. -/
@[expose] def BaseStep (input : String) (sc s' : ScannerState) : Prop :=
  scanNextToken sc = .ok (some s') ∧ sc.flowLevel = 0 ∧ ScanPrefix input sc ∧
    Depth0 ⟨input.toList, 0⟩ sc ∧ TFrames0 ⟨input.toList, 0⟩ sc ∧ PropColonKey ⟨input.toList, 0⟩ sc

/-- A base close on the scan's path: what every close side reads. -/
@[expose] def CloseStep (input : String) (sc s' : ScannerState) : Prop :=
  scanNextToken sc = .ok (some s') ∧ 1 ≤ sc.flowLevel ∧ s'.flowLevel = 0 ∧ ScanPrefix input sc ∧
    Depth0 ⟨input.toList, 0⟩ s'

/-! ### The sides of `FramesColonGap`, one statement each (item 790) -/

/-- The `%` step lands off a closed line start. -/
@[expose] def SideDirective (input : String) : Prop :=
  ∀ sc s' s_prep, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, '%')) → s_prep.col = 0 → DirectiveGate s_prep →
    scanDirective s_prep = .ok s' → ¬ (s'.col = 0 ∧ s'.simpleKeyAllowed = false)

/-- No content step behind a node's last token is `ContentOwed` (item 814). -/
@[expose] def SideContentNode (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → BlockGate s_prep c →
    scanNextToken_dispatchBlockIndicators (adOf s_prep) c = .ok none → ContentStep s_prep s' c →
    NodeLast sc → ¬ ContentOwed ⟨input.toList, 0⟩ sc s_prep c

/-- No other content step is `ContentOwed`. -/
@[expose] def SideContentRest (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → BlockGate s_prep c →
    scanNextToken_dispatchBlockIndicators (adOf s_prep) c = .ok none → ContentStep s_prep s' c →
    ¬ NodeLast sc → ¬ ContentOwed ⟨input.toList, 0⟩ sc s_prep c

/-- No `-` / `?` step behind a node's last token is `IndicatorOwed` (item 816). -/
@[expose] def SideIndicatorNode (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → BlockGate s_prep c →
    IndicatorStep s_prep s' c → c = '-' ∨ c = '?' → NodeLast sc →
    ¬ IndicatorOwed ⟨input.toList, 0⟩ sc s_prep c

/-- No other `-` / `?` step is `IndicatorOwed`. -/
@[expose] def SideIndicatorRest (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → BlockGate s_prep c →
    IndicatorStep s_prep s' c → c = '-' ∨ c = '?' → ¬ NodeLast sc →
    ¬ IndicatorOwed ⟨input.toList, 0⟩ sc s_prep c

/-- No `:` step behind a node's last token, off its line, is `ColonOwed` (item 818): the `:` with
no key before it on its line. -/
@[expose] def SideColonNodeBreak (input : String) : Prop :=
  ∀ sc s' s_prep, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, ':')) → BlockGate s_prep ':' →
    IndicatorStep s_prep s' ':' → NodeLast sc → ¬ StayResidue ⟨input.toList, 0⟩ sc s_prep ':' →
    ¬ ColonOwed ⟨input.toList, 0⟩ sc s_prep

/-- No `:` step is `ColonKeySide` (item 820): the key's state is on its side of the key's column. -/
@[expose] def SideColonKeySide (input : String) : Prop :=
  ∀ sc s' s_prep, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, ':')) → BlockGate s_prep ':' →
    IndicatorStep s_prep s' ':' → ¬ ColonKeySide ⟨input.toList, 0⟩ sc s_prep

/-- No `:` step is `ColonExplicitSide` (item 822): no key is read under a `?` pending on another line. -/
@[expose] def SideColonExplicit (input : String) : Prop :=
  ∀ sc s' s_prep, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, ':')) → BlockGate s_prep ':' →
    IndicatorStep s_prep s' ':' → ¬ ColonExplicitSide s_prep

/-- No `:` step is `ColonLineSide` (item 827): the `:` first on its line has its key saved at it. -/
@[expose] def SideColonLine (input : String) : Prop :=
  ∀ sc s' s_prep, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, ':')) → BlockGate s_prep ':' →
    IndicatorStep s_prep s' ':' → ¬ ColonLineSide sc s_prep

/-- No `:` step is `ColonNoKeySide` (item 829): every block `:` has a key possible. -/
@[expose] def SideColonNoKey (input : String) : Prop :=
  ∀ sc s' s_prep, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, ':')) → BlockGate s_prep ':' →
    IndicatorStep s_prep s' ':' → ¬ ColonNoKeySide ⟨input.toList, 0⟩ sc s_prep

/-- No other `:` step is `ColonOwedRest`: the `:` on a node's line, or behind no node. -/
@[expose] def SideColonRest (input : String) : Prop :=
  ∀ sc s' s_prep, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, ':')) → BlockGate s_prep ':' →
    IndicatorStep s_prep s' ':' → ¬ (NodeLast sc ∧ ¬ StayResidue ⟨input.toList, 0⟩ sc s_prep ':') →
    ¬ ColonOwedRest ⟨input.toList, 0⟩ sc s_prep

/-- The key's state behind a content step that is `KeyOwed` (and `PropOwed` behind a property).
Narrowed by item 903: a `&` / `!` step behind a clear property run is owed only on `PropRunOwed`; off
it the fold's `propKey_of_propKey` pays (`! &x : b`, accepted, refuted the earlier text). -/
@[expose] def SideKey (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
    s'.simpleKeyAllowed = false →
    KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c → (PropLast sc → PropOwed sc s_prep s' c) →
    (c = '&' ∨ c = '!' → PropStepClear input sc → PropRunOwed sc s_prep c) →
    PropColonKey ⟨input.toList, 0⟩ s'

/-- The key's state behind a base step that is no content's. -/
@[expose] def SideKeyStay (input : String) : Prop :=
  ∀ sc s', BaseStep input sc s' → s'.flowLevel = 0 →
    (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ¬ ContentStep s_prep s' c) →
    s'.simpleKeyAllowed = false → PropColonKey ⟨input.toList, 0⟩ s'

/-- A property's step on an implicit value's line, its key saved at the property (item 848). -/
@[expose] def PropValueStep (sc s' : ScannerState) : Prop :=
  ∃ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) ∧ ContentStep s_prep s' c ∧
    (c = '&' ∨ c = '!') ∧ s_prep.implicitValueLine = some s_prep.line ∧ s_prep.simpleKeyAllowed = true

/-- `PropAheadFree` behind a property's step on an implicit value's line (item 848). -/
@[expose] def SideAheadValue (input : String) : Prop :=
  ∀ sc s', BaseStep input sc s' → s'.flowLevel = 0 → PropValueStep sc s' →
    PropAheadFree ⟨input.toList, 0⟩ s'

/-- A property's step at the top sequence level's column, its key saved at the property (item 849). -/
@[expose] def PropSeqStep (sc s' : ScannerState) : Prop :=
  ∃ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) ∧ ContentStep s_prep s' c ∧
    (c = '&' ∨ c = '!') ∧ s_prep.simpleKeyAllowed = true ∧
    ∃ top, s_prep.indents.back? = some top ∧ top.isSequence = true ∧ top.column = (s_prep.col : Int)

/-- `PropAheadFree` behind a property's step at the top sequence level's column (item 849). -/
@[expose] def SideAheadSeq (input : String) : Prop :=
  ∀ sc s', BaseStep input sc s' → s'.flowLevel = 0 → PropSeqStep sc s' →
    PropAheadFree ⟨input.toList, 0⟩ s'

/-- `PropAheadFree` behind a base step off `PropValueStep` and `PropSeqStep`. -/
@[expose] def SideAheadRest (input : String) : Prop :=
  ∀ sc s', BaseStep input sc s' → s'.flowLevel = 0 → ¬ PropValueStep sc s' → ¬ PropSeqStep sc s' →
    (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
      c = '&' ∨ c = '!' → KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧
        (PropStepClear input sc → PropRunOwed sc s_prep c)) →
    PropAheadFree ⟨input.toList, 0⟩ s'

/-- No base open behind a property the scanner reads as dangling is `OpenOwed` (item 810:
`FinishedLast`'s second case). -/
@[expose] def SideOpenProp (input : String) : Prop :=
  ∀ sc s', BaseStep input sc s' → 1 ≤ s'.flowLevel → StayProp sc → ¬ OpenOwed ⟨input.toList, 0⟩ sc s'

/-- No base open behind a node's last token is `OpenOwed` (item 812: `FinishedLast`'s first case). -/
@[expose] def SideOpenNode (input : String) : Prop :=
  ∀ sc s', BaseStep input sc s' → 1 ≤ s'.flowLevel → NodeLast sc → ¬ OpenOwed ⟨input.toList, 0⟩ sc s'

/-- No base open behind a token that is no node's last and no property's is `OpenOwed` (item 864: the
under-run's, behind an indicator or a marker). -/
@[expose] def SideOpenReal (input : String) : Prop :=
  ∀ sc s', BaseStep input sc s' → 1 ≤ s'.flowLevel → ¬ FinishedLast sc → ¬ PropLast sc →
    ¬ OpenOwed ⟨input.toList, 0⟩ sc s'

/-- No other base open is `OpenOwed`: the under-run's behind a property the scanner does not read as
dangling. -/
@[expose] def SideOpenRest (input : String) : Prop :=
  ∀ sc s', BaseStep input sc s' → 1 ≤ s'.flowLevel → ¬ FinishedLast sc → PropLast sc →
    ¬ OpenOwed ⟨input.toList, 0⟩ sc s'

/-- No base close lands on a closed line start. -/
@[expose] def SideCloseLine (input : String) : Prop :=
  ∀ sc s', CloseStep input sc s' → ¬ (s'.col = 0 ∧ s'.simpleKeyAllowed = false)

/-- **The key's open on a side, by its landing** (item 803): `KeyOpenPath` with a fact of the open's
preprocessed state.  A projection of the path. -/
inductive KeyOpenPathOn (P : ScannerState → Prop) (input : String) : ScannerState → Prop where
  | opened {sc s' s_prep c} : ScanPrefix input sc → scanNextToken sc = .ok (some s') →
      sc.flowLevel = 0 → 1 ≤ s'.flowLevel → scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
      KeyOpenOwed input sc s_prep → P s_prep →
      KeyOpenPathOn P input s'
  | step {sc s'} : KeyOpenPathOn P input sc → scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel →
      1 ≤ s'.flowLevel → KeyOpenPathOn P input s'

lemma KeyOpenPathOn.path {P : ScannerState → Prop} {input : String} {sc : ScannerState}
    (h : KeyOpenPathOn P input sc) : KeyOpenPath input sc := by
  induction h with
  | opened p h_ok h0 h1 hp hr _ => exact .opened p h_ok h0 h1 hp hr
  | step _ h_ok h1 h1' ih => exact ih.step h_ok h1 h1'

/-- Every key's open is on a side of a fact of its landing. -/
lemma KeyOpenPath.split (P : ScannerState → Prop) {input : String} {sc : ScannerState}
    (h : KeyOpenPath input sc) : KeyOpenPathOn P input sc ∨ KeyOpenPathOn (fun p => ¬ P p) input sc := by
  induction h with
  | @opened sc s' s_prep c p h_ok h0 h1 hp hr =>
    by_cases hk : P s_prep
    · exact .inl (.opened p h_ok h0 h1 hp hr hk)
    · exact .inr (.opened p h_ok h0 h1 hp hr hk)
  | step _ h_ok h1 h1' ih => exact ih.imp (·.step h_ok h1 h1') (·.step h_ok h1 h1')

lemma KeyOpenPathOn.mono {P Q : ScannerState → Prop} {input : String} {sc : ScannerState}
    (h : KeyOpenPathOn P input sc) (hpq : ∀ p, P p → Q p) : KeyOpenPathOn Q input sc := by
  induction h with
  | opened p h_ok h0 h1 hp hr hP => exact .opened p h_ok h0 h1 hp hr (hpq _ hP)
  | step _ h_ok h1 h1' ih => exact ih.step h_ok h1 h1'

/-- A key's open on a side is on a side of a second fact of its landing (item 850). -/
lemma KeyOpenPathOn.split {P : ScannerState → Prop} (Q : ScannerState → Prop) {input : String}
    {sc : ScannerState} (h : KeyOpenPathOn P input sc) :
    KeyOpenPathOn (fun p => P p ∧ Q p) input sc ∨ KeyOpenPathOn (fun p => P p ∧ ¬ Q p) input sc := by
  induction h with
  | @opened sc s' s_prep c p h_ok h0 h1 hp hr hP =>
    by_cases hk : Q s_prep
    · exact .inl (.opened p h_ok h0 h1 hp hr ⟨hP, hk⟩)
    · exact .inr (.opened p h_ok h0 h1 hp hr ⟨hP, hk⟩)
  | step _ h_ok h1 h1' ih => exact ih.imp (·.step h_ok h1 h1') (·.step h_ok h1 h1')

/-- The open's landing on an implicit value's line, its key saved there (`k: [a]`). -/
@[expose] def ValueLineOpen (p : ScannerState) : Prop :=
  p.implicitValueLine = some p.line ∧ p.simpleKeyAllowed = true

/-- The key's state behind the base close of a key's open on an implicit value's line. -/
@[expose] def SideCloseKeyValue (input : String) : Prop :=
  ∀ sc s', CloseStep input sc s' → KeyOpenPathOn ValueLineOpen input sc →
    PropColonKey ⟨input.toList, 0⟩ s'

/-- The open's landing at the top sequence level's column, its key saved there (item 850; `-⏎[a]`). -/
@[expose] def SeqLevelOpen (p : ScannerState) : Prop :=
  p.simpleKeyAllowed = true ∧
    ∃ top, p.indents.back? = some top ∧ top.isSequence = true ∧ top.column = (p.col : Int)

/-- The key's state behind the base close of a key's open at the top sequence level's column (item 850). -/
@[expose] def SideCloseKeySeq (input : String) : Prop :=
  ∀ sc s', CloseStep input sc s' → KeyOpenPathOn SeqLevelOpen input sc →
    PropColonKey ⟨input.toList, 0⟩ s'

/-- The key's state behind the base close of a key's open off an implicit value's line and off the
top sequence level's column. -/
@[expose] def SideCloseKeyRest (input : String) : Prop :=
  ∀ sc s', CloseStep input sc s' → KeyOpenPathOn (fun p => ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) input sc →
    PropColonKey ⟨input.toList, 0⟩ s'

/-- `PropAheadFree` behind a base close. -/
@[expose] def SideCloseAhead (input : String) : Prop :=
  ∀ sc s', CloseStep input sc s' → PropAheadFree ⟨input.toList, 0⟩ s'

/-- **The sides of `FramesColonGap`** (item 790): the closed list. -/
structure TraceSides (input : String) : Prop where
  directive : SideDirective input
  contentNode : SideContentNode input
  contentRest : SideContentRest input
  indicatorNode : SideIndicatorNode input
  indicatorRest : SideIndicatorRest input
  colonNodeBreak : SideColonNodeBreak input
  colonKeySide : SideColonKeySide input
  colonExplicit : SideColonExplicit input
  colonLine : SideColonLine input
  colonNoKey : SideColonNoKey input
  colonRest : SideColonRest input
  key : SideKey input
  keyStay : SideKeyStay input
  aheadValue : SideAheadValue input
  aheadSeq : SideAheadSeq input
  aheadRest : SideAheadRest input
  flowOpenProp : SideOpenProp input
  flowOpenNode : SideOpenNode input
  flowOpenReal : SideOpenReal input
  flowOpenRest : SideOpenRest input
  closeLine : SideCloseLine input
  closeKeyValue : SideCloseKeyValue input
  closeKeySeq : SideCloseKeySeq input
  closeKeyRest : SideCloseKeyRest input
  closeAhead : SideCloseAhead input

/-- **The list is closed** (item 790): the sides give `FramesColonGap` at `KR := ScanPrefix input`,
`KS := KeyOpenPath input`; the step's kind is the scanner's (`step_kind`), the open's `OpenResidue`
and the two flow transports paid here. -/
lemma framesColonGap_of_sides {input : String} (S : TraceSides input) :
    FramesColonGap (ScanPrefix input) (KeyOpenPath input) input where
  block := fun sc s' h_ok h0 h0' hD hT hK path => by
    have B : BaseStep input sc s' := ⟨h_ok, h0, path, hD, hT, hK⟩
    refine ⟨fun hdir hmk hc hi hk => ?_, fun hkk ha => ?_, fun hk => ?_⟩
    rotate_left 2
    · by_cases hv : PropValueStep sc s'
      · exact S.aheadValue sc s' B h0' hv
      · by_cases hq : PropSeqStep sc s'
        · exact S.aheadSeq sc s' B h0' hq
        · exact S.aheadRest sc s' B h0' hv hq hk
    · obtain ⟨s_prep, c, hp, hd | hm | hf | hin | hcs⟩ := step_kind h_ok
      · obtain ⟨rfl, hcol, hg, hsd⟩ := hd
        exact absurd (hdir _ hp hcol hsd) (S.directive _ _ _ B h0' hp hcol hg hsd)
      · exact absurd hm (hmk _ _ hp)
      · have hfl : (adOf s_prep).flowLevel = 0 := by
          have := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hp
          unfold adOf; split <;> simp_all
        have := not_flow_of_block hf.2 hfl
        omega
      · obtain ⟨hg, hin⟩ := hin
        rcases hin.char with rfl | rfl | rfl
        · exact absurd (hi _ _ hp hin (.inl rfl)) ((Classical.em (NodeLast _)).elim (S.indicatorNode _ _ _ _ B h0' hp hg hin (.inl rfl))
            (S.indicatorRest _ _ _ _ B h0' hp hg hin (.inl rfl)))
        · exact absurd (hi _ _ hp hin (.inr rfl)) ((Classical.em (NodeLast _)).elim (S.indicatorNode _ _ _ _ B h0' hp hg hin (.inr rfl))
            (S.indicatorRest _ _ _ _ B h0' hp hg hin (.inr rfl)))
        · exact absurd (hk _ hp hin) (by
            by_cases hb : NodeLast sc ∧ ¬ StayResidue ⟨input.toList, 0⟩ sc s_prep ':'
            · exact S.colonNodeBreak _ _ _ B h0' hp hg hin hb.1 hb.2
            · exact fun hO => hO.split.elim (S.colonKeySide _ _ _ B h0' hp hg hin) fun hO =>
                hO.elim (S.colonExplicit _ _ _ B h0' hp hg hin) fun hO =>
                hO.elim (S.colonLine _ _ _ B h0' hp hg hin) fun hO =>
                hO.elim (S.colonNoKey _ _ _ B h0' hp hg hin) (S.colonRest _ _ _ B h0' hp hg hin hb))
      · obtain ⟨hg, hn, hcs⟩ := hcs
        exact absurd (hc _ _ hp hcs) ((Classical.em (NodeLast _)).elim
          (S.contentNode _ _ _ _ B h0' hp hg hn hcs) (S.contentRest _ _ _ _ B h0' hp hg hn hcs))
    · by_cases hcs : ∃ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) ∧
          ContentStep s_prep s' c
      · obtain ⟨s_prep, c, hp, hcs⟩ := hcs
        obtain ⟨h1, h2, h3⟩ := hkk _ _ hp hcs
        exact S.key _ _ _ _ B h0' hp hcs ha h1 h2 h3
      · exact S.keyStay _ _ B h0' (fun s_prep c hp h => hcs ⟨s_prep, c, hp, h⟩) ha
  flowOpen := fun sc s' h_ok h0 h1 hD hT hK path => by
    have B : BaseStep input sc s' := ⟨h_ok, h0, path, hD, hT, hK⟩
    have hO : ¬ OpenOwed ⟨input.toList, 0⟩ sc s' := by
      by_cases hd : StayProp sc
      · exact S.flowOpenProp _ _ B h1 hd
      by_cases hn : NodeLast sc
      · exact S.flowOpenNode _ _ B h1 hn
      by_cases hp : PropLast sc
      · exact S.flowOpenRest _ _ B h1 (fun h => h.elim hn hd) hp
      · exact S.flowOpenReal _ _ B h1 (fun h => h.elim hn hd) hp
    refine ⟨fun h => absurd h hO, ?_, path.step h_ok,
      fun s_prep c hp hres => .opened path h_ok h0 h1 hp hres⟩
    rintro (h | h)
    · exact absurd h (open_no_residue (dirInv_of_prefix path).2 h_ok h0 h1)
    · exact absurd h hO
  flowStep := fun sc s' h_ok h1 h1' path => ⟨path.step h_ok, fun hk => hk.step h_ok h1 h1'⟩
  flowClose := fun sc s' h_ok h1 h0' hD path => by
    have C : CloseStep input sc s' := ⟨h_ok, h1, h0', path, hD⟩
    exact ⟨fun h => absurd h (S.closeLine _ _ C), 
      fun hk => (hk.split ValueLineOpen).elim (S.closeKeyValue _ _ C) fun hv =>
        (hv.split SeqLevelOpen).elim (fun h => S.closeKeySeq _ _ C (h.mono fun _ h => h.2))
          (S.closeKeyRest _ _ C),
      S.closeAhead _ _ C⟩

/-- **The trace leg off the sides** (item 790): the sides at an input give `ScanTraceGap` there. -/
lemma scanTraceGap_of_sides {input : String} (S : TraceSides input) :
    ∃ B BF, ScanTraceGap B BF input :=
  ⟨_, _, (framesColonGap_of_sides S).framesKeyGap.framesFlowGap.framesGap.gap⟩

/-! ### The sides paid at every input (items 793 on) -/

lemma adOf_flowLevel (p : ScannerState) : (adOf p).flowLevel = p.flowLevel := by
  unfold adOf; split <;> rfl

lemma adOf_peek (p : ScannerState) : (adOf p).peek? = p.peek? := by
  unfold adOf; split <;> rfl

/-- **The base close's landing** (item 793): the step that leaves the last flow collection is the
`]` / `}`'s own, one column right of it, with no key allowed. -/
lemma close_step_col {sc s' : ScannerState} (h_ok : scanNextToken sc = .ok (some s'))
    (h1 : 1 ≤ sc.flowLevel) (h0 : s'.flowLevel = 0) : s'.col ≠ 0 := by
  obtain ⟨p, c, hp, hk⟩ := step_kind h_ok
  have hfl : p.flowLevel = sc.flowLevel :=
    L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hp
  have hpk : (adOf p).peek? = some c := by
    rw [adOf_peek]; exact L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hp
  have hfa : (adOf p).flowLevel = sc.flowLevel := by rw [adOf_flowLevel, hfl]
  rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · have := ScannerCorrectness.scanDirective_preserves_flowLevel _ _ hd; omega
  · rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
    · have := ScannerCorrectness.scanDocumentStart_preserves_flowLevel p; omega
    · have := ScannerCorrectness.scanDocumentEnd_preserves_flowLevel _ _ hm; omega
  · unfold scanNextToken_dispatchFlowIndicators at hf
    simp only [bind, Except.bind, pure, Except.pure] at hf
    split at hf
    · cases hf
    · repeat' split at hf
      all_goals first
        | cases hf
        | (simp only [Except.ok.injEq, Option.some.injEq] at hf; subst hf)
        | skip
      · have := L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel (adOf p); omega
      · rename_i g1 g2 g3 g4 g5
        have hc : c = ']' := by simp_all
        subst hc
        show ((adOf p).emit .flowSequenceEnd).advance.col ≠ 0
        rw [L4YAML.Proofs.ScalarWalkColFloor.advance_col_succ_of_peek
          (s := (adOf p).emit .flowSequenceEnd) hpk (by decide)]; omega
      · have := L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel (adOf p); omega
      · rename_i g1 g2 g3 g4 g5
        have hc : c = '}' := by simp_all
        subst hc
        show ((adOf p).emit .flowMappingEnd).advance.col ≠ 0
        rw [L4YAML.Proofs.ScalarWalkColFloor.advance_col_succ_of_peek
          (s := (adOf p).emit .flowMappingEnd) hpk (by decide)]; omega
      · rename_i hfe
        have := ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ hfe; omega
  · have := ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ hi.2
    unfold adOf at hfa; omega
  · have := ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
    unfold adOf at hfa; omega

/-- **`SideCloseLine` PAID** (item 793), at every input. -/
lemma sideCloseLine (input : String) : SideCloseLine input :=
  fun _ _ C h => close_step_col C.1 C.2.1 C.2.2.1 h.1

/-- **The column is positive behind a cursor on its line** (item 797): of two cursors of one input on
one line, the later stands right of column 0 where the earlier's character is no byte-order mark. -/
lemma col_pos_of_corr {s₁ s₂ : ScannerState} {a b : SurfPos}
    (h₁ : ScannerSurfCorr s₁ a) (h₂ : ScannerSurfCorr s₂ b)
    (h_in : s₂.input = s₁.input) (h_off : s₁.offset < s₂.offset) (h_line : s₂.line = s₁.line)
    (h_bom : a.chars.head? ≠ some '\uFEFF') : 0 < s₂.col := by
  obtain ⟨mid, hmid⟩ := corr_suffix_of_offset_le h₁ h₂ h_in (Nat.le_of_lt h_off)
  obtain ⟨pre, hpre, hz⟩ := h₁.input_prefix
  have hs₂ : s₂.input.toList = (pre ++ mid) ++ b.chars := by rw [h_in, hpre, hmid, List.append_assoc]
  have l₁ := h₁.line_col pre hpre
  have l₂ := h₂.line_col (pre ++ mid) hs₂
  have hmne : 1 ≤ mid.length := by
    cases mid with
    | cons x xs => simp
    | nil =>
      exfalso
      obtain ⟨p2, e2, z2⟩ := h₂.input_prefix
      have : p2 = pre := List.append_cancel_right (by rw [← e2, hs₂]; simp)
      subst this; omega
  have hnb : ∀ ch ∈ mid, (ch == '\n' || ch == '\r') = false := fun ch hm => by
    cases hx : (ch == '\n' || ch == '\r') with
    | false => rfl
    | true =>
      exfalso
      have hb : L4YAML.CharPredicates.isLineBreakProp ch := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with rfl | rfl
        · exact .inl (by simp [L4YAML.CharPredicates.isLineFeedProp])
        · exact .inr (by simp [L4YAML.CharPredicates.isCarriageReturnProp])
      have := lineBreaks_lt_of_break pre mid ⟨ch, hm, hb⟩ (fun h => l₁.2.2.2.2.1 ⟨h.1, by
        rw [hmid]
        cases mid with
        | nil => cases hm
        | cons x xs => simpa using h.2⟩)
      have e₁ := l₁.2.2.2.1
      have e₂ := l₂.2.2.2.1
      omega
  have hcol := colOf_append pre mid hnb
  rcases l₂.2.2.2.2.2 with c2 | ⟨hd, -, c2⟩
  · omega
  · cases pre with
    | nil =>
      exfalso; apply h_bom
      rw [hmid]
      cases mid with
      | nil => simp at hmne
      | cons x xs => simpa using hd
    | cons x xs => simp only [List.length_append, List.length_cons] at c2; omega

/-- **`SideDirective` PAID** (item 797): the `%` step stays on its line and moves the cursor, so it
lands right of column 0. -/
lemma sideDirective (input : String) : SideDirective input := by
  intro sc s' p B _ hp _ _ hd ⟨hcol, _⟩
  obtain ⟨-, -, -, -, sn, -, -, -, -, hcorr, -⟩ := B.2.2.2.1.2.1
  obtain ⟨sp, hcp⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sn hcorr p '%' hp
  have hpk := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hp
  obtain ⟨sp', hcs⟩ := L4YAML.Proofs.StructureCoupling.scanDirective_corr p sp hcp
    (by rw [hpk]; decide) s' hd
  have hin : s'.input = p.input := by
    rw [scanNextToken_input hcorr B.1, L4YAML.Proofs.TabIndentBridge.preprocess_input hp]
  have hlt : p.offset < p.inputEnd := by
    unfold ScannerState.peek? at hpk
    split at hpk
    · assumption
    · cases hpk
  have hoff := L4YAML.Proofs.ScannerCorrectness.scanDirective_offset_lt p s' hlt hd
  have hline := (L4YAML.Proofs.StaleCursorFloor.scanDirective_line_ind hpk hd).1
  have hh : sp.chars.head? ≠ some '\uFEFF' := by
    rw [← peek_eq_head_of_corr hcp, hpk]; decide
  have := col_pos_of_corr hcp hcs hin hoff hline hh
  omega

/-- **The base close's token** (item 798): the step that leaves the last flow collection pushes a
`]` or a `}`. -/
lemma close_step_last {sc s' : ScannerState} (h_ok : scanNextToken sc = .ok (some s'))
    (h1 : 1 ≤ sc.flowLevel) (h0 : s'.flowLevel = 0) :
    ∃ t, s'.tokens.back? = some t ∧ t.val.isFlowClose = true := by
  obtain ⟨p, c, hp, hk⟩ := step_kind h_ok
  have hfl : p.flowLevel = sc.flowLevel :=
    L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hp
  have hfa : (adOf p).flowLevel = sc.flowLevel := by rw [adOf_flowLevel, hfl]
  rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · have := ScannerCorrectness.scanDirective_preserves_flowLevel _ _ hd; omega
  · rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
    · have := ScannerCorrectness.scanDocumentStart_preserves_flowLevel p; omega
    · have := ScannerCorrectness.scanDocumentEnd_preserves_flowLevel _ _ hm; omega
  · unfold scanNextToken_dispatchFlowIndicators at hf
    simp only [bind, Except.bind, pure, Except.pure] at hf
    split at hf
    · cases hf
    · repeat' split at hf
      all_goals first
        | cases hf
        | (simp only [Except.ok.injEq, Option.some.injEq] at hf; subst hf)
        | skip
      · have := L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel (adOf p); omega
      · exact ⟨_, by rw [L4YAML.Proofs.StreamAccum.scanFlowSequenceEnd_tokens, Array.back?_push], rfl⟩
      · have := L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel (adOf p); omega
      · exact ⟨_, by rw [L4YAML.Proofs.StreamAccum.scanFlowMappingEnd_tokens, Array.back?_push], rfl⟩
      · rename_i hfe
        have := ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ hfe; omega
  · have := ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ hi.2
    unfold adOf at hfa; omega
  · have := ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
    unfold adOf at hfa; omega

/-- **`SideCloseAhead` PAID** (item 798): the base close's last token is no property. -/
lemma sideCloseAhead (input : String) : SideCloseAhead input := by
  intro sc s' C _ _ _ _ _ _ _ hpl _
  obtain ⟨t, ht, hcl⟩ := close_step_last C.1 C.2.1 C.2.2.1
  obtain ⟨u, hu, hv⟩ := hpl
  rw [ht] at hu; cases hu
  cases h : t.val <;> simp_all [YamlToken.isFlowClose, YamlToken.isNodeProperty]

/-- **The landing behind a dangling property is `PropOpen`** (item 810): the scanner's mid-stream
§9.2 check refuses a crossed break, and the walk on the property's line keeps the tokens and the
levels. -/
lemma propOpen_of_stayProp {sc s_prep s' : ScannerState} {c : Char} {sp : SurfPos}
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_corr : ScannerSurfCorr sc sp) (h_ls : sc.col = 0 → sc.simpleKeyAllowed = true)
    (h : StayProp sc) : PropOpen s_prep := by
  obtain ⟨⟨t, hb, hprop⟩, hd, h_nic, h_ska⟩ := h
  have h_nf : s_prep.inFlow = false := by
    unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl
  have h_col : sp.col ≠ 0 := fun hz => by
    have := h_ls (by rw [← h_corr.col_eq]; exact hz)
    rw [h_ska] at this; cases this
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, -⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol sc sp s_prep c h_corr h_pre
  rcases h_disj with ⟨-, -, -, h_save⟩ | ⟨-, -, h_ind, h_keep, -⟩
  · exact absurd (dangling_none_of_step h_ok h_pre (h_save h_col h_nf).2.2.1).1 hd
  obtain ⟨-, h_tok, -, h_ska'⟩ := h_keep h_nic h_ska
  refine ⟨?_, h_ska', ?_⟩
  · rw [h_tok]
    obtain ⟨ts, p, hts⟩ := Array.eq_push_of_size_ne_zero (xs := sc.tokens) (by
      intro h; rw [Array.eq_empty_of_size_eq_zero h] at hb; cases hb)
    rw [hts, Array.back?_push] at hb
    obtain rfl := Option.some.inj hb
    have hph : p.val ≠ .placeholder := fun h => by rw [h] at hprop; cases hprop
    exact ⟨ts.size, by rw [hts, Array.size_push]; exact L4YAML.Proofs.StreamAccum.prevRealIdx?_push_top hph,
      by rw [hts, L4YAML.Proofs.StreamAccum.push_getElem!_top]; exact hprop⟩
  · have h_nf' : sc.inFlow = false := by unfold ScannerState.inFlow; rw [h0]; rfl
    unfold danglingNodePos? at hd ⊢
    rw [h_nf, h_tok, h_ind h_nic]
    rw [h_nf'] at hd
    exact hd

/-- **`SideOpenProp` PAID** (item 810): the base open behind a dangling property stands on
`SlotOpen`'s second side, so it is a key only. -/
lemma sideOpenProp (input : String) : SideOpenProp input := by
  intro sc s' B _ hs hO
  obtain ⟨s_prep, c, h_pre, -⟩ := scanNextToken_keyStack B.1
  obtain ⟨_, _, sp_scan, _, _, _, _, _, h_corr, _, _, _, _, h_ls⟩ := id B.2.2.2.2.1
  exact hO.2 s_prep c h_pre (.inr (propOpen_of_stayProp B.1 B.2.1 h_pre h_corr h_ls hs))

/-! ### The rest of a node's line (item 812) -/

/-- Every scan prefix has a surface position. -/
lemma corr_of_prefix {input : String} {sc : ScannerState} (path : ScanPrefix input sc) :
    ∃ sp, ScannerSurfCorr sc sp := by
  induction path with
  | seed =>
    obtain ⟨_, _, sp, _, _, _, _, _, h, _⟩ := scanSeed_frames0 input
    exact ⟨sp, h⟩
  | step _ h ih =>
    obtain ⟨sp, hc⟩ := ih
    exact L4YAML.Proofs.ScanStrictCoupling.scanNextToken_corr _ sp hc _ h

/-- A flow indicator that leaves depth 0 from inside a collection passed `validateFlowClose`: no
`[` / `{` on the rest of its line. -/
lemma restNodeStop_of_flowClose {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s'))
    (h_in : 0 < s.flowLevel) (h0 : s'.flowLevel = 0)
    (hend : s'.inputEnd = s'.input.utf8ByteSize) :
    L4YAML.Proofs.LineOpenGuard.RestNodeStop s' := by
  replace h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · have hs := Option.some.inj (Except.ok.inj h); subst hs
    rw [L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel] at h0; omega
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i hv
            have hs := Option.some.inj (Except.ok.inj h); subst hs
            exact L4YAML.Proofs.LineOpenGuard.restNodeStop_of_validateFlowClose hend h0 hv
    · split at h
      · have hs := Option.some.inj (Except.ok.inj h); subst hs
        rw [L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel] at h0; omega
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i hv
                have hs := Option.some.inj (Except.ok.inj h); subst hs
                exact L4YAML.Proofs.LineOpenGuard.restNodeStop_of_validateFlowClose hend h0 hv
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i s_fe hfe
                have hs := Option.some.inj (Except.ok.inj h); subst hs
                rw [L4YAML.Proofs.ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ hfe] at h0; omega
          · simp at h

/-- A flow indicator taken at depth 0 opens a collection. -/
lemma flow_dispatch_open {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) (h0 : s.flowLevel = 0) :
    1 ≤ s'.flowLevel := by
  have hc := flow_dispatch_bracket h h0
  replace h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · have hs := Option.some.inj (Except.ok.inj h); subst hs
    rw [L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel]; omega
  · split at h
    · rcases hc with rfl | rfl <;> simp_all
    · split at h
      · have hs := Option.some.inj (Except.ok.inj h); subst hs
        rw [L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel]; omega
      · split at h
        · rcases hc with rfl | rfl <;> simp_all
        · split at h
          · rcases hc with rfl | rfl <;> simp_all
          · simp at h

/-- **The rest of a node's line opens no flow collection** (item 812): behind the step that left a
node's last token at depth 0, the cursor is at a line's start or the line's rest stops off `[` / `{`.
Read off the step alone: each scan that ends a node checked what follows it. -/
lemma nodeRest_of_step {p sc : ScannerState} {sp : SurfPos}
    (h_ok : scanNextToken p = .ok (some sc)) (hp : ∃ sp_p, ScannerSurfCorr p sp_p)
    (h0 : sc.flowLevel = 0) (h_nl : NodeLast sc) (h_corr : ScannerSurfCorr sc sp) :
    sp.col = 0 ∨ L4YAML.Proofs.LineOpenGuard.LineNodeStop sp.chars := by
  obtain ⟨sp_p, hcp⟩ := hp
  obtain ⟨q, c, hq, hk⟩ := step_kind h_ok
  have hfl : q.flowLevel = p.flowLevel :=
    L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hq
  rcases hk with ⟨rfl, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · obtain ⟨sp_q, hcq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr p sp_p hcp q '%' hq
    have hpk := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hq
    obtain ⟨sp', -, hcs, hline, -⟩ := scanDirective_trace q sp_q hcq hpk sc hd
    obtain rfl := ScannerSurfCorr_unique h_corr hcs
    right
    rcases hline with h | ⟨ch, rest, h, hb⟩
    · rw [h]; exact .nil
    · rw [h]
      exact .stop rest (by rintro (rfl | rfl) <;> exact absurd hb (by decide)) (.inl (.inl (.inl hb)))
  · rcases hm with ⟨-, rfl⟩ | ⟨-, hd⟩
    · exact absurd h_nl (not_nodeLast_docStart _)
    · exact .inr (((L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_restTailSuffix h_corr.end_eq hd).mono
        (fun _ h => .inl (.inl h))).to_surface h_corr)
  · by_cases hpl : p.flowLevel = 0
    · have := flow_dispatch_open hf (by rw [adOf_flowLevel, hfl]; exact hpl)
      omega
    · exact .inr ((restNodeStop_of_flowClose hf (by rw [adOf_flowLevel, hfl]; omega) h0
        h_corr.end_eq).to_surface h_corr)
  · exact absurd h_nl (TPendingNode.not_nodeLast_dispatchBlock hi.2)
  · by_cases hpr : c = '&' ∨ c = '!'
    · exact absurd h_nl (not_nodeLast_of_prop hc.2.2 hpr)
    · have hfc := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
      exact L4YAML.Proofs.LineOpenGuard.col0_or_lineStop
        (L4YAML.Proofs.LineOpenGuard.dispatchContent_restNodeStop
          (by unfold ScannerState.inFlow; rw [← hfc, h0]; rfl)
          (fun h => hpr (.inl h)) (fun h => hpr (.inr h)) h_corr.end_eq hc.2.2) h_corr

/-- The same along a scan prefix: the seed's last token is no node's. -/
lemma nodeRest_of_prefix {input : String} {sc : ScannerState} {sp : SurfPos}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0) (h_nl : NodeLast sc)
    (h_corr : ScannerSurfCorr sc sp) :
    sp.col = 0 ∨ L4YAML.Proofs.LineOpenGuard.LineNodeStop sp.chars := by
  cases path with
  | seed =>
    exfalso
    obtain ⟨t, ht, hv⟩ := h_nl
    unfold scanSeed at ht
    split at ht
    · simp only [ScannerState.consumeBOM, ScannerState.advance] at ht
      repeat' split at ht
      all_goals
        simp [ScannerState.emit, ScannerState.mk'] at ht
        subst ht
        rcases hv with hv | hv | hv <;> cases hv
    · simp [ScannerState.emit, ScannerState.mk'] at ht
      subst ht
      rcases hv with hv | hv | hv <;> cases hv
  | step hp h => exact nodeRest_of_step h (corr_of_prefix hp) h0 h_nl h_corr

/-- A node's last token is a completed tail: real, and `completesFlowValue`. -/
lemma NodeLast.completedTail {sc : ScannerState} (h : NodeLast sc) :
    L4YAML.Proofs.StreamAccum.CompletedTail sc ∧ RealLast sc := by
  obtain ⟨t, hb, hv⟩ := h
  obtain ⟨ts, p, hts⟩ := Array.eq_push_of_size_ne_zero (xs := sc.tokens) (by
    intro h; rw [Array.eq_empty_of_size_eq_zero h] at hb; cases hb)
  rw [hts, Array.back?_push] at hb
  obtain rfl := Option.some.inj hb
  have hph : p.val ≠ .placeholder := fun h => by rw [h] at hv; rcases hv with hv | hv | hv <;> cases hv
  have hcf : p.val.completesFlowValue = true ∧ p.val.isNodeProperty = false := by
    rcases hv with hv | hv | hv
    · cases hp : p.val <;> simp_all [YamlToken.isNodeBody, YamlToken.completesFlowValue, YamlToken.isNodeProperty]
    · rw [hv]; exact ⟨rfl, rfl⟩
    · rw [hv]; exact ⟨rfl, rfl⟩
  have hlr : L4YAML.Proofs.FlowAdjacency.LastTokenReal sc.tokens := by
    rw [hts]
    exact ⟨by simp, by simpa [Array.size_push, L4YAML.Proofs.StreamAccum.push_getElem!_top] using hph⟩
  refine ⟨⟨hlr, p.val, ?_, hcf.1⟩, p, by rw [hts, Array.back?_push], hph, hcf.2⟩
  rw [hlr.lastRealTokenVal, hts]
  simp [Array.size_push, L4YAML.Proofs.StreamAccum.push_getElem!_top]

/-- The base open's two readings (item 812): §9.2's bare-document check passed at the landing, and
the bracket's token stands at the landing's column. -/
lemma open_step_parts {sc s_prep s' : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    scanNextToken_checkBareDocument s_prep = .ok () ∧
      s'.tokens[s_prep.tokens.size]!.pos.col = s_prep.col := by
  have hfl0 : s_prep.flowLevel = 0 := (L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel sc s_prep c h_pre).trans h0
  refine ⟨?_, ?_⟩
  · have h_ok' := h_ok
    unfold scanNextToken at h_ok'
    simp only [bind, Except.bind, pure, Except.pure] at h_ok'
    rw [h_pre] at h_ok'
    simp only at h_ok'
    split at h_ok'
    · simp at h_ok'
    split at h_ok'
    · simp at h_ok'
    generalize h_str_eq : scanNextToken_dispatchStructural s_prep c = str_res at h_ok'
    split at h_ok'
    · simp at h_ok'
    · split at h_ok'
      · rename_i s_str
        have h := Except.ok.inj h_ok'; injection h with h; subst h
        have := ScannerCorrectness.dispatchStructural_preserves_flowLevel _ _ _ h_str_eq
        omega
      · split at h_ok'
        · simp at h_ok'
        · split at h_ok'
          · simp at h_ok'
          rename_i u h_bare
          cases u
          exact h_bare
  · obtain ⟨sp, c', h_pre', -, h_d⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h_ok
    rw [h_pre] at h_pre'
    simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h_pre'
    obtain ⟨rfl, rfl⟩ := h_pre'
    have hfl : s_prep.flowLevel = 0 := (L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel sc s_prep c h_pre).trans h0
    have hnf : s_prep.inFlow = false := by unfold ScannerState.inFlow; simp [hfl]
    rcases h_d with h_d | ⟨sa, hsa, h_d⟩
    · have := ScannerCorrectness.dispatchStructural_preserves_flowLevel _ _ _ h_d
      omega
    have hfa : sa.flowLevel = 0 := by rcases hsa with rfl | rfl <;> exact hfl
    have hta : sa.tokens = s_prep.tokens := by rcases hsa with rfl | rfl <;> rfl
    have hia : sa.indents = s_prep.indents := by rcases hsa with rfl | rfl <;> rfl
    have opn : ∀ {p : Positioned YamlToken}, s'.flowLevel = sa.flowLevel + 1 →
        s'.tokens = sa.tokens.push p → p.val.isFlowOpen = true → s'.indents = sa.indents →
        s'.simpleKey.possible = false → p.pos.col = sa.col →
        s'.tokens[s_prep.tokens.size]!.pos.col = s_prep.col := fun e htok hop hind hposs hpc => by
      rw [hta] at htok
      rw [htok, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push_size]
      rcases hsa with rfl | rfl <;> exact hpc
    rcases h_d with h_d | h_d | h_d
    · have hc := flow_dispatch_bracket h_d hfa
      unfold scanNextToken_dispatchFlowIndicators at h_d
      simp only [bind, Except.bind, pure, Except.pure] at h_d
      split at h_d
      · cases h_d
      · repeat' split at h_d
        all_goals first
          | cases h_d
          | (simp only [Except.ok.injEq, Option.some.injEq] at h_d; subst h_d)
          | skip
        · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel sa)
            (L4YAML.Proofs.StreamAccum.scanFlowSequenceStart_tokens sa) rfl
            (L4YAML.Proofs.EmitterScannability.scanFlowSequenceStart_preserves_indents sa)
            (ScannerCorrectness.scanFlowSequenceStart_simpleKey_cleared sa) rfl
        · rcases hc with rfl | rfl <;> simp_all
        · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel sa)
            (L4YAML.Proofs.StreamAccum.scanFlowMappingStart_tokens sa) rfl
            (L4YAML.Proofs.EmitterScannability.scanFlowMappingStart_preserves_indents sa)
            (ScannerCorrectness.scanFlowMappingStart_simpleKey_cleared sa) rfl
        · rcases hc with rfl | rfl <;> simp_all
        · rcases hc with rfl | rfl <;> simp_all
    · have := ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ h_d
      omega
    · have := ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h_d
      omega

/-- **The base open behind a node's last token stands on a slot** (item 812; `a: b⏎[c]: d`): the
node's line admits no `[` / `{` (`nodeRest_of_prefix`), so the landing crossed a break, and §9.2's
bare-document check lets it through only at an open level's column. -/
lemma slotStand_of_nodeLast {input : String} {sc s_prep s' : ScannerState} {c : Char}
    (B : BaseStep input sc s') (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) (h_nl : NodeLast sc) :
    SlotStand s_prep s' := by
  obtain ⟨_, _, sp, _, _, _, _, _, h_corr, _, _, h_base, _, h_ls⟩ := id B.2.2.2.2.1
  obtain ⟨h_bare, h_col⟩ := open_step_parts B.1 B.2.1 h1 h_pre
  have h_c : c = '[' ∨ c = '{' := (open_step_bracket B.1 B.2.1 h1).2 _ _ h_pre
  have h_nf : s_prep.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, B.2.1]; rfl
  obtain ⟨h_ct, h_rl⟩ := h_nl.completedTail
  have h_ska : s_prep.simpleKeyAllowed = true := by
    by_cases hz : sp.col = 0
    · exact L4YAML.Proofs.StreamAccum.preprocess_simpleKeyAllowed_mono
        (h_ls (by rw [← h_corr.col_eq]; exact hz)) h_pre
    obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk, -⟩ :=
      L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol sc sp s_prep c h_corr h_pre
    rcases h_disj with ⟨-, -, -, h_save⟩ | ⟨rfl, -⟩
    · exact (h_save hz h_nf).2.2.1
    · exfalso
      have h_eq : sp_p = sp_ws := by
        cases h_pk with
        | inl h => exact h
        | inr h => rw [L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre] at h; cases h
      subst h_eq
      exact L4YAML.Proofs.LineOpenGuard.LineNoOpen.no_open_across_whites
        ((nodeRest_of_prefix B.2.2.1 B.2.1 h_nl h_corr).resolve_left hz).toLineNoOpen h_ws
        (L4YAML.Proofs.LineOpenGuard.head_of_peek h_corr_p
          (L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre)) h_c
  refine ⟨?_, ?_⟩
  · rw [h_col]
    cases h_op : s_prep.indents.any fun e => e.column == (s_prep.col : Int) with
    | true => rfl
    | false =>
      exact (L4YAML.Proofs.StreamAccum.bareDocument_refutes_landing
        (h_nb := fun hb => by
          rw [not_boundary_of_peek (L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre)
            (by rcases h_c with rfl | rfl <;> decide) (by rcases h_c with rfl | rfl <;> decide)] at hb
          exact Bool.noConfusion hb.2)
        h_bare h_pre h_nf h_ska h_base h_op h_ct).elim
  · obtain ⟨i, hi, hp⟩ := preprocess_realPrev h_rl.prev h_pre
    left
    unfold propsRunStart
    rw [hi]
    simp [hp]

/-- **`SideOpenNode` PAID** (item 812): the base open behind a node's last token is a key only. -/
lemma sideOpenNode (input : String) : SideOpenNode input := by
  intro sc s' B h1 hn hO
  obtain ⟨s_prep, c, h_pre, -⟩ := scanNextToken_keyStack B.1
  exact hO.2 s_prep c h_pre (.inl (slotStand_of_nodeLast B h1 h_pre hn))

/-! ### The base open under its park's floor (item 864) -/

/-- An array that ends in a real token. -/
lemma lastReal_of_toList {ts : Array (Positioned YamlToken)} {l : List (Positioned YamlToken)}
    {x : Positioned YamlToken} (h : ts.toList = l ++ [x]) (hx : x.val ≠ .placeholder) :
    L4YAML.Proofs.FlowAdjacency.LastTokenReal ts := by
  have : ts = l.toArray.push x := by
    apply Array.ext'
    simpa using h
  rw [this]
  exact L4YAML.Proofs.FlowAdjacency.lastTokenReal_push hx

/-- A flow indicator's own token is last, and real. -/
lemma flow_dispatch_lastReal {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) :
    L4YAML.Proofs.FlowAdjacency.LastTokenReal s'.tokens := by
  replace h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · have hs := Option.some.inj (Except.ok.inj h); subst hs
    exact (L4YAML.Proofs.StreamAccum.tailOf_scanFlowSequenceStart _).2
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · have hs := Option.some.inj (Except.ok.inj h); subst hs
            exact (L4YAML.Proofs.StreamAccum.tailOf_scanFlowSequenceEnd _).2
    · split at h
      · have hs := Option.some.inj (Except.ok.inj h); subst hs
        exact (L4YAML.Proofs.StreamAccum.tailOf_scanFlowMappingStart _).2
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · have hs := Option.some.inj (Except.ok.inj h); subst hs
                exact (L4YAML.Proofs.StreamAccum.tailOf_scanFlowMappingEnd _).2
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i s_fe hfe
                have hs := Option.some.inj (Except.ok.inj h); subst hs
                exact (L4YAML.Proofs.StreamAccum.tailOf_scanFlowEntry hfe).2
          · simp at h

/-- **Behind a step that leaves no directive pending the last token is real** (item 864): every
dispatch pushes its own token last. -/
lemma lastReal_of_step {p sc : ScannerState} (h_ok : scanNextToken p = .ok (some sc))
    (h_dp : sc.directivesPresent = false) :
    L4YAML.Proofs.FlowAdjacency.LastTokenReal sc.tokens := by
  obtain ⟨q, c, hq, hk⟩ := step_kind h_ok
  rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at h_dp; cases h_dp
  · rcases hm with ⟨-, rfl⟩ | ⟨-, hd⟩
    · obtain ⟨ends, ds, htk, -, hds⟩ :=
        L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens q
      exact lastReal_of_toList htk (by rw [hds]; nofun)
    · obtain ⟨ends, de, htk, -, hde⟩ :=
        L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens q sc hd
      exact lastReal_of_toList htk (by rw [hde]; nofun)
  · exact flow_dispatch_lastReal hf
  · exact L4YAML.Proofs.LineOpenGuard.dispatchBlockIndicators_lastTokenReal hi.2
  · by_cases hpr : c = '&' ∨ c = '!'
    · obtain ⟨t, ht, hpush⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_prop hc.2.2 hpr
      rw [hpush]
      exact L4YAML.Proofs.FlowAdjacency.lastTokenReal_push (by rintro h; simp only at h; subst h; cases ht)
    · obtain ⟨t, ht, hpush⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push hc.2.2
        (fun h => hpr (.inl h)) (fun h => hpr (.inr h))
      rw [hpush]
      exact L4YAML.Proofs.FlowAdjacency.lastTokenReal_push (by rintro h; simp only at h; subst h; cases ht)

/-- The same along a scan prefix: the seed's last token is the stream's start. -/
lemma lastReal_of_prefix {input : String} {sc : ScannerState} (path : ScanPrefix input sc)
    (h_dp : sc.directivesPresent = false) :
    L4YAML.Proofs.FlowAdjacency.LastTokenReal sc.tokens := by
  cases path with
  | seed =>
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals
        refine ⟨by simp [ScannerState.emit, ScannerState.mk'], ?_⟩
        simp [ScannerState.emit, ScannerState.mk']
    · refine ⟨by simp [ScannerState.emit, ScannerState.mk'], ?_⟩
      simp [ScannerState.emit, ScannerState.mk']
  | step _ h => exact lastReal_of_step h h_dp

/-- **Behind a step outside a flow collection the indent check is armed, the cursor is off its
line's start, or no level is open** (item 864; `nodeArmed_of_step` for every step): a marker unwinds
the stack, an indicator and a flow close end inside their line. -/
lemma armed_of_step {p sc : ScannerState} {sp_p : SurfPos}
    (h_ok : scanNextToken p = .ok (some sc)) (hcp : ScannerSurfCorr p sp_p)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase p) (h0 : sc.flowLevel = 0) :
    sc.needIndentCheck = true ∨ 0 < sc.col ∨ sc.currentIndent < 0 := by
  obtain ⟨q, c, hq, hk⟩ := step_kind h_ok
  have hfl : q.flowLevel = p.flowLevel :=
    L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hq
  have hbq := L4YAML.Proofs.IndentStackBase.preprocess_base hq h_base
  have hpk := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hq
  rcases hk with ⟨rfl, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · right; left
    obtain ⟨sp_q, hcq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr p sp_p hcp q '%' hq
    obtain ⟨sp', hcs⟩ := L4YAML.Proofs.StructureCoupling.scanDirective_corr q sp_q hcq
      (by rw [hpk]; decide) sc hd
    have hin : sc.input = q.input := by
      rw [scanNextToken_input hcp h_ok, L4YAML.Proofs.TabIndentBridge.preprocess_input hq]
    have hlt : q.offset < q.inputEnd := by
      unfold ScannerState.peek? at hpk
      split at hpk
      · assumption
      · cases hpk
    have hoff := L4YAML.Proofs.ScannerCorrectness.scanDirective_offset_lt q sc hlt hd
    have hline := (L4YAML.Proofs.StaleCursorFloor.scanDirective_line_ind hpk hd).1
    have hh : sp_q.chars.head? ≠ some '\uFEFF' := by
      rw [← peek_eq_head_of_corr hcq, hpk]; decide
    exact col_pos_of_corr hcq hcs hin hoff hline hh
  · right; right
    rcases hm with ⟨-, rfl⟩ | ⟨-, hd⟩
    · exact L4YAML.Proofs.ColFloor.scanDocumentStart_currentIndent_neg hbq
    · exact L4YAML.Proofs.ColFloor.scanDocumentEnd_currentIndent_neg hd hbq
  · right; left
    by_cases hpl : p.flowLevel = 0
    · have := flow_dispatch_open hf (by rw [adOf_flowLevel, hfl]; exact hpl)
      omega
    · have := close_step_col h_ok (by omega) h0
      omega
  · right; left
    exact L4YAML.Proofs.LineOpenGuard.dispatchBlockIndicators_col_pos (by rw [adOf_peek]; exact hpk) hi.2
  · have hfc := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
    rcases L4YAML.Proofs.LineOpenGuard.dispatchContent_nic_or_col_any
      (by unfold ScannerState.inFlow; rw [← hfc, h0]; rfl)
      (by rw [adOf_peek]; exact hpk) hc.2.1 hc.2.2 with h | h
    · exact .inl h
    · exact .inr (.inl h)

/-- The stack's base along a scan prefix. -/
lemma base_of_prefix {input : String} {sc : ScannerState} (path : ScanPrefix input sc) :
    L4YAML.Proofs.IndentStackBase.SentinelBase sc := by
  induction path with
  | seed => exact (scanSeed_depth0 input).2.2.2.base
  | step _ h_ok ih => exact L4YAML.Proofs.IndentStackBase.scanNextToken_base h_ok ih

/-- The same along a scan prefix: at the seed no level is open. -/
lemma armed_of_prefix {input : String} {sc : ScannerState} (path : ScanPrefix input sc)
    (h0 : sc.flowLevel = 0) :
    sc.needIndentCheck = true ∨ 0 < sc.col ∨ sc.currentIndent < 0 := by
  cases path with
  | seed =>
    right; right
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals simp [ScannerState.currentIndent, ScannerState.emit, ScannerState.mk']
    · simp [ScannerState.currentIndent, ScannerState.emit, ScannerState.mk']
  | step hp h =>
    obtain ⟨sp_p, hcp⟩ := corr_of_prefix hp
    exact armed_of_step h hcp (base_of_prefix hp) h0

/-- **An under-run crossed a line** (item 864): off the park's line start the walk re-armed the key
flag and ran the unwind, so the landing's top level is at or left of it. -/
lemma underRun_crossed {m : Nat} {sc s_prep : ScannerState} {c : Char} {sp_scan sp_prep sp_mid : SurfPos}
    (h₁ : ScannerSurfCorr sc sp_scan) (h₂ : ScannerSurfCorr s_prep sp_prep)
    (hssl : SSLComments sp_scan sp_mid) (h0 : sp_mid.col = 0)
    (hu : L4YAML.Proofs.FlowIndexLift.WhiteRunUnderRun m sp_mid sp_prep)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_col : 0 < sc.col) (h_nf : s_prep.inFlow = false) :
    s_prep.simpleKeyAllowed = true ∧
      (s_prep.currentIndent ≤ (s_prep.col : Int) ∨ s_prep.indents.size ≤ 1) := by
  obtain ⟨j, sx, hj, hi, hw, hd⟩ := hu
  have hcx : sx.col = j := by rw [L4YAML.Proofs.LandingTab.SIndent_col' hi, h0]; omega
  obtain ⟨ws, hws, hcol, -⟩ := whites_bytes hw
  obtain ⟨sp_mid', sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk, -⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol sc sp_scan s_prep c h₁ h_pre
  obtain rfl := ScannerSurfCorr_unique h₂ h_corr_p
  obtain rfl : sp_prep = sp_ws := by
    cases h_pk with
    | inl h => exact h
    | inr h => rw [L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre] at h; cases h
  have hsc : sp_scan.col = sc.col := h₁.col_eq
  rcases h_disj with ⟨-, -, -, h_save⟩ | ⟨rfl, -⟩
  · have h := h_save (by omega) h_nf
    exact ⟨h.2.2.1, h.2.2.2⟩
  · exfalso
    obtain ⟨ws', hws', hcol', -⟩ := whites_bytes h_ws
    obtain ⟨t, ht⟩ := sslComments_suffix hssl
    have hmc := sindent_chars hi
    have hlen := congrArg List.length ht
    rw [hmc, hws] at hlen
    simp only [List.length_append, List.length_replicate] at hlen
    have hlen' := congrArg List.length hws'
    simp only [List.length_append] at hlen'
    omega

/-- A real last token that is no property's is the top real one. -/
lemma nonprop_top_of_not_propLast {sc : ScannerState}
    (h_real : L4YAML.Proofs.FlowAdjacency.LastTokenReal sc.tokens) (h_np : ¬ PropLast sc) :
    ∀ i, prevRealIdx? sc.tokens sc.tokens.size = some i → sc.tokens[i]!.val.isNodeProperty = false := by
  intro i hi
  rw [L4YAML.Proofs.StreamAccum.lastTokenReal_prevRealIdx h_real] at hi
  obtain rfl := Option.some.inj hi
  cases hv : sc.tokens[sc.tokens.size - 1]!.val.isNodeProperty with
  | false => rfl
  | true =>
    refine absurd ⟨sc.tokens[sc.tokens.size - 1]!, ?_, hv⟩ h_np
    have hsz := h_real.1
    rw [Array.back?_eq_getElem?, getElem!_pos sc.tokens (sc.tokens.size - 1) (by omega),
      Array.getElem?_eq_getElem (by omega)]

/-- **The base open under its park's floor stands on a slot** (items 864, 866; `a:⏎[b]: c`, `-⏎[a]`,
`a: &x⏎[a]: b`): the park is off its line's start (`armed_of_prefix`), so the landing stands left of
the floor (`underRun_col`) behind a crossed break (`underRun_crossed`); the unwind ran, and a pop that
leaves the landing right of the top is refused, so the landing's column is the top level's; the break
ran §9.2's check on the park, whose gate (`h_face`) is then its slot face. -/
lemma slotStand_of_underRun {input : String} {sc s_prep s' : ScannerState} {c : Char}
    (B : BaseStep input sc s') (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hU : OpenUnderRun ⟨input.toList, 0⟩ sc s_prep c)
    (h_face : danglingNodePos? sc = none →
      sc.indents.size ≤ 1 ∨ L4YAML.Proofs.StreamAccum.SlotFace sc.tokens) :
    SlotStand s_prep s' := by
  obtain ⟨_, _, _, _, _, _, _, _, h_corrT, _, _, h_base, h_mono, _⟩ := id B.2.2.2.2.1
  obtain ⟨h_dp, h_land⟩ := open_step_bracket B.1 B.2.1 h1
  have h_c : c = '[' ∨ c = '{' := h_land _ _ h_pre
  obtain ⟨-, h_col⟩ := open_step_parts B.1 B.2.1 h1 h_pre
  have h_nf : s_prep.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, B.2.1]; rfl
  obtain ⟨m, sp_scan, sp_prep, sp_mid, -, -, -, hfl, -, h₁, h₂, hssl, h0, hu⟩ := id hU
  have h_pos : 0 < sc.col := by
    rcases Nat.eq_zero_or_pos sc.col with hz | hz
    · exfalso
      rcases armed_of_prefix B.2.2.1 B.2.1 with h | h | h
      · rw [hfl.1] at h; cases h
      · omega
      · obtain ⟨j, -, hj, -⟩ := hu
        have := hfl.2
        unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf at this
        omega
    · exact hz
  have h_lt := underRun_col hfl h₁ h₂ hssl h0 hu h_pre (by rcases h_c with rfl | rfl <;> decide) (.inl h_pos)
  obtain ⟨h_ska, h_floor⟩ := underRun_crossed h₁ h₂ hssl h0 hu h_pre h_pos h_nf
  have h_base' := L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base
  refine ⟨?_, ?_⟩
  · rw [h_col]
    by_cases hind : s_prep.indents = sc.indents
    · have hci := L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq hind
      unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf at h_lt
      have h_le : s_prep.currentIndent ≤ (s_prep.col : Int) := by
        rcases h_floor with h | h
        · exact h
        · have := h_base'.currentIndent_of_size_le_one h
          omega
      have h_eq : s_prep.currentIndent = (s_prep.col : Int) := by omega
      obtain ⟨e, hb⟩ : ∃ e, s_prep.indents.back? = some e := by
        cases hb : s_prep.indents.back? with
        | some e => exact ⟨e, rfl⟩
        | none =>
          have := h_base'.size_pos
          simp [Array.back?] at hb; omega
      exact L4YAML.Proofs.StreamAccum.any_of_back? hb (by
        have h := h_eq
        unfold ScannerState.currentIndent at h
        rw [hb] at h
        exact h)
    · obtain ⟨e, h_back, -, he⟩ := L4YAML.Proofs.StreamAccum.preprocess_landing_at_level
        (h_nb := fun hb => by
          rw [not_boundary_of_peek (L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre)
            (by rcases h_c with rfl | rfl <;> decide) (by rcases h_c with rfl | rfl <;> decide)] at hb
          exact Bool.noConfusion hb.2) h_pre hind h_base
      exact L4YAML.Proofs.StreamAccum.any_of_back? h_back he
  · rcases h_face (L4YAML.Proofs.StreamAccum.dangling_none_of_check
      (dangling_check_of_step B.1 h_pre) h_ska) with hsz | hface
    · exfalso
      have := h_base.currentIndent_of_size_le_one hsz
      unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf at h_lt
      omega
    · exact L4YAML.Proofs.StreamAccum.slotFace_preprocess hface h_pre

/-- **`SideOpenReal` PAID** (item 864): the base open under its park's floor, behind a real token
that is no node's last and no property's, is a key only. -/
lemma sideOpenReal (input : String) : SideOpenReal input := by
  intro sc s' B h1 hf hp hO
  rcases hO.1 with ⟨_, _, _, _, _, _, hfin⟩ | ⟨s_prep, c, h_pre, hU⟩
  · exact hf hfin
  · exact hO.2 s_prep c h_pre (.inl (slotStand_of_underRun B h1 h_pre hU fun _ =>
      .inr (L4YAML.Proofs.StreamAccum.slotFace_of_nonprop_top (nonprop_top_of_not_propLast
        (lastReal_of_prefix B.2.2.1 (open_step_bracket B.1 B.2.1 h1).1) hp))))

/-- A content step passed §9.2's bare-document check at its landing and §8.2.2's adjacency check at
its character (item 814). -/
lemma content_step_parts {sc s_prep s' : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s'))
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) (hG : BlockGate s_prep c)
    (hb : scanNextToken_dispatchBlockIndicators (adOf s_prep) c = .ok none) :
    scanNextToken_checkBareDocument s_prep = .ok () ∧
      scanNextToken_checkAdjacentValue (adOf s_prep) c = .ok () := by
  unfold scanNextToken at h_ok
  simp only [bind, Except.bind, pure, Except.pure] at h_ok
  rw [h_pre] at h_ok
  simp only at h_ok
  split at h_ok
  · simp at h_ok
  split at h_ok
  · simp at h_ok
  rw [hG.1] at h_ok
  simp only at h_ok
  split at h_ok
  · simp at h_ok
  split at h_ok
  · simp at h_ok
  rename_i u h_bare
  cases u
  rw [hG.2] at h_ok
  simp only at h_ok
  rw [hb] at h_ok
  simp only at h_ok
  split at h_ok
  · simp at h_ok
  rename_i u h_adj
  cases u
  exact ⟨h_bare, h_adj⟩

/-- **The content step behind a node's last token lands on an open level's column** (items 814, 866).
With the key flag up §9.2's bare-document check says so; with it down the landing is on the node's
line, whose rest (`nodeRest_of_prefix`) hands the content dispatch only a `:`, which §8.2.2's
adjacency check refuses. -/
lemma level_of_nodeLast_step {input : String} {sc s_prep s' : ScannerState} {c : Char}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0) (h_ok : scanNextToken sc = .ok (some s'))
    (h_ls : sc.col = 0 → sc.simpleKeyAllowed = true)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) (hG : BlockGate s_prep c)
    (hb : scanNextToken_dispatchBlockIndicators (adOf s_prep) c = .ok none)
    (h_c : ContentStep s_prep s' c) (h_nl : NodeLast sc) :
    (s_prep.indents.any fun e => e.column == (s_prep.col : Int)) = true := by
  obtain ⟨sp, h_corr⟩ := corr_of_prefix path
  have h_base := base_of_prefix path
  obtain ⟨h_bare, h_adj⟩ := content_step_parts h_ok h_pre hG hb
  have h_nf : s_prep.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl
  obtain ⟨h_ct, h_rl⟩ := h_nl.completedTail
  cases h_op : s_prep.indents.any fun e => e.column == (s_prep.col : Int) with
  | true => rfl
  | false =>
    exfalso
    by_cases h_ska : s_prep.simpleKeyAllowed = true
    · exact L4YAML.Proofs.StreamAccum.bareDocument_refutes_landing h_bare h_pre
        (L4YAML.Proofs.StreamAccum.notBoundary_of_col0 h_c.not_boundary) h_nf h_ska h_base h_op h_ct
    have h_lrt := L4YAML.Proofs.StreamAccum.preprocess_lastRealTokenVal_of_indents_eq
      (L4YAML.Proofs.StreamAccum.preprocess_indents_eq_of_no_open_level h_pre
        (L4YAML.Proofs.StreamAccum.notBoundary_of_col0 h_c.not_boundary) h_base h_op) h_ct.1 h_pre
    obtain ⟨t, h_t, h_comp⟩ := h_ct.2
    have hz : sp.col ≠ 0 := fun hz => h_ska (L4YAML.Proofs.StreamAccum.preprocess_simpleKeyAllowed_mono
      (h_ls (by rw [← h_corr.col_eq]; exact hz)) h_pre)
    obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk, -⟩ :=
      L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol sc sp s_prep c h_corr h_pre
    rcases h_disj with ⟨-, -, -, h_save⟩ | ⟨rfl, -⟩
    · exact h_ska (h_save hz h_nf).2.2.1
    · have h_eq : sp_p = sp_ws := by
        cases h_pk with
        | inl h => exact h
        | inr h => rw [L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre] at h; cases h
      subst h_eq
      obtain ⟨h_nw, h_colon⟩ := L4YAML.Proofs.LineOpenGuard.dispatchContent_ok_charFacts h_c.2.2
      obtain rfl : c = ':' := h_colon
        (((nodeRest_of_prefix path h0 h_nl h_corr).resolve_left hz).across_whites h_ws
          (L4YAML.Proofs.LineOpenGuard.head_of_peek h_corr_p
            (L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre)) h_nw)
      have h_ska' : s_prep.simpleKeyAllowed = false := by simpa using h_ska
      unfold scanNextToken_checkAdjacentValue at h_adj
      have h1 : (adOf s_prep).inFlow = false := by unfold adOf; split <;> exact h_nf
      have h2 : (adOf s_prep).simpleKeyAllowed = false := by unfold adOf; split <;> exact h_ska'
      have h3 : lastRealTokenVal? (adOf s_prep).tokens = some t := by
        unfold adOf; split <;> exact h_lrt.trans h_t
      rw [h1, h2, h3] at h_adj
      simp [h_comp] at h_adj

/-- The same at a base step. -/
lemma level_of_nodeLast_content {input : String} {sc s_prep s' : ScannerState} {c : Char}
    (B : BaseStep input sc s')
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) (hG : BlockGate s_prep c)
    (hb : scanNextToken_dispatchBlockIndicators (adOf s_prep) c = .ok none)
    (h_c : ContentStep s_prep s' c) (h_nl : NodeLast sc) :
    (s_prep.indents.any fun e => e.column == (s_prep.col : Int)) = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h_ls⟩ := id B.2.2.2.2.1
  exact level_of_nodeLast_step B.2.2.1 B.2.1 B.1 h_ls h_pre hG hb h_c h_nl

/-- **`SideContentNode` PAID** (item 814): no content step behind a node's last token is
`ContentOwed`.  Its landing is on an open level's column, so it is not right of the top level, and
at or left of it no side of `ContentStayResidue` holds. -/
lemma sideContentNode (input : String) : SideContentNode input := by
  intro sc s' s_prep c B _ h_pre hG hb h_c h_nl hO
  obtain ⟨_, _, sp, _, _, _, _, _, h_corr, _, h_e, h_base, h_mono, _⟩ := id B.2.2.2.2.1
  have h_lv := level_of_nodeLast_content B h_pre hG hb h_c h_nl
  obtain ⟨h_ct, h_rl⟩ := h_nl.completedTail
  obtain ⟨i, hi, h_col⟩ := Array.any_eq_true.mp h_lv
  have h_col' : s_prep.indents[i].column = (s_prep.col : Int) := by simpa using h_col
  rcases hO with ⟨h_right, -, -, -⟩ | ⟨-, h_dir | ⟨h_nr, -⟩ | h_no⟩
  · have := (L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono).le_currentIndent _
      (Array.getElem_mem hi)
    omega
  · have h_nil := levelsOf_eq_nil_iff.mp (h_e h_dir)
    have h_sz : sc.indents.size ≤ 1 := by
      have := congrArg List.length h_nil
      simp only [List.length_drop, Array.length_toList, List.length_nil] at this
      omega
    obtain ⟨-, h_ind⟩ := L4YAML.Proofs.StreamAccum.preprocess_lastRealTokenVal_of_indents_le_one h_sz
      h_ct.1 h_pre
    have h_b := h_base
    unfold L4YAML.Proofs.IndentStackBase.SentinelBase at h_b
    have hi0 : i = 0 := by rw [h_ind] at hi; omega
    subst hi0
    have h_s : s_prep.indents[0]? = some { column := -1, isSequence := false } := by rw [h_ind]; exact h_b
    rw [Array.getElem?_eq_getElem hi] at h_s
    rw [Option.some.inj h_s] at h_col'
    have h_neg : (-1 : Int) = (s_prep.col : Int) := h_col'
    omega
  · exact h_nr (preprocess_realPrev h_rl.prev h_pre)
  · rw [h_lv] at h_no; cases h_no

/-- A stack holding the sentinel alone has no level at a column. -/
lemma sentinel_no_level {s : ScannerState} (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase s)
    (hsz : s.indents.size ≤ 1) (n : Nat) :
    (s.indents.any fun e => e.column == (n : Int)) = false := by
  cases h : s.indents.any fun e => e.column == (n : Int) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨i, hi, hc⟩ := Array.any_eq_true.mp h
    have hc' : s.indents[i].column = (n : Int) := by simpa using hc
    have hi0 : i = 0 := by omega
    subst hi0
    have hb := h_base
    unfold L4YAML.Proofs.IndentStackBase.SentinelBase at hb
    rw [Array.getElem?_eq_getElem hi] at hb
    rw [Option.some.inj hb] at hc'
    have h_neg : (-1 : Int) = (n : Int) := hc'
    omega

/-- The top entry's levels head the state's. -/
lemma levelsOf_top {s : ScannerState} {e : IndentEntry} (hsz : 1 < s.indents.size)
    (hb : s.indents.back? = some e) : ∃ ks, levelsOf s = frameOf s.tokens e ++ ks := by
  have hne : s.indents.toList.drop 1 ≠ [] := fun h => by
    have := congrArg List.length h
    simp only [List.length_drop, Array.length_toList, List.length_nil] at this
    omega
  have hlast : (s.indents.toList.drop 1).getLast hne = e := by
    have h2 : s.indents.back? = some ((s.indents.toList.drop 1).getLast hne) := by
      rw [Array.back?_eq_getElem?, ← Array.getElem?_toList, List.getLast_eq_getElem]
      simp only [List.getElem_drop, List.length_drop, Array.length_toList]
      rw [List.getElem?_eq_getElem (by simp; omega)]
      congr 2; omega
    rw [hb] at h2
    exact (Option.some.inj h2).symm
  have hl : levelsOf s = frameOf s.tokens ((s.indents.toList.drop 1).getLast hne) ++
      (s.indents.toList.drop 1).dropLast.reverse.flatMap (frameOf s.tokens) := by
    unfold levelsOf
    conv => lhs; rw [← List.dropLast_concat_getLast hne]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.flatMap_cons]
  rw [hlast] at hl
  exact ⟨_, hl⟩

/-- A base step off the structural dispatch passed §9.2's bare-document check at its landing. -/
lemma block_step_bare {sc s_prep s' : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s'))
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hS : scanNextToken_dispatchStructural s_prep c = .ok none) :
    scanNextToken_checkBareDocument s_prep = .ok () := by
  unfold scanNextToken at h_ok
  simp only [bind, Except.bind, pure, Except.pure] at h_ok
  rw [h_pre] at h_ok
  simp only at h_ok
  split at h_ok
  · simp at h_ok
  split at h_ok
  · simp at h_ok
  rw [hS] at h_ok
  simp only at h_ok
  split at h_ok
  · simp at h_ok
  split at h_ok
  · simp at h_ok
  rename_i u h_bare
  cases u
  exact h_bare

/-- **Behind the step that left a node's last token the indent check is armed, or the cursor is off
its line's start** (item 816): the block scalar's body ended past a break; every other node ends
inside its line. -/
lemma nodeArmed_of_step {p sc : ScannerState} {sp_p : SurfPos}
    (h_ok : scanNextToken p = .ok (some sc)) (hcp : ScannerSurfCorr p sp_p)
    (h0 : sc.flowLevel = 0) (h_nl : NodeLast sc) :
    sc.needIndentCheck = true ∨ 0 < sc.col := by
  obtain ⟨q, c, hq, hk⟩ := step_kind h_ok
  have hfl : q.flowLevel = p.flowLevel :=
    L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hq
  rcases hk with ⟨rfl, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · right
    obtain ⟨sp_q, hcq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr p sp_p hcp q '%' hq
    have hpk := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hq
    obtain ⟨sp', hcs⟩ := L4YAML.Proofs.StructureCoupling.scanDirective_corr q sp_q hcq
      (by rw [hpk]; decide) sc hd
    have hin : sc.input = q.input := by
      rw [scanNextToken_input hcp h_ok, L4YAML.Proofs.TabIndentBridge.preprocess_input hq]
    have hlt : q.offset < q.inputEnd := by
      unfold ScannerState.peek? at hpk
      split at hpk
      · assumption
      · cases hpk
    have hoff := L4YAML.Proofs.ScannerCorrectness.scanDirective_offset_lt q sc hlt hd
    have hline := (L4YAML.Proofs.StaleCursorFloor.scanDirective_line_ind hpk hd).1
    have hh : sp_q.chars.head? ≠ some '\uFEFF' := by
      rw [← peek_eq_head_of_corr hcq, hpk]; decide
    exact col_pos_of_corr hcq hcs hin hoff hline hh
  · rcases hm with ⟨-, rfl⟩ | ⟨-, hd⟩
    · exact absurd h_nl (not_nodeLast_docStart _)
    · exfalso
      obtain ⟨t, ht, h⟩ := h_nl
      obtain ⟨ends, de, htk, -, hde⟩ :=
        L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens q sc hd
      have : t = de := by
        have h2 : sc.tokens.toList.getLast? = some de := by rw [htk]; simp
        have h3 : sc.tokens.back? = sc.tokens.toList.getLast? := by
          simp [Array.back?, List.getLast?_eq_getElem?]
        rw [h3, h2] at ht; exact (Option.some.inj ht).symm
      subst this
      rw [hde] at h
      rcases h with h | h | h <;> cases h
  · by_cases hpl : p.flowLevel = 0
    · have := flow_dispatch_open hf (by rw [adOf_flowLevel, hfl]; exact hpl)
      omega
    · right
      have := close_step_col h_ok (by omega) h0
      omega
  · exact absurd h_nl (TPendingNode.not_nodeLast_dispatchBlock hi.2)
  · have hfc := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
    exact L4YAML.Proofs.LineOpenGuard.dispatchContent_nic_or_col_any
      (by unfold ScannerState.inFlow; rw [← hfc, h0]; rfl)
      (by rw [adOf_peek]; exact L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hq)
      hc.2.1 hc.2.2

/-- The same along a scan prefix. -/
lemma nodeArmed_of_prefix {input : String} {sc : ScannerState}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0) (h_nl : NodeLast sc) :
    sc.needIndentCheck = true ∨ 0 < sc.col := by
  cases path with
  | seed =>
    exfalso
    obtain ⟨t, ht, hv⟩ := h_nl
    unfold scanSeed at ht
    split at ht
    · simp only [ScannerState.consumeBOM, ScannerState.advance] at ht
      repeat' split at ht
      all_goals
        simp [ScannerState.emit, ScannerState.mk'] at ht
        subst ht
        rcases hv with hv | hv | hv <;> cases hv
    · simp [ScannerState.emit, ScannerState.mk'] at ht
      subst ht
      rcases hv with hv | hv | hv <;> cases hv
  | step hp h =>
    obtain ⟨sp_p, hcp⟩ := corr_of_prefix hp
    exact nodeArmed_of_step h hcp h0 h_nl

/-- **A landing behind a node's last token, off its line, is the top level's** (items 816, 818): the
key flag is up and the key saved at the landing, §9.2's check puts the landing on an open level, and
the unwind ran (the indent check armed at a line's start, `nodeArmed_of_prefix`; the crossed break's
floor otherwise). -/
lemma topLanding_of_nodeLast {input : String} {sc s_prep s' : ScannerState} {c : Char}
    (B : BaseStep input sc s')
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hS : scanNextToken_dispatchStructural s_prep c = .ok none) (h_nl : NodeLast sc)
    (R : ¬ ∃ sp_scan sp_prep, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_prep ∧
      GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0) :
    (s_prep.col : Int) = s_prep.currentIndent ∧ s_prep.simpleKey.possible = true ∧
      s_prep.simpleKey.pos.col = s_prep.col ∧
      ∃ e, 1 < s_prep.indents.size ∧ s_prep.indents.back? = some e ∧ e.column = (s_prep.col : Int) := by
  obtain ⟨_, _, sp, _, _, _, _, _, h_corr, _, _, h_base, h_mono, h_ls⟩ := id B.2.2.2.2.1
  have h_bare := block_step_bare B.1 h_pre hS
  have h_nf : s_prep.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, B.2.1]; rfl
  obtain ⟨h_ct, h_rl⟩ := h_nl.completedTail
  have h_base' := L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base
  have h_mono' := L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono
  have h_land : s_prep.simpleKeyAllowed = true ∧
      (s_prep.currentIndent ≤ (s_prep.col : Int) ∨ s_prep.indents.size ≤ 1) ∧
      s_prep.simpleKey.possible = true ∧ s_prep.simpleKey.pos.col = s_prep.col := by
    by_cases hz : sp.col = 0
    · have hcol0 : sc.col = 0 := by rw [← h_corr.col_eq]; exact hz
      refine ⟨L4YAML.Proofs.StreamAccum.preprocess_simpleKeyAllowed_mono (h_ls hcol0) h_pre, ?_,
        L4YAML.Proofs.StreamAccum.preprocess_saved_key_col (h_ls hcol0) h_nf h_pre⟩
      have h_nic : sc.needIndentCheck = true :=
        (nodeArmed_of_prefix B.2.2.1 B.2.1 h_nl).resolve_right (by omega)
      obtain ⟨s_u, s_skip, hsk, -, -⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h_pre
      exact L4YAML.Proofs.IndentStackCover.preprocess_top_le_col_of_armed hsk
        (by
          unfold ScannerState.inFlow
          rw [L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_flowLevel sc s_skip hsk, B.2.1]; rfl)
        (L4YAML.Scanner.skipToContent_needIndentCheck_mono hsk h_nic) h_pre
    · obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk, -⟩ :=
        L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol sc sp s_prep c h_corr h_pre
      rcases h_disj with ⟨-, -, -, h_save⟩ | ⟨rfl, -⟩
      · exact ⟨(h_save hz h_nf).2.2.1, (h_save hz h_nf).2.2.2, (h_save hz h_nf).1, (h_save hz h_nf).2.1⟩
      · exfalso
        have h_eq : sp_p = sp_ws := by
          cases h_pk with
          | inl h => exact h
          | inr h => rw [L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre] at h; cases h
        subst h_eq
        exact R ⟨_, _, h_corr, h_corr_p, h_ws, hz⟩
  have h_lv : (s_prep.indents.any fun e => e.column == (s_prep.col : Int)) = true := by
    cases h_op : s_prep.indents.any fun e => e.column == (s_prep.col : Int) with
    | true => rfl
    | false =>
      exact (L4YAML.Proofs.StreamAccum.bareDocument_refutes_landing h_bare h_pre
        (L4YAML.Proofs.StreamAccum.notBoundary_of_col0 (structural_none_boundary hS)) h_nf h_land.1 h_base
        h_op h_ct).elim
  have hsz : 1 < s_prep.indents.size := by
    rcases Nat.lt_or_ge 1 s_prep.indents.size with h | h
    · exact h
    · rw [sentinel_no_level h_base' h] at h_lv; cases h_lv
  have h_le : s_prep.currentIndent ≤ (s_prep.col : Int) := h_land.2.1.elim id (fun h => by omega)
  obtain ⟨i, hi, hcol⟩ := Array.any_eq_true.mp h_lv
  have hcol' : s_prep.indents[i].column = (s_prep.col : Int) := by simpa using hcol
  have h_ge := h_mono'.le_currentIndent _ (Array.getElem_mem hi)
  have h_eq : (s_prep.col : Int) = s_prep.currentIndent := by omega
  obtain ⟨e, hb⟩ : ∃ e, s_prep.indents.back? = some e := by
    cases hb : s_prep.indents.back? with
    | some e => exact ⟨e, rfl⟩
    | none => simp [Array.back?] at hb; omega
  have he_col : e.column = (s_prep.col : Int) := by
    have h := h_eq
    unfold ScannerState.currentIndent at h
    rw [hb] at h
    exact h.symm
  exact ⟨h_eq, h_land.2.2.1, h_land.2.2.2, e, hsz, hb, he_col⟩

/-- **The `-` / `?` behind a node's last token stays at the top level** (item 816).  On the node's
line the indicator is refused (`LineNodeStop.no_indicator_across_whites`); across a break the
unwind ran and §9.2's check put the landing on an open level, so it is the top one; a `-` at a
mapping entry finds the sequence at its key's column open (`blockEntry_landing_openSeq`), and a `?`
stands on no sequence entry (`seqTop_refuted_at_question`). -/
lemma stayTop_of_nodeLast_indicator {input : String} {sc s_prep s' : ScannerState} {c : Char}
    (B : BaseStep input sc s')
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) (hG : BlockGate s_prep c)
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?') (h_nl : NodeLast sc) :
    (s_prep.col : Int) = s_prep.currentIndent ∧
      (¬ ∃ sp_scan sp_prep, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_prep ∧
        GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0) ∧
      ∃ ks, StayTop s_prep c ks ∧ (c = '-' → levelsOf s_prep = ⟨s_prep.col, true, false⟩ :: ks) := by
  obtain ⟨_, _, sp, _, _, _, _, _, h_corr, _, _, _, _, _⟩ := id B.2.2.2.2.1
  have h_nf : s_prep.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, B.2.1]; rfl
  obtain ⟨h_ct, h_rl⟩ := h_nl.completedTail
  have R : ¬ ∃ sp_scan sp_prep, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_prep ∧
      GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0 := by
    rintro ⟨sp_scan, sp_prep, h1, h2, hws, hne⟩
    exact L4YAML.Proofs.LineOpenGuard.LineNodeStop.no_indicator_across_whites
      ((nodeRest_of_prefix B.2.2.1 B.2.1 h_nl h1).resolve_left hne) hws
      (L4YAML.Proofs.LineOpenGuard.head_of_peek h2
        (L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre)) hc
  obtain ⟨h_eq, -, -, e, hsz, hb, he_col⟩ := topLanding_of_nodeLast B h_pre hG.1 h_nl R
  obtain ⟨ks, hks⟩ := levelsOf_top hsz hb
  have h_nfa : (adOf s_prep).inFlow = false := by unfold adOf; split <;> exact h_nf
  refine ⟨h_eq, R, ?_⟩
  cases he : e.isSequence with
  | true =>
    have hf : frameOf s_prep.tokens e = [⟨s_prep.col, true, false⟩] := by
      rw [frameOf_seq _ he]; simp [FrameLevel.ofEntry, he, he_col]
    rw [hf] at hks
    rcases hc with rfl | rfl
    · exact ⟨ks, .inl (by simpa using hks), fun _ => by simpa using hks⟩
    · exfalso
      have h_as := L4YAML.Proofs.StreamAccum.seqTop_refuted_at_question h_c.2 h_nfa
      rw [L4YAML.Proofs.StreamAccum.atSequenceIndent_disp] at h_as
      unfold atSequenceIndent at h_as
      rw [hb] at h_as
      simp [he, he_col] at h_as
  | false =>
    rcases hc with rfl | rfl
    · have hmap : atMappingIndent (adOf s_prep) = true := by
        unfold adOf; split <;> simp [atMappingIndent, hb, he, he_col]
      have hopen := (L4YAML.Proofs.StreamAccum.blockEntry_landing_openSeq h_pre h_ct h_nf h_c.2).resolve_left
        (by rw [hmap]; simp)
      have ht : (adOf s_prep).tokens = s_prep.tokens := by unfold adOf; split <;> rfl
      have hc' : (adOf s_prep).col = s_prep.col := by unfold adOf; split <;> rfl
      have hopen' : sameIndentSequenceOpen (adOf s_prep).tokens ((adOf s_prep).col : Int) = true := hopen
      rw [ht, hc'] at hopen'
      have hf : frameOf s_prep.tokens e = [FrameLevel.seq s_prep.col, FrameLevel.map s_prep.col] := by
        unfold frameOf; simp [he, hopen', FrameLevel.ofEntry, he_col]
      rw [hf] at hks
      exact ⟨FrameLevel.map s_prep.col :: ks, .inl (by simpa using hks), fun _ => by simpa using hks⟩
    · rcases frameOf_cases s_prep.tokens e with hf | hf
      · rw [hf] at hks
        exact ⟨ks, .inr ⟨rfl, by simpa [FrameLevel.ofEntry, he, he_col] using hks⟩,
          fun h => absurd h (by decide)⟩
      · rw [hf] at hks
        exact ⟨ks, .inl (by simpa [FrameLevel.ofEntry, he, he_col] using hks),
          fun h => absurd h (by decide)⟩

/-- **`SideIndicatorNode` PAID** (item 816): no `-` / `?` behind a node's last token is
`IndicatorOwed`.  It stays at the top level, off the node's line. -/
lemma sideIndicatorNode (input : String) : SideIndicatorNode input := by
  intro sc s' s_prep c B _ h_pre hG h_c hc h_nl hO
  obtain ⟨h_eq, R, ks, hst, hdash⟩ := stayTop_of_nodeLast_indicator B h_pre hG h_c hc h_nl
  rcases hO with ⟨h_right, -⟩ | ⟨-, ⟨hn, -⟩ | ⟨-, hr⟩ | ⟨⟨rfl, -, ks', hm⟩, -⟩⟩
  · omega
  · exact hn ⟨ks, hst⟩
  · exact R hr
  · rw [hdash rfl] at hm
    simp at hm

/-- **`SideColonNodeBreak` PAID** (item 818): the `:` behind a node's last token, off the node's
line, is owed nothing.  It lands at the top level's column with its key saved there
(`topLanding_of_nodeLast`), and §8.2.1's check leaves that level a mapping's
(`seqTop_refuted_at_indicator_le`). -/
lemma sideColonNodeBreak (input : String) : SideColonNodeBreak input := by
  intro sc s' s_prep B _ h_pre hG h_c h_nl hR hO
  obtain ⟨h_eq, h_poss, h_key, e, hsz, hb, he_col⟩ := topLanding_of_nodeLast B h_pre hG.1 h_nl hR
  have h_nf : s_prep.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, B.2.1]; rfl
  have h_as := L4YAML.Proofs.StreamAccum.seqTop_refuted_at_indicator_le (.inl rfl)
    (by omega : (s_prep.col : Int) ≤ s_prep.currentIndent) h_nf h_key h_poss h_c.2
  have he : e.isSequence = false := by
    unfold atSequenceIndent at h_as
    rw [hb] at h_as
    simpa [he_col] using h_as
  obtain ⟨ks, hks⟩ := levelsOf_top hsz hb
  rcases hO with ⟨-, hr | hn⟩ | ⟨h_right, -⟩
  · exact hR hr
  · apply hn
    rcases frameOf_cases s_prep.tokens e with hf | hf
    · rw [hf] at hks
      exact ⟨ks, .inr (by simpa [FrameLevel.ofEntry, he, he_col] using hks)⟩
    · rw [hf] at hks
      exact ⟨ks, .inl (by simpa [FrameLevel.ofEntry, he, he_col] using hks)⟩
  · omega

/-- **`SideColonKeySide` PAID** (item 820): at no `:` step is the key's state on the wrong side of
the key's column. -/
lemma sideColonKeySide (input : String) : SideColonKeySide input := by
  intro sc s' s_prep B _ h_pre _ _ ⟨h_right, hO⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h_base, h_mono, _⟩ := id B.2.2.2.2.1
  rcases hO with ⟨hk, h_off, hn⟩ | ⟨hk, h_off, hn⟩
  · exact hn ((colon_keyCol h_base h_mono h_pre h_right h_off).1 hk)
  · exact hn ((colon_keyCol h_base h_mono h_pre h_right h_off).2 hk)

/-- **`SideColonExplicit` PAID** (item 822): at no `:` step right of the top level is a `?` pending
on another line with no key for the `:` to read; the scanner refuses that `:`. -/
lemma sideColonExplicit (input : String) : SideColonExplicit input := by
  intro sc s' s_prep B _ h_pre _ h_c ⟨h_right, l, hek, hl, hk⟩
  have h_nf : s_prep.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, B.2.1]; rfl
  have h_c' := h_c.2
  by_cases had : s_prep.allowDirectives = true
  · simp only [had, ↓reduceIte] at h_c'
    exact colon_explicit_refused h_c' h_nf h_right hek hl hk
  · simp only [had, Bool.false_eq_true, ↓reduceIte] at h_c'
    exact colon_explicit_refused h_c' h_nf h_right hek hl hk

/-- **`SideColonLine` PAID** (item 827): at no `:` step right of the top level is the `:` first on
its line with its key saved elsewhere. -/
lemma sideColonLine (input : String) : SideColonLine input := by
  intro sc s' s_prep B _ h_pre _ _ ⟨_, h_off, h_l⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h_ls⟩ := B.2.2.2.2.1
  have h_nf : s_prep.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, B.2.1]; rfl
  exact h_off (lineStart_fresh h_ls h_nf h_pre h_l)

/-! ### `implicitValueLine` through a flow collection, and the key's open by its landing (item 803) -/

lemma pushMappingIndent_ivl (s : ScannerState) (col : Int) :
    (pushMappingIndent s col).implicitValueLine = s.implicitValueLine := by
  unfold pushMappingIndent; split <;> rfl

lemma scanValueClearKey_ivl (s : ScannerState) :
    (scanValueClearKey s).implicitValueLine = s.implicitValueLine := by
  unfold scanValueClearKey
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

lemma scanValuePrepare_ivl (s : ScannerState) :
    (scanValuePrepare s).implicitValueLine = s.implicitValueLine := by
  unfold scanValuePrepare
  split
  · split
    · split <;> rfl
    · rfl
  · split
    · rfl
    · split
      · exact pushMappingIndent_ivl _ _
      · rfl

lemma scanKey_ivl {s s' : ScannerState} (h : scanKey s = .ok s') :
    s'.implicitValueLine = s.implicitValueLine := by
  unfold scanKey at h
  simp only [bind, Except.bind] at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
    first
      | (subst h
         simp only [L4YAML.Proofs.ScannerCorrectness.advance_preserves_implicitValueLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_implicitValueLine,
           pushMappingIndent_ivl])
      | (injection h with h
         subst h
         simp only [L4YAML.Proofs.ScannerCorrectness.advance_preserves_implicitValueLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_implicitValueLine,
           pushMappingIndent_ivl])
      | (exfalso; simp_all; done)

lemma scanValue_ivl_flow {s s' : ScannerState} (h : scanValue s = .ok s') (hf : s.inFlow = true) :
    s'.implicitValueLine = s.implicitValueLine := by
  unfold scanValue at h
  simp only [bind, Except.bind] at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
    first
      | (subst h
         simp only [hf, Bool.true_or, ite_true, L4YAML.Proofs.ScannerCorrectness.advance_preserves_implicitValueLine,
           L4YAML.Proofs.ScannerCorrectness.emit_preserves_implicitValueLine, scanValuePrepare_ivl, scanValueClearKey_ivl])
      | (injection h with h
         subst h
         simp only [hf, Bool.true_or, ite_true, L4YAML.Proofs.ScannerCorrectness.advance_preserves_implicitValueLine,
           L4YAML.Proofs.ScannerCorrectness.emit_preserves_implicitValueLine, scanValuePrepare_ivl, scanValueClearKey_ivl])
      | (exfalso; simp_all; done)

lemma dispatchBlock_ivl_flow {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) (hf : s.inFlow = true) :
    s'.implicitValueLine = s.implicitValueLine := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · rename_i hc; simp [hf] at hc
  · split at h
    · split at h
      · simp at h
      · rename_i s_k h_k
        injection Except.ok.inj h with h
        subst h
        exact scanKey_ivl h_k
    · split at h
      · split at h
        · simp at h
        · rename_i s_v h_v
          injection Except.ok.inj h with h
          subst h
          exact scanValue_ivl_flow h_v hf
      · exact absurd (Except.ok.inj h) nofun

lemma scanFlowEntry_ivl {s s' : ScannerState} (h : scanFlowEntry s = .ok s') :
    s'.implicitValueLine = s.implicitValueLine := by
  unfold scanFlowEntry at h
  simp only [bind, Except.bind] at h
  split at h <;> (try split at h) <;>
    first
      | (subst h
         simp only [L4YAML.Proofs.ScannerCorrectness.advance_preserves_implicitValueLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_implicitValueLine])
      | (injection h with h
         subst h
         simp only [L4YAML.Proofs.ScannerCorrectness.advance_preserves_implicitValueLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_implicitValueLine])
      | (exfalso; simp_all; done)

/-- The flow-indicator dispatch never writes `implicitValueLine`. -/
lemma dispatchFlow_ivl {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) :
    s'.implicitValueLine = s.implicitValueLine := by
  unfold scanNextToken_dispatchFlowIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · repeat' split at h
    all_goals first
      | cases h
      | (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h)
      | skip
    · unfold scanFlowSequenceStart
      simp only [L4YAML.Proofs.ScannerCorrectness.advance_preserves_implicitValueLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_implicitValueLine]
    · unfold scanFlowSequenceEnd
      simp only [L4YAML.Proofs.ScannerCorrectness.advance_preserves_implicitValueLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_implicitValueLine]
    · unfold scanFlowMappingStart
      simp only [L4YAML.Proofs.ScannerCorrectness.advance_preserves_implicitValueLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_implicitValueLine]
    · unfold scanFlowMappingEnd
      simp only [L4YAML.Proofs.ScannerCorrectness.advance_preserves_implicitValueLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_implicitValueLine]
    · rename_i hfe
      exact scanFlowEntry_ivl hfe

/-- **A step inside a flow collection keeps `implicitValueLine`** (item 803): no structural step
there (`dispatchStructural_inFlow_no_success`), a flow `:` leaves the field, and no other arm writes it. -/
lemma flow_step_ivl {sc s' : ScannerState} (h_ok : scanNextToken sc = .ok (some s'))
    (h1 : 1 ≤ sc.flowLevel) (h_ad : sc.allowDirectives = false) :
    s'.allowDirectives = false ∧ s'.implicitValueLine = sc.implicitValueLine := by
  have hin : sc.inFlow = true :=
    L4YAML.Proofs.StreamAccum.inFlow_of_flowLevel_eq (by omega : sc.flowLevel = (sc.flowLevel - 1) + 1)
  obtain ⟨sp, c, h_pre, -, h_d⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h_ok
  have hfl : sp.flowLevel = sc.flowLevel :=
    L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel sc sp c h_pre
  have hinp : sp.inFlow = true := by unfold ScannerState.inFlow at hin ⊢; rw [hfl]; exact hin
  have hadp : sp.allowDirectives = false := by
    rw [L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives sc sp c h_pre]
    exact h_ad
  have hiv : sp.implicitValueLine = sc.implicitValueLine :=
    L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine _ _ _ h_pre
  rcases h_d with h_d | ⟨sa, hsa, h_d⟩
  · exact absurd h_d (L4YAML.Proofs.ScannerAllowDirectives.dispatchStructural_inFlow_no_success
      sp s' c hinp hadp)
  have h3 : sa.inFlow = true ∧ sa.allowDirectives = false ∧ sa.implicitValueLine = sc.implicitValueLine := by
    rcases hsa with rfl | rfl
    · exact ⟨hinp, hadp, hiv⟩
    · exact ⟨hinp, rfl, hiv⟩
  obtain ⟨hina, hada, hiva⟩ := h3
  rcases h_d with h_d | h_d | h_d
  · exact ⟨(L4YAML.Proofs.ScannerAllowDirectives.dispatchFlowIndicators_preserves_allowDirectives h_d).trans hada,
      (dispatchFlow_ivl h_d).trans hiva⟩
  · exact ⟨(L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h_d).trans hada,
      (dispatchBlock_ivl_flow h_d hina).trans hiva⟩
  · exact ⟨(L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ h_d).trans hada,
      (L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_implicitValueLine _ _ _ h_d).trans hiva⟩

/-- The scanner bundle on the scan's path. -/
lemma bundle_of_prefix {input : String} {sc : ScannerState} (path : ScanPrefix input sc) :
    ScanBundle sc := by
  induction path with
  | seed => exact (scanSeed_depth0 input).2.2.2
  | step _ h_ok ih => exact ih.step h_ok

/-! ### The slot gate along a scan (item 866) -/

/-- A node's last token is no property's. -/
lemma NodeLast.not_propLast {sc : ScannerState} (h : NodeLast sc) : ¬ PropLast sc := by
  rintro ⟨t, ht, hv⟩
  obtain ⟨t', ht', h'⟩ := h
  rw [ht] at ht'
  obtain rfl := Option.some.inj ht'
  rcases h' with h' | h' | h'
  · generalize t.val = v at hv h'
    cases v <;> simp_all [YamlToken.isNodeBody, YamlToken.isNodeProperty]
  · rw [h'] at hv; cases hv
  · rw [h'] at hv; cases hv

/-- A property's last token is the top real one. -/
lemma PropLast.top {sc : ScannerState} (h : PropLast sc)
    (h_real : L4YAML.Proofs.FlowAdjacency.LastTokenReal sc.tokens) :
    ∃ k, prevRealIdx? sc.tokens sc.tokens.size = some k ∧ sc.tokens[k]!.val.isNodeProperty = true := by
  obtain ⟨t, ht, hv⟩ := h
  refine ⟨_, L4YAML.Proofs.StreamAccum.lastTokenReal_prevRealIdx h_real, ?_⟩
  have hsz := h_real.1
  rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem (by omega)] at ht
  rw [getElem!_pos sc.tokens (sc.tokens.size - 1) (by omega), Option.some.inj ht]
  exact hv

/-- A block indicator's token offers the next node its slot. -/
lemma offerPred_dispatchBlock {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) :
    L4YAML.Proofs.StreamAccum.OfferPred s'.tokens := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · cases h
    · rename_i t hk
      obtain rfl : t = s' := by simpa using h
      exact L4YAML.Proofs.StreamAccum.scanBlockEntry_offerPred hk
  · split at h
    · split at h
      · cases h
      · rename_i t hk
        obtain rfl : t = s' := by simpa using h
        exact L4YAML.Proofs.StreamAccum.scanKey_offerPred hk
    · split at h
      · split at h
        · cases h
        · rename_i t hk
          obtain rfl : t = s' := by simpa using h
          exact L4YAML.Proofs.StreamAccum.scanValue_offerPred hk
      · cases h

/-- **What stands behind a state of a scan outside a flow collection, with no directive pending**
(item 866): no level open (the seed, a marker), an offer (an indicator), a node's last token with the
key flag up at a line's start (a flow close, a content step), or a property inside its line with the
indent check and the key flag down. -/
lemma park_kind_of_prefix {input : String} {p : ScannerState} (path : ScanPrefix input p)
    (h0 : p.flowLevel = 0) (h_dp : p.directivesPresent = false) :
    p.indents.size ≤ 1 ∨ L4YAML.Proofs.StreamAccum.OfferPred p.tokens ∨
      (NodeLast p ∧ (p.col = 0 → p.simpleKeyAllowed = true)) ∨
      (PropLast p ∧ 0 < p.col ∧ p.needIndentCheck = false ∧ p.simpleKeyAllowed = false) := by
  have hB := bundle_of_prefix path
  cases path with
  | seed =>
    left
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals simp [ScannerState.emit, ScannerState.mk']
    · simp [ScannerState.emit, ScannerState.mk']
  | @step p0 _ hp h_ok =>
    obtain ⟨q, c, hq, hk⟩ := step_kind h_ok
    have hfl : q.flowLevel = p0.flowLevel :=
      L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hq
    have hbq := L4YAML.Proofs.IndentStackBase.preprocess_base hq (base_of_prefix hp)
    have hpk := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hq
    rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at h_dp; cases h_dp
    · left
      refine L4YAML.Proofs.StreamAccum.size_le_one_of_currentIndent_neg hB.base hB.mono ?_
      rcases hm with ⟨-, rfl⟩ | ⟨-, hd⟩
      · exact L4YAML.Proofs.ColFloor.scanDocumentStart_currentIndent_neg hbq
      · exact L4YAML.Proofs.ColFloor.scanDocumentEnd_currentIndent_neg hd hbq
    · right; right; left
      have hpos : 0 < p0.flowLevel := by
        rcases Nat.eq_zero_or_pos p0.flowLevel with hz | hz
        · have := flow_dispatch_open hf (by rw [adOf_flowLevel, hfl]; exact hz)
          omega
        · exact hz
      refine ⟨nodeLast_of_flowClose hf (by rw [adOf_flowLevel, hfl]; exact hpos) h0, fun hz => ?_⟩
      have := close_step_col h_ok hpos h0
      omega
    · right; left
      exact offerPred_dispatchBlock hi.2
    · have hfc := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
      have hp0 : p0.flowLevel = 0 := by
        rw [← hfl, ← adOf_flowLevel q]; exact hfc.symm.trans h0
      by_cases hpr : c = '&' ∨ c = '!'
      · right; right; right
        have h_nfq : q.inFlow = false := by unfold ScannerState.inFlow; rw [hfl, hp0]; rfl
        obtain ⟨h_nic, h_ska⟩ := dispatchContent_prop_flags (by rw [adOf_peek]; exact hpk) hc.2.2 hpr
        have h_nic' : p.needIndentCheck = false := by
          rw [h_nic]
          have := L4YAML.Proofs.StreamAccum.preprocess_nic_false_of_noflow _ _ _ hq h_nfq
          split <;> exact this
        refine ⟨propLast_of_prop hc.2.2 hpr, ?_, h_nic', h_ska⟩
        rcases L4YAML.Proofs.LineOpenGuard.dispatchContent_nic_or_col_any
          (by unfold ScannerState.inFlow; rw [← hfc, h0]; rfl)
          (by rw [adOf_peek]; exact hpk) hc.2.1 hc.2.2 with h | h
        · rw [h_nic'] at h; cases h
        · exact h
      · right; right; left
        exact ⟨nodeLast_of_content hc.2.2 (fun h => hpr (.inl h)) (fun h => hpr (.inr h)),
          lineStart_of_content hp0 hq hc⟩

/-- **§9.2's silence at a state of a scan is its slot face** (item 866): outside a flow collection,
with no directive pending, a state the dangling check passes stands at the base stack or has an offer
in front of its property run.  Only a property's step is at stake; its landing's gate
(`SlotGateAt`) is paid by what stands behind its park (`park_kind_of_prefix`): the base stack, an
offer, a node (the landing is on an open level, `level_of_nodeLast_step`), or a property whose own
gate rides (`propsPark_dangling_of_prop`). -/
lemma slotGate_of_prefix {input : String} {sc : ScannerState} (path : ScanPrefix input sc) :
    sc.flowLevel = 0 → sc.directivesPresent = false → danglingNodePos? sc = none →
      sc.indents.size ≤ 1 ∨ L4YAML.Proofs.StreamAccum.SlotFace sc.tokens := by
  induction path with
  | seed =>
    intro _ _ _
    left
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals simp [ScannerState.emit, ScannerState.mk']
    · simp [ScannerState.emit, ScannerState.mk']
  | @step p sc hp h_ok ih =>
    intro h0 h_dp hnd
    by_cases hpl : ¬ PropLast sc
    · exact .inr (L4YAML.Proofs.StreamAccum.slotFace_of_nonprop_top
        (nonprop_top_of_not_propLast (lastReal_of_step h_ok h_dp) hpl))
    replace hpl : PropLast sc := Classical.byContradiction hpl
    obtain ⟨q, c, hq, hk⟩ := step_kind h_ok
    have hfl : q.flowLevel = p.flowLevel :=
      L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hq
    have hpk := L4YAML.Proofs.StreamAccum.preprocess_some_peek hq
    rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨hG, hb, hc⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at h_dp; cases h_dp
    · exfalso
      rcases hm with ⟨-, rfl⟩ | ⟨-, hd⟩
      · exact not_propLast_docStart q hpl
      · obtain ⟨ends, de, htk, -, hde⟩ :=
          L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens q sc hd
        obtain ⟨t, ht, hv⟩ := hpl
        have : sc.tokens = (q.tokens.toList ++ ends).toArray.push de := by
          apply Array.ext'
          simpa using htk
        rw [this, Array.back?_push] at ht
        obtain rfl := Option.some.inj ht
        rw [hde] at hv; cases hv
    · exfalso
      rcases Nat.eq_zero_or_pos p.flowLevel with hz | hz
      · have := flow_dispatch_open hf (by rw [adOf_flowLevel, hfl]; exact hz)
        omega
      · exact (nodeLast_of_flowClose hf (by rw [adOf_flowLevel, hfl]; exact hz) h0).not_propLast hpl
    · exact absurd hpl (TPendingNode.not_propLast_dispatchBlock hi.2)
    · by_cases hpr : ¬ (c = '&' ∨ c = '!')
      · exact absurd hpl
          (nodeLast_of_content hc.2.2 (fun h => hpr (.inl h)) (fun h => hpr (.inr h))).not_propLast
      replace hpr : c = '&' ∨ c = '!' := Classical.byContradiction hpr
      have hfc := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
      have hp0 : p.flowLevel = 0 := by
        rw [← hfl, ← adOf_flowLevel q]; exact hfc.symm.trans h0
      have hpd : p.directivesPresent = false := by
        rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hq]
        exact hc.1
      have h_nfp : p.inFlow = false := by unfold ScannerState.inFlow; rw [hp0]; rfl
      have h_nfq : q.inFlow = false := by unfold ScannerState.inFlow; rw [hfl, hp0]; rfl
      have h_base := base_of_prefix hp
      have h_nb : ¬ (q.col = 0 ∧ atDocumentBoundary q = true) := fun hb' => by
        rw [not_boundary_of_peek hpk (by rcases hpr with rfl | rfl <;> decide)
          (by rcases hpr with rfl | rfl <;> decide)] at hb'
        exact Bool.noConfusion hb'.2
      refine L4YAML.Proofs.StreamAccum.slotGateAt_spend ?_ hpr
        (by unfold ScannerState.inFlow; split <;> simp [hfl, hp0]) hc.2.2 hnd
      rcases park_kind_of_prefix hp hp0 hpd with hsz | h_off | ⟨h_nl, h_ls⟩ | ⟨h_pl, h_col, h_nic, h_ska⟩
      · exact L4YAML.Proofs.StreamAccum.slotGateAt_of_size (by
          rw [L4YAML.Proofs.StreamAccum.preprocess_indents_of_size_le_one hsz hq]; exact hsz)
      · exact L4YAML.Proofs.StreamAccum.slotGateAt_of_offerPred (h_nb := h_nb) h_off h_base hq
      · have h_real := h_nl.completedTail.1.1
        obtain ⟨i, hi, hip⟩ := preprocess_realPrev
          ⟨_, L4YAML.Proofs.StreamAccum.lastTokenReal_prevRealIdx h_real,
            nonprop_top_of_not_propLast h_real h_nl.not_propLast _
              (L4YAML.Proofs.StreamAccum.lastTokenReal_prevRealIdx h_real)⟩ hq
        exact L4YAML.Proofs.StreamAccum.slotGateAt_of_onStack
          (fun k hk => by rw [hi] at hk; obtain rfl := Option.some.inj hk; exact hip)
          (level_of_nodeLast_step hp hp0 h_ok h_ls hq hG hb hc h_nl)
      · obtain ⟨sp, h_corr⟩ := corr_of_prefix hp
        have h_prop := h_pl.top (lastReal_of_prefix hp hpd)
        have h_ndp := L4YAML.Proofs.StreamAccum.propsPark_dangling_of_prop h_corr hq h_nfp h_nfq
          (by rw [h_corr.col_eq]; exact h_col) h_nic h_ska (dangling_check_of_step h_ok hq) h_prop
          (by split <;> rfl) (by split <;> rfl) (by unfold ScannerState.inFlow; split <;> rfl)
          hpr hc.2.2 hnd
        exact L4YAML.Proofs.StreamAccum.slotGateAt_of_propsPark (h_nb := h_nb) (ih hp0 hpd) h_ndp
          h_prop h_base hq

/-- **`SideOpenRest` PAID** (item 866): the base open under its park's floor behind a property the
scanner does not read as dangling is a key only; the park's slot face is the scan's
(`slotGate_of_prefix`). -/
lemma sideOpenRest (input : String) : SideOpenRest input := by
  intro sc s' B h1 hf _ hO
  rcases hO.1 with ⟨_, _, _, _, _, _, hfin⟩ | ⟨s_prep, c, h_pre, hU⟩
  · exact hf hfin
  · exact hO.2 s_prep c h_pre (.inl (slotStand_of_underRun B h1 h_pre hU
      (slotGate_of_prefix B.2.2.1 B.2.1 (open_step_bracket B.1 B.2.1 h1).1)))

/-- **A key is live along a scan** (item 829): outside a flow collection a key is allowed or
possible; inside, the key under the base bracket is possible. -/
@[expose] def KeyLive (s : ScannerState) : Prop :=
  (s.flowLevel = 0 → s.simpleKeyAllowed = true ∨ s.simpleKey.possible = true) ∧
    (1 ≤ s.flowLevel → ∃ k, s.simpleKeyStack[0]? = some k ∧ k.possible = true)

/-- `KeyLive` rides every scanner step: at depth 0 a directive and a content step keep the possible
key (`content_live0`), a marker and a block indicator raise the flag; the base open stacks the
possible key, steps inside keep the stack's bottom, and the base close restores it. -/
lemma KeyLive.step {sc s' : ScannerState} (h_ok : scanNextToken sc = .ok (some s')) (b : ScanBundle sc)
    (h : KeyLive sc) : KeyLive s' := by
  have hz : sc.simpleKeyStack.size = sc.flowLevel := b.lkt.2.2
  have hz' : s'.simpleKeyStack.size = s'.flowLevel := (b.step h_ok).lkt.2.2
  obtain ⟨s_prep, c, h_pre, hk⟩ := scanNextToken_keyStack h_ok
  have hfl : s_prep.flowLevel = sc.flowLevel :=
    L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel sc s_prep c h_pre
  have h_pp : sc.flowLevel = 0 → s_prep.simpleKey.possible = true := fun h0 =>
    L4YAML.Proofs.StreamAccum.preprocess_possible_of_live0 (h.1 h0)
      (by unfold ScannerState.inFlow; rw [hfl, h0]; rfl) h_pre
  refine ⟨fun h0' => ?_, fun h1' => ?_⟩
  · by_cases h0 : sc.flowLevel = 0
    · obtain ⟨s_prep', c', h_pre', hs⟩ := step_kind h_ok
      obtain ⟨rfl, rfl⟩ : s_prep = s_prep' ∧ c = c' := by
        have e := h_pre.symm.trans h_pre'
        simpa using e
      have hfl0 : (adOf s_prep).flowLevel = 0 := by
        show (if s_prep.allowDirectives then _ else s_prep).flowLevel = 0
        split <;> exact hfl.trans h0
      have hnf : (adOf s_prep).inFlow = false := by unfold ScannerState.inFlow; rw [hfl0]; rfl
      rcases hs with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
      · exact .inr (by
          rw [L4YAML.Proofs.ScannerCorrectness.scanDirective_preserves_simpleKey _ _ hd]; exact h_pp h0)
      · rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
        · exact .inl (L4YAML.Proofs.LineOpenGuard.scanDocumentStart_simpleKeyAllowed _)
        · exact .inl (L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_simpleKeyAllowed hm)
      · have := flow_dispatch_open hf hfl0
        omega
      · rcases L4YAML.Proofs.StreamAccum.dispatchBlockIndicators_indicator_of_some hi.2 with rfl | rfl | rfl
        · exact .inl (L4YAML.Proofs.PreprocessIndentStable.dispatchBlockEntry_simpleKeyAllowed hi.2)
        · exact .inl (L4YAML.Proofs.PreprocessIndentStable.dispatchBlockKey_simpleKeyAllowed hi.2)
        · exact .inl (L4YAML.Proofs.PreprocessIndentStable.dispatchBlockValue_simpleKeyAllowed hi.2)
      · exact L4YAML.Proofs.StreamAccum.content_live0 (h.1 h0) h_pre hnf hc.2.2
    · obtain ⟨k, hk0, hkp⟩ := h.2 (by omega)
      rcases hk with e | ⟨e, e'⟩ | e
      · rw [e] at hz'; simp at hz'; omega
      · have h1 : sc.simpleKeyStack.size = 1 := by rw [e] at hz'; simp at hz'; omega
        refine .inr ?_
        rw [e', Array.back?_eq_getElem?, h1, hk0]; exact hkp
      · rw [e] at hz'; omega
  · by_cases h0 : sc.flowLevel = 0
    · have he : sc.simpleKeyStack = #[] := Array.eq_empty_of_size_eq_zero (hz.trans h0)
      rcases hk with e | ⟨e, -⟩ | e
      · exact ⟨_, by rw [e, he]; rfl, h_pp h0⟩
      · rw [e, he] at hz'; simp at hz'; omega
      · rw [e, he] at hz'; simp at hz'; omega
    · obtain ⟨k, hk0, hkp⟩ := h.2 (by omega)
      rcases hk with e | ⟨e, -⟩ | e
      · exact ⟨k, by rw [e, Array.getElem?_push_lt (by omega)]; exact (Array.getElem?_eq_getElem (by omega)).symm.trans hk0 |>.symm ▸ rfl, hkp⟩
      · refine ⟨k, ?_, hkp⟩
        rw [e] at hz' ⊢; simp at hz'
        rw [Array.getElem?_pop, ite_eq_left (by omega)]; exact hk0
      · exact ⟨k, by rw [e]; exact hk0, hkp⟩

lemma scanSeed_keyLive (input : String) : KeyLive (scanSeed input) := by
  have h_key : (scanSeed input).simpleKeyAllowed = true := by
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  exact ⟨fun _ => .inl h_key, fun h1 => by have := (scanSeed_depth0 input).1; omega⟩

/-- **`SideKeyStay` PAID** (item 831): a base step that is no content's and leaves the key flag down
is a `%` step (a marker and `-` / `?` / `:` raise the flag, an open leaves depth 0), and behind a
directive no `:` step is taken (`directivesPresent`), so `ColonKey` asks nothing. -/
lemma sideKeyStay (input : String) : SideKeyStay input := by
  intro sc s' B h0' hnc ha
  obtain ⟨s_prep, c, h_pre, hs⟩ := step_kind B.1
  have hfl0 : (adOf s_prep).flowLevel = 0 := by
    show (if s_prep.allowDirectives then _ else s_prep).flowLevel = 0
    split <;> exact (L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel sc s_prep c h_pre).trans B.2.1
  rcases hs with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · refine .inr fun p s'' hp hi => ?_
    have := L4YAML.Proofs.ScanStrictCoupling.preprocess_some_directivesPresent hp
    rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd, hi.1] at this
    cases this
  · rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
    · rw [L4YAML.Proofs.LineOpenGuard.scanDocumentStart_simpleKeyAllowed] at ha; cases ha
    · rw [L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_simpleKeyAllowed hm] at ha; cases ha
  · have := flow_dispatch_open hf hfl0
    omega
  · rcases L4YAML.Proofs.StreamAccum.dispatchBlockIndicators_indicator_of_some hi.2 with rfl | rfl | rfl
    · rw [L4YAML.Proofs.PreprocessIndentStable.dispatchBlockEntry_simpleKeyAllowed hi.2] at ha; cases ha
    · rw [L4YAML.Proofs.PreprocessIndentStable.dispatchBlockKey_simpleKeyAllowed hi.2] at ha; cases ha
    · rw [L4YAML.Proofs.PreprocessIndentStable.dispatchBlockValue_simpleKeyAllowed hi.2] at ha; cases ha
  · exact absurd hc (hnc _ _ h_pre)

/-- A scan prefix's key is live: the seed's flag is up, and every step keeps `KeyLive`. -/
lemma keyLive_of_prefix {input : String} {sc : ScannerState} (path : ScanPrefix input sc) :
    KeyLive sc := by
  induction path with
  | seed => exact scanSeed_keyLive input
  | step p h_ok ih => exact ih.step h_ok (bundle_of_prefix p)

/-- **`SideColonNoKey` PAID** (item 829): every block `:` step has a key possible
(`preprocess_possible_of_live0` off `KeyLive`). -/
lemma sideColonNoKey (input : String) : SideColonNoKey input := by
  intro sc s' s_prep B _ h_pre _ _ ⟨_, _, h_np⟩
  have h_nf : s_prep.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, B.2.1]; rfl
  have := L4YAML.Proofs.StreamAccum.preprocess_possible_of_live0
    ((keyLive_of_prefix B.2.2.1).1 B.2.1) h_nf h_pre
  rw [h_np] at this; cases this


lemma adOf_ivl (p : ScannerState) : (adOf p).implicitValueLine = p.implicitValueLine := by
  unfold adOf; split <;> rfl

lemma adOf_allowDirectives (p : ScannerState) : (adOf p).allowDirectives = false := by
  unfold adOf; split
  · rfl
  · rename_i h; simpa using h

/-- **The base open keeps `implicitValueLine` and has cleared `allowDirectives`** (item 803). -/
lemma open_step_ivl {sc s' p : ScannerState} {c : Char} (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (p, c))) :
    s'.allowDirectives = false ∧ s'.implicitValueLine = p.implicitValueLine := by
  obtain ⟨p', c', hp, hk⟩ := step_kind h_ok
  obtain ⟨rfl, rfl⟩ : p' = p ∧ c' = c := by
    have h := hp.symm.trans h_pre
    simpa using h
  have hfl : p'.flowLevel = sc.flowLevel :=
    L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hp
  have hfa : (adOf p').flowLevel = sc.flowLevel := by rw [adOf_flowLevel, hfl]
  rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · have := ScannerCorrectness.scanDirective_preserves_flowLevel _ _ hd; omega
  · rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
    · have := ScannerCorrectness.scanDocumentStart_preserves_flowLevel p'; omega
    · have := ScannerCorrectness.scanDocumentEnd_preserves_flowLevel _ _ hm; omega
  · exact ⟨(L4YAML.Proofs.ScannerAllowDirectives.dispatchFlowIndicators_preserves_allowDirectives hf).trans
      (adOf_allowDirectives _), (dispatchFlow_ivl hf).trans (adOf_ivl _)⟩
  · have := ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ hi.2
    unfold adOf at hfa; omega
  · have := ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
    unfold adOf at hfa; omega

/-- The base open keeps the landing's indentation stack (item 850). -/
lemma open_step_indents {sc s' p : ScannerState} {c : Char} (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (p, c))) : s'.indents = p.indents := by
  obtain ⟨p', c', hp, hk⟩ := step_kind h_ok
  obtain ⟨rfl, rfl⟩ : p' = p ∧ c' = c := by
    have h := hp.symm.trans h_pre
    simpa using h
  have hfl : p'.flowLevel = sc.flowLevel :=
    L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hp
  have hfa : (adOf p').flowLevel = sc.flowLevel := by rw [adOf_flowLevel, hfl]
  rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · have := ScannerCorrectness.scanDirective_preserves_flowLevel _ _ hd; omega
  · rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
    · have := ScannerCorrectness.scanDocumentStart_preserves_flowLevel p'; omega
    · have := ScannerCorrectness.scanDocumentEnd_preserves_flowLevel _ _ hm; omega
  · rw [L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents hf]
    unfold adOf; split <;> rfl
  · have := ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ hi.2
    unfold adOf at hfa; omega
  · have := ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
    unfold adOf at hfa; omega

/-- A step inside a flow collection keeps the indentation stack (item 850). -/
lemma flow_step_indents {sc s' : ScannerState} (h_ok : scanNextToken sc = .ok (some s'))
    (h1 : 1 ≤ sc.flowLevel) (h_ad : sc.allowDirectives = false) : s'.indents = sc.indents := by
  have hin : sc.inFlow = true :=
    L4YAML.Proofs.StreamAccum.inFlow_of_flowLevel_eq (by omega : sc.flowLevel = (sc.flowLevel - 1) + 1)
  obtain ⟨sp, c, h_pre, -, h_d⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h_ok
  have hfl : sp.flowLevel = sc.flowLevel :=
    L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel sc sp c h_pre
  have hinp : sp.inFlow = true := by unfold ScannerState.inFlow at hin ⊢; rw [hfl]; exact hin
  have hadp : sp.allowDirectives = false := by
    rw [L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives sc sp c h_pre]
    exact h_ad
  have hiv : sp.indents = sc.indents := L4YAML.Proofs.FlowIndentStable.preprocess_indents_of_inFlow hin h_pre
  rcases h_d with h_d | ⟨sa, hsa, h_d⟩
  · exact absurd h_d (L4YAML.Proofs.ScannerAllowDirectives.dispatchStructural_inFlow_no_success
      sp s' c hinp hadp)
  have h3 : sa.inFlow = true ∧ sa.indents = sc.indents := by
    rcases hsa with rfl | rfl
    · exact ⟨hinp, hiv⟩
    · exact ⟨hinp, hiv⟩
  obtain ⟨hina, hiva⟩ := h3
  rcases h_d with h_d | h_d | h_d
  · exact (L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents h_d).trans hiva
  · exact (L4YAML.Proofs.FlowIndentStable.dispatchBlockIndicators_preserves_indents hina h_d).trans hiva
  · exact (L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents h_d).trans hiva

/-- **What rides a key's open** (item 803): the bottom of the simple-key stack is the key the base
open was dispatched on, `allowDirectives` is down and `implicitValueLine` is the open's.  Off the
scan's path, no fold state. -/
lemma KeyOpenPathOn.base {P : ScannerState → Prop} {input : String} {sc : ScannerState}
    (h : KeyOpenPathOn P input sc) :
    ScanPrefix input sc ∧ 1 ≤ sc.flowLevel ∧ ∃ sc0 p c, sc0.flowLevel = 0 ∧
      scanNextToken_preprocess sc0 = .ok (some (p, c)) ∧ P p ∧
      sc.simpleKeyStack[0]? = some p.simpleKey ∧ sc.allowDirectives = false ∧
      sc.implicitValueLine = p.implicitValueLine ∧ sc.indents = p.indents := by
  induction h with
  | @opened sc s' s_prep c path h_ok h0 h1 hp hr hP =>
    obtain ⟨had, hiv⟩ := open_step_ivl h_ok h0 h1 hp
    refine ⟨path.step h_ok, h1, sc, s_prep, c, h0, hp, hP, ?_, had, hiv, open_step_indents h_ok h0 h1 hp⟩
    have hB := bundle_of_prefix path
    have hz : sc.simpleKeyStack.size = 0 := hB.lkt.2.2.trans h0
    have hz' : s'.simpleKeyStack.size = s'.flowLevel := (hB.step h_ok).lkt.2.2
    obtain ⟨s_prep', c', h_pre', hk⟩ := scanNextToken_keyStack h_ok
    obtain ⟨rfl, rfl⟩ : s_prep' = s_prep ∧ c' = c := by
      have h := h_pre'.symm.trans hp
      simpa using h
    have he : sc.simpleKeyStack = #[] := Array.eq_empty_of_size_eq_zero hz
    rcases hk with e | ⟨e, -⟩ | e
    · rw [e, he]; rfl
    · rw [e, he] at hz'; simp at hz'; omega
    · rw [e, he] at hz'; simp at hz'; omega
  | @step sc s' _ h_ok h1 h1' ih =>
    obtain ⟨path, -, sc0, p, c, h0, hp, hP, h_bot, had, hiv, hin⟩ := ih
    obtain ⟨had', hiv'⟩ := flow_step_ivl h_ok h1 had
    refine ⟨path.step h_ok, h1', sc0, p, c, h0, hp, hP, ?_, had', hiv'.trans hiv,
      (flow_step_indents h_ok h1 had).trans hin⟩
    have hB := bundle_of_prefix path
    have hz : sc.simpleKeyStack.size = sc.flowLevel := hB.lkt.2.2
    have hz' : s'.simpleKeyStack.size = s'.flowLevel := (hB.step h_ok).lkt.2.2
    obtain ⟨s_prep, c, -, hk⟩ := scanNextToken_keyStack h_ok
    rcases hk with e | ⟨e, -⟩ | e
    · rw [e, Array.getElem?_push_lt (by omega)]
      rw [← h_bot]; exact (Array.getElem?_eq_getElem (by omega)).symm
    · rw [e] at hz' ⊢
      simp only [Array.size_pop] at hz'
      rw [Array.getElem?_pop]; split
      · exact h_bot
      · omega
    · rw [e]; exact h_bot

/-- **The base close restores the stacked key** (item 803), `implicitValueLine` still the open's. -/
lemma KeyOpenPathOn.close {P : ScannerState → Prop} {input : String} {sc s' : ScannerState}
    (h : KeyOpenPathOn P input sc) (h_ok : scanNextToken sc = .ok (some s')) (h0' : s'.flowLevel = 0) :
    ∃ sc0 p c, sc0.flowLevel = 0 ∧ scanNextToken_preprocess sc0 = .ok (some (p, c)) ∧ P p ∧
      s'.simpleKey = p.simpleKey ∧ s'.implicitValueLine = p.implicitValueLine ∧
      s'.indents = p.indents := by
  obtain ⟨path, h1, sc0, p, c, h0, hp, hP, h_bot, had, hiv, hin⟩ := h.base
  refine ⟨sc0, p, c, h0, hp, hP, ?_, (flow_step_ivl h_ok h1 had).2.trans hiv,
    (flow_step_indents h_ok h1 had).trans hin⟩
  have hB := bundle_of_prefix path
  have hz : sc.simpleKeyStack.size = sc.flowLevel := hB.lkt.2.2
  have hz' : s'.simpleKeyStack.size = s'.flowLevel := (hB.step h_ok).lkt.2.2
  obtain ⟨s_prep, c, -, hk⟩ := scanNextToken_keyStack h_ok
  rcases hk with e | ⟨e, e'⟩ | e
  · rw [e] at hz'; simp at hz'; omega
  · rw [e] at hz'
    simp only [Array.size_pop] at hz'
    have h1' : sc.simpleKeyStack.size = 1 := by omega
    rw [e', Array.back?_eq_getElem?, h1', h_bot]; rfl
  · rw [e] at hz'; omega

/-- **`SideCloseKeyValue` PAID** (item 803; `k: [a]: b`): the close restores the key the open saved on
its own line, a `:` that confirms it stands on that line (`colon_key_line`), and the scanner refuses
a second block `:` on an implicit value's line (`nestedMappingOnLine`). -/
lemma sideCloseKeyValue (input : String) : SideCloseKeyValue input := by
  intro sc s' C hk
  obtain ⟨sc0, p0, c0, h00, hp0, ⟨h_ivl, h_a⟩, he, hiv, -⟩ := hk.close C.1 C.2.2.1
  refine .inr fun q s'' hq hi => ?_
  have h_fl0 : p0.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp0, h00]; rfl
  have h_nfq : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hq, C.2.2.1]; rfl
  have h_kl : p0.simpleKey.pos.line = p0.line := preprocess_saved_key_line_post h_a h_fl0 hp0
  rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hq with h | h
  · exact .inr (.inr (.inl (by rw [h.2]; rfl)))
  by_cases hposs : q.simpleKey.possible = false
  · exact .inr (.inr (.inr (.inl hposs)))
  replace hposs : q.simpleKey.possible = true := by simpa using hposs
  by_cases h_beh : q.simpleKey.pos.offset = q.offset
  · exact .inr (.inr (.inl h_beh))
  by_cases h_ek : ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l
  · exact .inr (.inr (.inr (.inr h_ek)))
  exfalso
  have h_kk : KeyKept q := fun l hl =>
    Classical.byContradiction fun hn => h_ek ⟨l, hl, fun h => hn (.inl h),
      Classical.byContradiction fun h => hn (.inr ⟨h_beh, h⟩)⟩
  have h_cl := colon_key_line hi h_nfq hposs h_kk
  rw [h, he, h_kl] at h_cl
  have h1 : q.implicitValueLine = some q.line := by
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hq, hiv, h_ivl, h_cl]
  have hmain : ∀ sd : ScannerState, sd.implicitValueLine = q.implicitValueLine → sd.line = q.line →
      sd.inFlow = false → scanNextToken_dispatchBlockIndicators sd ':' = .ok (some s'') → False := by
    intro sd h_i h_l h_f hdd
    have := (L4YAML.Proofs.StreamAccum.scanValue_ok_sameLine_false
      (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue hdd) h_f).1
    rw [h_i, h_l, h1] at this
    simp at this
  exact hmain _ (by split <;> rfl) (by split <;> rfl)
    (by unfold ScannerState.inFlow at h_nfq ⊢; split <;> exact h_nfq) hi.2

/-- The preprocess never returns to an earlier line. -/
lemma preprocess_line_ge {sc s_prep : ScannerState} {c : Char}
    (h : scanNextToken_preprocess sc = .ok (some (s_prep, c))) : sc.line ≤ s_prep.line := by
  obtain ⟨s_u, s_skip, h_skip, h_save, h_u⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have h1 : sc.line ≤ s_skip.line := by
    unfold skipToContent at h_skip
    exact L4YAML.Proofs.StaleCursorFloor.skipToContentLoop_line_ge _ h_skip
  have h2 : s_u.line = s_skip.line := by
    rcases h_u with rfl | rfl
    · rfl
    · exact L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_line _ _
  rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
    L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line, h2]
  exact h1

/-- **`SideAheadValue` PAID** (item 848; `a: &x b: c`): the property saved its key on the implicit
value's line, the scalar behind it stands on that line and keeps the key or saves its own there, a `:`
that confirms either stands on that line (`colon_key_line`), and the scanner refuses a second block `:`
on an implicit value's line (`nestedMappingOnLine`). -/
lemma sideAheadValue (input : String) : SideAheadValue input := by
  intro sc s' B h0' ⟨s_prep, c, hp, hcs, hc, h_ivl, h_ska⟩ p' c' s'' hp' hcs' _ _ _ hno q s3 hq hi
  unfold PropOwed at hno
  simp only [not_or, ne_eq, Decidable.not_not, Nat.not_lt] at hno
  obtain ⟨hn1, -, hn3, hn4, hn5, hl1, hl2, -, -⟩ := hno
  have h_fl : s_prep.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, B.2.1]; rfl
  have h_flp : p'.flowLevel = 0 := by
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp', h0']
  have h_fl2 : s''.flowLevel = 0 := by
    rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hcs'.2.2]
    split <;> exact h_flp
  have h_nfq : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hq, h_fl2]; rfl
  -- the property's step keeps the key and the line
  have h_pk := L4YAML.Proofs.StreamAccum.preprocess_some_peek hp
  have h_prop : s'.simpleKey = s_prep.simpleKey ∧ s'.line = s_prep.line := by
    rcases hc with rfl | rfl
    · exact ⟨by rw [(L4YAML.Proofs.StreamAccum.dispatchContent_anchor_simpleKey hcs.2.2).1,
          L4YAML.Proofs.StreamAccum.allowDirectives_update_simpleKey],
        by rw [(L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_anchor_line_nic
          (by split <;> exact h_pk) hcs.2.2).1]; split <;> rfl⟩
    · exact ⟨by rw [(L4YAML.Proofs.StreamAccum.dispatchContent_tag_simpleKey hcs.2.2).1,
          L4YAML.Proofs.StreamAccum.allowDirectives_update_simpleKey],
        by rw [(L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_tag_line_nic
          (by split <;> exact h_pk) hcs.2.2).1]; split <;> rfl⟩
  have h_pl : p'.line = s_prep.line := by
    have := preprocess_line_ge hp'
    omega
  have h_kl : s_prep.simpleKey.pos.line = s_prep.line := preprocess_saved_key_line_post h_ska h_fl hp
  have h_k2 : s''.simpleKey.pos = p'.simpleKey.pos := by
    rw [(L4YAML.Proofs.StreamAccum.dispatchContent_value_key_facts hcs'.2.2 hn1 hn3 hn4 hn5).1.2.2,
      L4YAML.Proofs.StreamAccum.allowDirectives_update_simpleKey]
  have h_kp : p'.simpleKey.pos.line = s_prep.line := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hp' with h | h
    · rw [h.2]; exact h_pl
    · rw [h, h_prop.1]; exact h_kl
  rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hq with h | h
  · exact .inr (.inr (.inl (by rw [h.2]; rfl)))
  by_cases hposs : q.simpleKey.possible = false
  · exact .inr (.inr (.inr (.inl hposs)))
  replace hposs : q.simpleKey.possible = true := by simpa using hposs
  by_cases h_beh : q.simpleKey.pos.offset = q.offset
  · exact .inr (.inr (.inl h_beh))
  by_cases h_ek : ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l
  · exact .inr (.inr (.inr (.inr h_ek)))
  exfalso
  have h_kk : KeyKept q := fun l hl =>
    Classical.byContradiction fun hn => h_ek ⟨l, hl, fun h => hn (.inl h),
      Classical.byContradiction fun h => hn (.inr ⟨h_beh, h⟩)⟩
  have h_cl := colon_key_line hi h_nfq hposs h_kk
  rw [h, h_k2, h_kp] at h_cl
  have h1 : q.implicitValueLine = some q.line := by
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hq,
      L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_implicitValueLine _ _ _ hcs'.2.2,
      show (if p'.allowDirectives then { p' with allowDirectives := false, documentEverStarted := true }
        else p').implicitValueLine = p'.implicitValueLine by split <;> rfl,
      L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hp',
      L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_implicitValueLine _ _ _ hcs.2.2,
      show (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep).implicitValueLine = s_prep.implicitValueLine by split <;> rfl,
      h_ivl, h_cl]
  have hmain : ∀ sd : ScannerState, sd.implicitValueLine = q.implicitValueLine → sd.line = q.line →
      sd.inFlow = false → scanNextToken_dispatchBlockIndicators sd ':' = .ok (some s3) → False := by
    intro sd h_i h_l h_f hdd
    have := (L4YAML.Proofs.StreamAccum.scanValue_ok_sameLine_false
      (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue hdd) h_f).1
    rw [h_i, h_l, h1] at this
    simp at this
  exact hmain _ (by split <;> rfl) (by split <;> rfl)
    (by unfold ScannerState.inFlow at h_nfq ⊢; split <;> exact h_nfq) hi.2

/-- A skip that stays on its line keeps the key flag: only a consumed break raises it. -/
lemma skipToContentLoop_allowed_of_line_eq (fuel : Nat) :
    ∀ {s s' : ScannerState}, skipToContentLoop s fuel = .ok s' → s'.line = s.line →
      s'.simpleKeyAllowed = s.simpleKeyAllowed := by
  induction fuel with
  | zero =>
    intro s s' h _
    unfold skipToContentLoop at h
    injection h with h_eq; subst h_eq; rfl
  | succ fuel' ih =>
    intro s s' h h_line
    unfold skipToContentLoop at h
    split at h
    · cases h
    · rename_i s1 hws
      have h_l1 : s1.line = s.line := L4YAML.Scanner.skipToContentWs_preserves_line s s1 hws
      have h_l2 : (skipToContentComment s1).line = s1.line :=
        L4YAML.Scanner.skipToContentComment_preserves_line s1
      have h_a : (skipToContentComment s1).simpleKeyAllowed = s.simpleKeyAllowed := by
        rw [L4YAML.Proofs.EntryBoundaryLayout.skipToContentComment_preserves_simpleKeyAllowed,
          L4YAML.Proofs.EntryBoundaryLayout.skipToContentWs_preserves_simpleKeyAllowed s s1 hws]
      dsimp only [] at h
      split at h
      · rename_i c hpk
        split at h
        · rename_i hlb
          exfalso
          have h_l3 := L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ
            (skipToContentComment s1) c hpk hlb
          split at h
          · have h_rec0 := L4YAML.Proofs.StaleCursorFloor.skipToContentLoop_line_ge fuel' h
            have h_rec : (consumeNewline (skipToContentComment s1)).line ≤ s'.line := h_rec0
            omega
          · have h_rec := L4YAML.Proofs.StaleCursorFloor.skipToContentLoop_line_ge fuel' h
            omega
        · injection h with h_eq; subst h_eq; exact h_a
      · injection h with h_eq; subst h_eq; exact h_a

/-- **A preprocess that stays on its line** (item 849): right of the top level it keeps the
indentation stack (the unwind has nothing to pop), and with the key flag down it keeps the saved key. -/
lemma preprocess_of_line_eq {sc p : ScannerState} {c : Char}
    (h : scanNextToken_preprocess sc = .ok (some (p, c))) (h_line : p.line = sc.line) :
    (sc.currentIndent ≤ (sc.col : Int) → p.indents = sc.indents) ∧
      (sc.simpleKeyAllowed = false → p.simpleKey = sc.simpleKey) := by
  obtain ⟨s_u, s_skip, h_skip, h_save, h_u⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have hl_u : s_u.line = s_skip.line := by
    rcases h_u with rfl | rfl
    · rfl
    · exact L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_line _ _
  have hl : s_skip.line = sc.line := by
    rw [← hl_u, ← h_line, h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  have h_ind : s_skip.indents = sc.indents :=
    L4YAML.Proofs.PreprocessIndentStable.skipToContent_preserves_indents _ _ h_skip
  have h_col : sc.col ≤ s_skip.col := L4YAML.Proofs.StaleCursorFloor.skipToContent_col_ge_of_line_eq h_skip hl
  have h_ska : s_skip.simpleKeyAllowed = sc.simpleKeyAllowed := by
    unfold skipToContent at h_skip
    exact skipToContentLoop_allowed_of_line_eq _ h_skip hl
  refine ⟨fun h_fl => ?_, fun h_a => ?_⟩
  · rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_indents,
      L4YAML.Proofs.PreprocessIndentStable.saveSimpleKey_preserves_indents]
    rcases h_u with rfl | rfl
    · exact h_ind
    · show (unwindIndents s_skip s_skip.col).indents = sc.indents
      rw [L4YAML.Proofs.ColFloor.unwindIndents_id_of_le (by
        rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq h_ind]; omega)]
      exact h_ind
  · have h_ua : s_u.simpleKeyAllowed = false := by
      rcases h_u with rfl | rfl
      · rw [h_ska]; exact h_a
      · show (unwindIndents s_skip s_skip.col).simpleKeyAllowed = false
        rw [L4YAML.Proofs.EntryBoundaryLayout.unwindIndents_preserves_simpleKeyAllowed, h_ska]; exact h_a
    rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
      L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_id_of_not_allowed h_ua]
    rcases h_u with rfl | rfl
    · exact L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_simpleKey _ _ h_skip
    · show (unwindIndents s_skip s_skip.col).simpleKey = sc.simpleKey
      rw [L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_simpleKey]
      exact L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_simpleKey _ _ h_skip

/-- A landing outside flow that keeps the flag saved its key at the cursor: possible, on the cursor's
line and column (item 849; `preprocess_saved_key_line_post` with the column). -/
lemma preprocess_saved_key_post {sc s_prep : ScannerState} {c : Char}
    (h_a : s_prep.simpleKeyAllowed = true) (h_noflow : s_prep.inFlow = false)
    (h : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    s_prep.simpleKey.possible = true ∧ s_prep.simpleKey.pos.line = s_prep.line ∧
      s_prep.simpleKey.pos.col = s_prep.col := by
  obtain ⟨s_u, s_skip, _, h_save, _⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have h_fl : s_u.inFlow = false := by
    rw [← L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_inFlow s_u,
      ← L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_inFlow, ← h_save]; exact h_noflow
  have h_al : s_u.simpleKeyAllowed = true := by
    cases h_s : s_u.simpleKeyAllowed with
    | true => rfl
    | false =>
      rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
        L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_id_of_not_allowed h_s, h_s] at h_a
      exact absurd h_a (by simp)
  have hk : (saveSimpleKey s_u).simpleKey.possible = true ∧
      (saveSimpleKey s_u).simpleKey.pos = s_u.currentPos := by
    unfold saveSimpleKey
    rw [ite_eq_right (by simp [h_fl]), ite_eq_left h_al]
    exact ⟨rfl, rfl⟩
  rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
    L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
    L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_col,
    L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line,
    L4YAML.Proofs.PreprocessIndentStable.saveSimpleKey_col, hk.2]
  exact ⟨hk.1, rfl, rfl⟩

/-- **`SideAheadSeq` PAID** (item 849; `-⏎&a a:`): the property saved its key at the top sequence
level's column; the scalar behind it on that line keeps the key and the stack (`preprocess_of_line_eq`,
the key behind the cursor by `ColFloor`), so does the `:`'s preprocess on that line, and the scanner
refuses a key at a sequence level's own column (§8.2.1, `scanValue_top_not_sequence`). -/
lemma sideAheadSeq (input : String) : SideAheadSeq input := by
  intro sc s' B h0' ⟨s_prep, c, hp, hcs, hc, h_ska, top, h_top, h_seq, h_tc⟩ p' c' s'' hp' hcs' h_ok' _ _
    hno q s3 hq hi
  unfold PropOwed at hno
  simp only [not_or, ne_eq, Decidable.not_not, Nat.not_lt] at hno
  obtain ⟨hn1, -, hn3, hn4, hn5, hl1, hl2, -, -⟩ := hno
  have h_fl : s_prep.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, B.2.1]; rfl
  have h_flp : p'.flowLevel = 0 := by
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp', h0']
  have h_fl2 : s''.flowLevel = 0 := by
    rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hcs'.2.2]
    split <;> exact h_flp
  have h_nfq : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hq, h_fl2]; rfl
  have b1 : ScanBundle s' := (bundle_of_prefix B.2.2.1).step B.1
  have b2 : ScanBundle s'' := b1.step h_ok'
  obtain ⟨h_kposs, h_kl, h_kc⟩ := preprocess_saved_key_post h_ska h_fl hp
  have h_pk := L4YAML.Proofs.StreamAccum.preprocess_some_peek hp
  have h_prop : s'.simpleKey = s_prep.simpleKey ∧ s'.line = s_prep.line ∧ s'.simpleKeyAllowed = false := by
    rcases hc with rfl | rfl
    · exact ⟨by rw [(L4YAML.Proofs.StreamAccum.dispatchContent_anchor_simpleKey hcs.2.2).1,
          L4YAML.Proofs.StreamAccum.allowDirectives_update_simpleKey],
        by rw [(L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_anchor_line_nic
          (by split <;> exact h_pk) hcs.2.2).1]; split <;> rfl,
        (L4YAML.Proofs.StreamAccum.dispatchContent_anchor_simpleKey hcs.2.2).2⟩
    · exact ⟨by rw [(L4YAML.Proofs.StreamAccum.dispatchContent_tag_simpleKey hcs.2.2).1,
          L4YAML.Proofs.StreamAccum.allowDirectives_update_simpleKey],
        by rw [(L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_tag_line_nic
          (by split <;> exact h_pk) hcs.2.2).1]; split <;> rfl,
        (L4YAML.Proofs.StreamAccum.dispatchContent_tag_simpleKey hcs.2.2).2⟩
  have h_i1 : s'.indents = s_prep.indents := by
    rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hcs.2.2]; split <;> rfl
  have h_ci : ∀ t : ScannerState, t.indents = s_prep.indents → t.currentIndent = (s_prep.col : Int) :=
    fun t ht => by
      rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq ht]
      unfold ScannerState.currentIndent
      rw [h_top]; exact h_tc
  have h_c1 : s_prep.col ≤ s'.col := by
    have := b1.cf.key (by rw [h_prop.1]; exact h_kposs)
    unfold L4YAML.Proofs.ColFloor.Behind at this
    rw [h_prop.1, h_kl, h_kc, h_prop.2.1] at this
    omega
  have h_pl : p'.line = s'.line := by
    have := preprocess_line_ge hp'
    omega
  obtain ⟨hpi, hpk⟩ := preprocess_of_line_eq hp' h_pl
  have h_i2 : p'.indents = s_prep.indents := (hpi (by rw [h_ci _ h_i1]; omega)).trans h_i1
  have h_k2 : p'.simpleKey = s_prep.simpleKey := (hpk h_prop.2.2).trans h_prop.1
  have hv := L4YAML.Proofs.StreamAccum.dispatchContent_value_key_facts hcs'.2.2 hn1 hn3 hn4 hn5
  have h_k3p : s''.simpleKey.pos = s_prep.simpleKey.pos := by
    rw [hv.1.2.2, L4YAML.Proofs.StreamAccum.allowDirectives_update_simpleKey, h_k2]
  have h_k3q : s''.simpleKey.possible = true := by
    rw [hv.1.1, L4YAML.Proofs.StreamAccum.allowDirectives_update_simpleKey, h_k2]; exact h_kposs
  have h_i3 : s''.indents = s_prep.indents := by
    rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hcs'.2.2]
    split <;> exact h_i2
  have h_l3 : s''.line = s_prep.line := by rw [hl1, h_pl, h_prop.2.1]
  have h_c3 : s_prep.col ≤ s''.col := by
    have := b2.cf.key h_k3q
    unfold L4YAML.Proofs.ColFloor.Behind at this
    rw [h_k3p, h_kl, h_kc, h_l3] at this
    omega
  rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hq with h | h
  · exact .inr (.inr (.inl (by rw [h.2]; rfl)))
  by_cases hposs : q.simpleKey.possible = false
  · exact .inr (.inr (.inr (.inl hposs)))
  replace hposs : q.simpleKey.possible = true := by simpa using hposs
  by_cases h_beh : q.simpleKey.pos.offset = q.offset
  · exact .inr (.inr (.inl h_beh))
  by_cases h_ek : ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l
  · exact .inr (.inr (.inr (.inr h_ek)))
  exfalso
  have h_kk : KeyKept q := fun l hl =>
    Classical.byContradiction fun hn => h_ek ⟨l, hl, fun h => hn (.inl h),
      Classical.byContradiction fun h => hn (.inr ⟨h_beh, h⟩)⟩
  have h_cl := colon_key_line hi h_nfq hposs h_kk
  rw [h, h_k3p, h_kl] at h_cl
  obtain ⟨hqi, -⟩ := preprocess_of_line_eq hq (by rw [← h_cl, h_l3])
  have h_i4 : q.indents = s_prep.indents := (hqi (by rw [h_ci _ h_i3]; omega)).trans h_i3
  have hmain : ∀ sd : ScannerState, sd.simpleKey = q.simpleKey → sd.indents = q.indents →
      sd.inFlow = false → sd.line = q.line → sd.offset = q.offset →
      sd.explicitKeyLine = q.explicitKeyLine →
      scanNextToken_dispatchBlockIndicators sd ':' = .ok (some s3) → False := by
    intro sd hsk hin hf hln hoff hek hdd
    have hval := L4YAML.Proofs.EntryBoundaryLayout.scanValue_ok_validate_ok
      (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue hdd)
    have h_id : scanValueClearKey sd = sd :=
      KeyKept.clearKey (fun l hl => by rw [hsk, hln, hoff]; exact h_kk l (by rw [← hek]; exact hl))
    rw [h_id] at hval
    have h_cur := h_ci sd (hin.trans h_i4)
    have := L4YAML.Proofs.PreprocessIndentStable.scanValue_top_not_sequence hval
      (by rw [hsk]; exact hposs) hf (by rw [hin, h_i4]; exact h_top)
      (by rw [hsk, h, h_k3p, h_kc]; exact h_tc.symm)
      (by rw [hsk, h, h_k3p, h_kc]; omega)
    rw [h_seq] at this
    cases this
  exact hmain _ (by split <;> rfl) (by split <;> rfl)
    (by unfold ScannerState.inFlow at h_nfq ⊢; split <;> exact h_nfq) (by split <;> rfl)
    (by split <;> rfl) (by split <;> rfl) hi.2

/-- **`SideCloseKeySeq` PAID** (item 850; `-⏎[a]: b`): the close restores the key the open saved at
the top sequence level's column and the stack is the open's (`flow_step_indents`); a `:` that confirms
the key stands on its line (`colon_key_line`), right of it (`ColFloor`), so its preprocess keeps the
stack (`preprocess_of_line_eq`), and the scanner refuses a key at a sequence level's own column
(§8.2.1, `scanValue_top_not_sequence`). -/
lemma sideCloseKeySeq (input : String) : SideCloseKeySeq input := by
  intro sc s' C hk
  obtain ⟨sc0, p0, c0, h00, hp0, ⟨h_a, top, h_top, h_seq, h_tc⟩, he, -, h_ind⟩ := hk.close C.1 C.2.2.1
  refine .inr fun q s'' hq hi => ?_
  have h_fl0 : p0.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp0, h00]; rfl
  have h_nfq : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hq, C.2.2.1]; rfl
  obtain ⟨-, h_kl, h_kc⟩ := preprocess_saved_key_post h_a h_fl0 hp0
  have b' : ScanBundle s' := (bundle_of_prefix C.2.2.2.1).step C.1
  rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hq with h | h
  · exact .inr (.inr (.inl (by rw [h.2]; rfl)))
  by_cases hposs : q.simpleKey.possible = false
  · exact .inr (.inr (.inr (.inl hposs)))
  replace hposs : q.simpleKey.possible = true := by simpa using hposs
  by_cases h_beh : q.simpleKey.pos.offset = q.offset
  · exact .inr (.inr (.inl h_beh))
  by_cases h_ek : ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l
  · exact .inr (.inr (.inr (.inr h_ek)))
  exfalso
  have h_kk : KeyKept q := fun l hl =>
    Classical.byContradiction fun hn => h_ek ⟨l, hl, fun h => hn (.inl h),
      Classical.byContradiction fun h => hn (.inr ⟨h_beh, h⟩)⟩
  have h_cl := colon_key_line hi h_nfq hposs h_kk
  rw [h, he, h_kl] at h_cl
  have h_bh := b'.cf.key (by rw [← h]; exact hposs)
  unfold L4YAML.Proofs.ColFloor.Behind at h_bh
  rw [he, h_kl, h_kc] at h_bh
  have h_ge := preprocess_line_ge hq
  have h_ci : ∀ t : ScannerState, t.indents = p0.indents → t.currentIndent = (p0.col : Int) :=
    fun t ht => by
      rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq ht]
      unfold ScannerState.currentIndent
      rw [h_top]; exact h_tc
  obtain ⟨hqi, -⟩ := preprocess_of_line_eq hq (by omega)
  have h_i4 : q.indents = p0.indents := (hqi (by rw [h_ci _ h_ind]; omega)).trans h_ind
  have hmain : ∀ sd : ScannerState, sd.simpleKey = q.simpleKey → sd.indents = q.indents →
      sd.inFlow = false → sd.line = q.line → sd.offset = q.offset →
      sd.explicitKeyLine = q.explicitKeyLine →
      scanNextToken_dispatchBlockIndicators sd ':' = .ok (some s'') → False := by
    intro sd hsk hin hf hln hoff hek hdd
    have hval := L4YAML.Proofs.EntryBoundaryLayout.scanValue_ok_validate_ok
      (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue hdd)
    have h_id : scanValueClearKey sd = sd :=
      KeyKept.clearKey (fun l hl => by rw [hsk, hln, hoff]; exact h_kk l (by rw [← hek]; exact hl))
    rw [h_id] at hval
    have h_cur := h_ci sd (hin.trans h_i4)
    have := L4YAML.Proofs.PreprocessIndentStable.scanValue_top_not_sequence hval
      (by rw [hsk]; exact hposs) hf (by rw [hin, h_i4]; exact h_top)
      (by rw [hsk, h, he, h_kc]; exact h_tc.symm)
      (by rw [hsk, h, he, h_kc]; omega)
    rw [h_seq] at this
    cases this
  exact hmain _ (by split <;> rfl) (by split <;> rfl)
    (by unfold ScannerState.inFlow at h_nfq ⊢; split <;> exact h_nfq) (by split <;> rfl)
    (by split <;> rfl) (by split <;> rfl) hi.2

end

end L4YAML.Proofs.Serialization.TraceOf.StreamBridge
