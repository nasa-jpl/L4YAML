module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockKeyOrigin

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarBlockKeyOrigin L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
namespace L4YAML.Tests.Guards.GrammarBlockKeySource

def KeyCtx (c : YamlContext) : Prop := c=.blockKey ∨ c=.flowKey
lemma KeyCtx.child {c : YamlContext} (h : KeyCtx c) : KeyCtx (inFlowCtx c) := by
  rcases h with rfl|rfl <;> exact .inr rfl

/-- Exact source characters and columns, rather than a cursor-only claim. -/
def LineSpan (a b : SurfPos) : Prop :=
  ∃ pre, a.chars=pre++b.chars ∧ pre.all (fun ch => !isLineBreakBool ch)=true ∧ b.col=a.col+pre.length

lemma LineSpan.refl (a : SurfPos) : LineSpan a a := ⟨[],by simp,by simp,by simp⟩
lemma LineSpan.trans {a b d : SurfPos} (h : LineSpan a b) (h' : LineSpan b d) : LineSpan a d := by
  obtain ⟨p,hp,hn,hc⟩ := h
  obtain ⟨q,hq,hn',hc'⟩ := h'
  exact ⟨p++q,by rw [hp,hq,List.append_assoc],by simp [hn,hn'],by simp;omega⟩
lemma LineSpan.keyLine {a b : SurfPos} (h : LineSpan a b) : KeyOneLine a b := by
  obtain ⟨p,hp,hn,hc⟩ := h
  unfold KeyOneLine
  rw [hp]
  simpa using hn
lemma LineSpan.col {a b : SurfPos} (h : LineSpan a b) : a.col≤b.col := by
  obtain ⟨p,_,_,hc⟩ := h; omega
lemma LineSpan.suffix {a b : SurfPos} (h : LineSpan a b) : b.chars <:+ a.chars := by
  obtain ⟨p,hp,_,_⟩ := h; exact ⟨p,hp.symm⟩

lemma literal {ch : Char} {a b : SurfPos} (h : GLit ch a b)
    (hn : isLineBreakBool ch=false) : LineSpan a b := by
  cases h; exact ⟨[ch],rfl,by simp [hn],rfl⟩
lemma gchar {P : Char → Prop} {a b : SurfPos} (h : GChar P a b)
    (hn : ∀ ch, P ch → ¬isLineBreakProp ch) : LineSpan a b := by
  cases h with
  | mk c _ _ hp => exact literal (.mk _ _) (Bool.eq_false_iff.mpr (fun he => hn c hp ((isLineBreak_iff _).mp he)))

lemma star {P : SurfPos → SurfPos → Prop} {a b : SurfPos}
    (h : GStar P a b) (H : ∀ a b, P a b → LineSpan a b) : LineSpan a b := by
  induction h with
  | nil => exact .refl _
  | cons _ _ _ h1 _ ih => exact (H _ _ h1).trans ih
lemma plus {P : SurfPos → SurfPos → Prop} {a b : SurfPos}
    (h : GPlus P a b) (H : ∀ a b, P a b → LineSpan a b) : LineSpan a b := by
  cases h with | mk _ _ h1 h2 => exact (H _ _ h1).trans (star h2 H)
lemma opt {P : SurfPos → SurfPos → Prop} {a b : SurfPos}
    (h : GOpt P a b) (H : ∀ a b, P a b → LineSpan a b) : LineSpan a b := by
  cases h with | none => exact .refl _ | some _ h => exact H _ _ h

lemma white {a b : SurfPos} (h : SSWhite a b) : LineSpan a b := by
  cases h <;> first | exact literal (.mk _ _) rfl
lemma inline {a b : SurfPos} (h : SSeparateInLine a b) : LineSpan a b := by
  cases h with
  | startOfLine => exact .refl _
  | whites _ _ hw => exact plus hw (fun _ _ => white)
lemma sep {n : Nat} {c : YamlContext} {a b : SurfPos} (hc : KeyCtx c)
    (h : SSeparate n c a b) : LineSpan a b := by
  rcases hc with rfl|rfl <;> exact inline h
lemma optsep {n : Nat} {c : YamlContext} {a b : SurfPos} (hc : KeyCtx c)
    (h : GOpt (SSeparate n c) a b) : LineSpan a b := opt h (fun _ _ => sep hc)

lemma plain_safe_nb {c : YamlContext} {ch : Char} (h : isNsPlainSafe c ch) : ¬ isLineBreakProp ch := by
  cases c <;> first | exact h.1 | exact h.1.1
lemma plain_first {c : YamlContext} {a b : SurfPos} (h : SNsPlainFirst c a b) : LineSpan a b := by
  cases h with
  | nonIndicator ch _ _ hn _ =>
    exact literal (.mk _ _) (Bool.eq_false_iff.mpr (fun he => plain_safe_nb hn ((isLineBreak_iff _).mp he)))
  | dashSafe | colonSafe | questionSafe => exact literal (.mk _ _) rfl
lemma plain_char {c : YamlContext} {a b : SurfPos} (h : SNsPlainChar c a b) : LineSpan a b := by
  cases h with
  | safe ch _ _ hn _ _ =>
    exact literal (.mk _ _) (Bool.eq_false_iff.mpr (fun he => plain_safe_nb hn ((isLineBreak_iff _).mp he)))
  | colonSafe => exact literal (.mk _ _) rfl
lemma plain_entry {c : YamlContext} {a b : SurfPos} (h : SNbNsPlainInLineEntry c a b) : LineSpan a b := by
  cases h with
  | hash _ hl => exact literal hl rfl
  | mk _ _ hw hp => exact (star hw (fun _ _ => white)).trans (plain_char hp)
lemma plain_one {c : YamlContext} {a b : SurfPos} (h : SNsPlainOneLine c a b) : LineSpan a b := by
  cases h with | mk _ _ h1 h2 => exact (plain_first h1).trans (star h2 (fun _ _ => plain_entry))
lemma plain {n : Nat} {c : YamlContext} {a b : SurfPos} (hc : KeyCtx c)
    (h : SNsPlain n c a b) : LineSpan a b := by
  rcases hc with rfl|rfl <;> exact plain_one h

lemma hex_nb {ch : Char} (h : isNsHexDigit ch) : isLineBreakBool ch=false := by
  apply Bool.eq_false_iff.mpr
  intro hb
  rcases (isLineBreak_iff _).mp hb with he|he
  · have : ch='\n' := by simpa [isLineFeedProp] using he
    subst ch
    exact absurd h (by decide)
  · have : ch='\r' := by simpa [isCarriageReturnProp] using he
    subst ch
    exact absurd h (by decide)
lemma named_nb {ch : Char} (h : L4YAML.Grammar.isNamedEscapeChar ch) : isLineBreakBool ch=false := by
  apply Bool.eq_false_iff.mpr; intro hb
  rcases (isLineBreak_iff _).mp hb with he|he
  · have : ch='\n' := by simpa [isLineFeedProp] using he
    subst ch
    exact absurd h (by decide)
  · have : ch='\r' := by simpa [isCarriageReturnProp] using he
    subst ch
    exact absurd h (by decide)
lemma json_nb {ch : Char} (h : isNbJsonProp ch) : isLineBreakBool ch=false :=
  Bool.eq_false_iff.mpr (fun he => not_lineBreak_of_nbJson h ((isLineBreak_iff _).mp he))

lemma double_char {a b : SurfPos} (h : SNbDoubleChar a b) : LineSpan a b := by
  cases h with
  | plain c _ _ hj _ _ => exact ⟨[c],rfl,by simp [json_nb hj],rfl⟩
  | escape c _ _ hv => exact ⟨['\\',c],rfl,by simp [named_nb hv] <;> decide,rfl⟩
  | hexEscape2 _ _ a b ha hb =>
    exact ⟨['\\','x',a,b],rfl,by simp [hex_nb ha,hex_nb hb] <;> decide,rfl⟩
  | hexEscape4 _ _ a b c d ha hb hc hd _ =>
    exact ⟨['\\','u',a,b,c,d],rfl,by simp [hex_nb ha,hex_nb hb,hex_nb hc,hex_nb hd] <;> decide,rfl⟩
  | hexEscape8 _ _ a b c d e f g j ha hb hc hd he hf hg hj _ =>
    exact ⟨['\\','U',a,b,c,d,e,f,g,j],rfl,
      by simp [hex_nb ha,hex_nb hb,hex_nb hc,hex_nb hd,hex_nb he,hex_nb hf,hex_nb hg,hex_nb hj] <;> decide,rfl⟩
lemma single_char {a b : SurfPos} (h : SNbSingleChar a b) : LineSpan a b := by
  cases h with
  | plain c _ _ hj _ => exact ⟨[c],rfl,by simp [json_nb hj],rfl⟩
  | escapedQuote => exact ⟨['\'','\''],rfl,rfl,rfl⟩
lemma single {n : Nat} {c : YamlContext} {a b : SurfPos} (hc : KeyCtx c)
    (h : SCSingleQuoted n c a b) : LineSpan a b := by
  cases h with
  | mk _ _ _ h1 h2 h3 =>
    rcases hc with rfl|rfl <;> exact (literal h1 rfl).trans ((star h2 (fun _ _ => single_char)).trans (literal h3 rfl))
lemma double {n : Nat} {c : YamlContext} {a b : SurfPos} (hc : KeyCtx c)
    (h : SCDoubleQuoted n c a b) : LineSpan a b := by
  cases h with
  | mk _ _ _ h1 h2 h3 =>
    rcases hc with rfl|rfl <;> exact (literal h1 rfl).trans ((star h2 (fun _ _ => double_char)).trans (literal h3 rfl))

lemma word_nb {ch : Char} (h : isWordCharProp ch) : ¬isLineBreakProp ch := by
  intro he
  rcases he with h1|h1
  · have : ch='\n' := by simpa [isLineFeedProp] using h1
    subst ch
    exact absurd h (by decide)
  · have : ch='\r' := by simpa [isCarriageReturnProp] using h1
    subst ch
    exact absurd h (by decide)
lemma uri_nb {ch : Char} (h : isUriCharProp ch) : ¬isLineBreakProp ch := by
  intro he
  rcases he with h1|h1
  · have : ch='\n' := by simpa [isLineFeedProp] using h1
    subst ch
    exact absurd h (by decide)
  · have : ch='\r' := by simpa [isCarriageReturnProp] using h1
    subst ch
    exact absurd h (by decide)
lemma tag_nb {ch : Char} (h : isTagCharProp ch) : ¬isLineBreakProp ch := uri_nb h.1

lemma tag {a b : SurfPos} (h : SCNsTagProperty a b) : LineSpan a b := by
  cases h with
  | nonSpecific => exact literal (.mk _ _) rfl
  | verbatim _ _ _ _ _ h1 h2 h3 _ =>
    exact (literal (.mk _ _) rfl).trans ((literal h1 rfl).trans
      ((plus h2 (fun _ _ h => gchar h (fun _ => uri_nb))).trans (literal h3 rfl)))
  | secondary _ _ _ hs _ _ =>
    have h : LineSpan ⟨'!'::'!'::‹List Char›,‹Nat›⟩ ⟨‹List Char›,‹Nat›+2⟩ := ⟨['!','!'],rfl,rfl,rfl⟩
    exact h.trans (star hs (fun _ _ h => gchar h (fun _ => tag_nb)))
  | named _ _ _ _ _ h1 h2 h3 _ _ =>
    exact (literal (.mk _ _) rfl).trans ((plus h1 (fun _ _ h => gchar h (fun _ => word_nb))).trans
      ((literal h2 rfl).trans (star h3 (fun _ _ h => gchar h (fun _ => tag_nb)))))
  | primary _ _ _ h1 _ _ =>
    exact (literal (.mk _ _) rfl).trans (plus h1 (fun _ _ h => gchar h (fun _ => tag_nb)))
lemma anchor {a b : SurfPos} (h : SCNsAnchorProperty a b) : LineSpan a b := by
  cases h with | mk _ _ _ hp _ =>
    exact (literal (.mk _ _) rfl).trans (plus hp (fun _ _ h => gchar h (fun _ he => he.1.1)))
lemma alias {a b : SurfPos} (h : SCNsAliasNode a b) : LineSpan a b := by
  cases h with | mk _ _ _ hp _ =>
    exact (literal (.mk _ _) rfl).trans (plus hp (fun _ _ h => gchar h (fun _ he => he.1.1)))

lemma props {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event}
    (h : TCNsProperties n c a b ev) (hc : KeyCtx c) : LineSpan a b := by
  cases h with
  | tagFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => exact tag h1.1
    | some _ _ _ h =>
      cases h with | mk _ _ _ _ _ hs ha => exact (tag h1.1).trans ((sep hc hs.1).trans (anchor ha.1))
  | anchorFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => exact anchor h1.1
    | some _ _ _ h =>
      cases h with | mk _ _ _ _ _ hs ht => exact (anchor h1.1).trans ((sep hc hs.1).trans (tag ht.1))

mutual
lemma flowNode_line {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} :
    TFlowNode n c a b ev → KeyCtx c → LineSpan a b
  | .alias _ _ _ _ _ h0, hc => alias h0.1
  | .content _ _ _ _ _ h0, hc => flowContent_line h0 hc
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 h2 h3, hc => ((props h0 hc).trans (sep hc h1)).trans (flowContent_line h3 hc)
  | .propsEmpty _ _ _ _ _ h0, hc => props h0 hc

lemma flowContent_line {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} :
    TFlowContent n c a b ev → KeyCtx c → LineSpan a b
  | .plain _ _ _ _ h0, hc => plain hc h0
  | .flowSeq _ _ _ _ _ h0, hc => flowSequence_line h0 hc
  | .flowMap _ _ _ _ _ h0, hc => flowMapping_line h0 hc
  | .singleQ _ _ _ _ h0, hc => single hc h0
  | .doubleQ _ _ _ _ h0, hc => double hc h0

lemma flowJsonJsonContent_line {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} :
    TCFlowJsonContent n c a b ev → KeyCtx c → LineSpan a b
  | .flowSeq _ _ _ _ _ h0, hc => flowSequence_line h0 hc
  | .flowMap _ _ _ _ _ h0, hc => flowMapping_line h0 hc
  | .singleQ _ _ _ _ h0, hc => single hc h0
  | .doubleQ _ _ _ _ h0, hc => double hc h0

lemma flowJsonJsonNode_line {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} :
    TCFlowJsonNode n c a b ev → KeyCtx c → LineSpan a b
  | .content _ _ _ _ _ h0, hc => flowJsonJsonContent_line h0 hc
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 h2, hc => ((props h0 hc).trans (sep hc h1)).trans (flowJsonJsonContent_line h2 hc)

lemma flowSequence_line {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} :
    TFlowSequence n c a b ev → KeyCtx c → LineSpan a b
  | .empty _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (optsep hc h1)).trans (literal h2 rfl)
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hc => (((literal h0 rfl).trans (optsep hc h1)).trans (flowSeqEntries_line h2 (KeyCtx.child hc))).trans (literal h3 rfl)

lemma flowSeqEntries_line {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} :
    TFlowSeqEntries n c a b ev → KeyCtx c → LineSpan a b
  | .single _ _ _ _ _ _ h0 h1, hc => (flowSeqEntry_line h0 hc).trans (optsep hc h1)
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((flowSeqEntry_line h0 hc).trans (optsep hc h1)).trans (literal h2 rfl)).trans (optsep hc h3)).trans (flowSeqEntries_line h4 hc)
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3, hc => (((flowSeqEntry_line h0 hc).trans (optsep hc h1)).trans (literal h2 rfl)).trans (optsep hc h3)

lemma flowSeqEntry_line {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} :
    TFlowSeqEntry n c a b ev → KeyCtx c → LineSpan a b
  | .node _ _ _ _ _ h0, hc => flowNode_line h0 hc
  | .pairValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5, hc => ((((flowNode_line h0 hc).trans (optsep hc h1)).trans (literal h3 rfl)).trans (sep hc h4)).trans (flowNode_line h5 hc)
  | .pairEmpty _ _ _ _ _ _ _ h0 h1 h2 h3, hc => ((flowNode_line h0 hc).trans (optsep hc h1)).trans (literal h3 rfl)
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5, hc => ((((flowJsonJsonNode_line h0 hc).trans (optsep hc h1)).trans (literal h3 rfl)).trans (optsep hc h4)).trans (flowNode_line h5 hc)
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hc => ((((((literal h0 rfl).trans (sep hc h1)).trans (flowJsonJsonNode_line h2 hc)).trans (optsep hc h3)).trans (literal h4 rfl)).trans (optsep hc h5)).trans (flowNode_line h6 hc)
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hc => ((((((literal h0 rfl).trans (sep hc h1)).trans (flowNode_line h2 hc)).trans (optsep hc h3)).trans (literal h4 rfl)).trans (sep hc h5)).trans (flowNode_line h6 hc)
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((literal h0 rfl).trans (sep hc h1)).trans (flowNode_line h2 hc)).trans (optsep hc h3)).trans (literal h4 rfl)
  | .explicitPairKeyOnly _ _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (sep hc h1)).trans (flowNode_line h2 hc)
  | .explicitPairEmptyNodes _ _ _ _ _ h0 h1, hc => (literal h0 rfl).trans (sep hc h1)
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (sep hc h1)).trans (flowNode_line h2 hc)
  | .emptyKeyEmpty _ _ _ _ h0, hc => literal h0 rfl
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((literal h0 rfl).trans (sep hc h1)).trans (literal h2 rfl)).trans (sep hc h3)).trans (flowNode_line h4 hc)
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (sep hc h1)).trans (literal h2 rfl)

lemma flowMapping_line {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} :
    TFlowMapping n c a b ev → KeyCtx c → LineSpan a b
  | .empty _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (optsep hc h1)).trans (literal h2 rfl)
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hc => (((literal h0 rfl).trans (optsep hc h1)).trans (flowMapEntries_line h2 (KeyCtx.child hc))).trans (literal h3 rfl)

lemma flowMapEntries_line {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} :
    TFlowMapEntries n c a b ev → KeyCtx c → LineSpan a b
  | .single _ _ _ _ _ _ h0 h1, hc => (flowMapEntry_line h0 hc).trans (optsep hc h1)
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((flowMapEntry_line h0 hc).trans (optsep hc h1)).trans (literal h2 rfl)).trans (optsep hc h3)).trans (flowMapEntries_line h4 hc)
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3, hc => (((flowMapEntry_line h0 hc).trans (optsep hc h1)).trans (literal h2 rfl)).trans (optsep hc h3)

lemma flowMapEntry_line {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} :
    TFlowMapEntry n c a b ev → KeyCtx c → LineSpan a b
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hc => ((((((literal h0 rfl).trans (sep hc h1)).trans (flowNode_line h2 hc)).trans (optsep hc h3)).trans (literal h4 rfl)).trans (sep hc h5)).trans (flowNode_line h6 hc)
  | .explicitEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((literal h0 rfl).trans (sep hc h1)).trans (flowNode_line h2 hc)).trans (optsep hc h3)).trans (literal h4 rfl)
  | .explicitKeyOnly _ _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (sep hc h1)).trans (flowNode_line h2 hc)
  | .implicitValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((flowNode_line h0 hc).trans (optsep hc h1)).trans (literal h2 rfl)).trans (sep hc h3)).trans (flowNode_line h4 hc)
  | .implicitEmpty _ _ _ _ _ _ _ h0 h1 h2, hc => ((flowNode_line h0 hc).trans (optsep hc h1)).trans (literal h2 rfl)
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((flowJsonJsonNode_line h0 hc).trans (optsep hc h1)).trans (literal h2 rfl)).trans (optsep hc h3)).trans (flowNode_line h4 hc)
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hc => ((((((literal h0 rfl).trans (sep hc h1)).trans (flowJsonJsonNode_line h2 hc)).trans (optsep hc h3)).trans (literal h4 rfl)).trans (optsep hc h5)).trans (flowNode_line h6 hc)
  | .bareKey _ _ _ _ _ h0, hc => flowNode_line h0 hc
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (sep hc h1)).trans (flowNode_line h2 hc)
  | .emptyKeyEmpty _ _ _ _ h0, hc => literal h0 rfl
  | .explicitEmptyNodes _ _ _ _ _ h0 h1, hc => (literal h0 rfl).trans (sep hc h1)
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((literal h0 rfl).trans (sep hc h1)).trans (literal h2 rfl)).trans (sep hc h3)).trans (flowNode_line h4 hc)
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (sep hc h1)).trans (literal h2 rfl)

end

lemma implicit_key_line {a b : SurfPos} {ev : List Event} (h : TImplicitKey a b ev) : LineSpan a b := by
  cases h with
  | jsonKey _ _ _ _ hn hs => exact (flowNode_line hn (.inl rfl)).trans (opt hs (fun _ _ => inline))
  | yamlKey _ _ _ hp hs => exact (plain (.inl rfl) hp).trans (opt hs (fun _ _ => inline))

lemma literal_strict {ch : Char} {a b : SurfPos} (h : GLit ch a b) : b.chars.length<a.chars.length := by
  cases h; simp
lemma strict_then {a b d : SurfPos} (h : b.chars.length<a.chars.length) (h' : LineSpan b d) :
    d.chars.length<a.chars.length := Nat.lt_of_le_of_lt h'.suffix.length_le h

lemma tag_strict {a b : SurfPos} (h : SCNsTagProperty a b) : b.chars.length<a.chars.length := by
  obtain ⟨pre,hp,_,hc⟩ := tag h
  have hcol := tag_col h
  rw [hp]; simp; omega
lemma anchor_strict {a b : SurfPos} (h : SCNsAnchorProperty a b) : b.chars.length<a.chars.length := by
  cases h with
  | mk _ _ _ hp _ =>
    have he := (gplus_suffix (fun _ _ h => gchar_suffix h) hp).length_le
    simp_all; omega
lemma alias_strict {a b : SurfPos} (h : SCNsAliasNode a b) : b.chars.length<a.chars.length := by
  cases h with
  | mk _ _ _ hp _ =>
    have he := (gplus_suffix (fun _ _ h => gchar_suffix h) hp).length_le
    simp_all; omega
lemma props_strict {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event}
    (h : TCNsProperties n c a b ev) (hc : KeyCtx c) : b.chars.length<a.chars.length := by
  cases h with
  | tagFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => exact tag_strict h1.1
    | some _ _ _ h =>
      cases h with | mk _ _ _ _ _ hs ha => exact strict_then (tag_strict h1.1) ((sep hc hs.1).trans (anchor ha.1))
  | anchorFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => exact anchor_strict h1.1
    | some _ _ _ h =>
      cases h with | mk _ _ _ _ _ hs ht => exact strict_then (anchor_strict h1.1) ((sep hc hs.1).trans (tag ht.1))

lemma sequence_strict {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} :
    TFlowSequence n c a b ev → KeyCtx c → b.chars.length<a.chars.length
  | .empty _ _ _ _ _ _ h0 h1 h2, hc => strict_then (literal_strict h0) ((optsep hc h1).trans (literal h2 rfl))
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hc => strict_then (literal_strict h0)
      (((optsep hc h1).trans (flowSeqEntries_line h2 (KeyCtx.child hc))).trans (literal h3 rfl))
lemma mapping_strict {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} :
    TFlowMapping n c a b ev → KeyCtx c → b.chars.length<a.chars.length
  | .empty _ _ _ _ _ _ h0 h1 h2, hc => strict_then (literal_strict h0) ((optsep hc h1).trans (literal h2 rfl))
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hc => strict_then (literal_strict h0)
      (((optsep hc h1).trans (flowMapEntries_line h2 (KeyCtx.child hc))).trans (literal h3 rfl))
lemma single_strict {n : Nat} {c : YamlContext} {a b : SurfPos} (h : SCSingleQuoted n c a b)
    (hc : KeyCtx c) : b.chars.length<a.chars.length := by
  cases h with
  | mk _ _ _ h1 h2 h3 =>
    rcases hc with rfl|rfl <;> exact strict_then (literal_strict h1) ((star h2 (fun _ _ => single_char)).trans (literal h3 rfl))
lemma double_strict {n : Nat} {c : YamlContext} {a b : SurfPos} (h : SCDoubleQuoted n c a b)
    (hc : KeyCtx c) : b.chars.length<a.chars.length := by
  cases h with
  | mk _ _ _ h1 h2 h3 =>
    rcases hc with rfl|rfl <;> exact strict_then (literal_strict h1) ((star h2 (fun _ _ => double_char)).trans (literal h3 rfl))
lemma flow_content_strict {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} :
    TFlowContent n c a b ev → KeyCtx c → b.chars.length<a.chars.length
  | .plain _ _ _ _ h0, _ => L4YAML.Tests.Guards.GrammarDocumentEndCut.plain_strict_any h0
  | .flowSeq _ _ _ _ _ h0, hc => sequence_strict h0 hc
  | .flowMap _ _ _ _ _ h0, hc => mapping_strict h0 hc
  | .singleQ _ _ _ _ h0, hc => single_strict h0 hc
  | .doubleQ _ _ _ _ h0, hc => double_strict h0 hc
lemma flow_node_strict {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} :
    TFlowNode n c a b ev → KeyCtx c → b.chars.length<a.chars.length
  | .alias _ _ _ _ _ h0, _ => alias_strict h0.1
  | .content _ _ _ _ _ h0, hc => flow_content_strict h0 hc
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 _ h3, hc => strict_then (props_strict h0 hc)
      ((sep hc h1).trans (flowContent_line h3 hc))
  | .propsEmpty _ _ _ _ _ h0, hc => props_strict h0 hc

lemma implicit_key_strict {a b : SurfPos} {ev : List Event} (h : TImplicitKey a b ev) :
    b.chars.length<a.chars.length := by
  cases h with
  | jsonKey _ _ _ _ hn hs => exact strict_then (flow_node_strict hn (.inl rfl)) (opt hs (fun _ _ => inline))
  | yamlKey _ _ _ hp hs => exact strict_then (L4YAML.Tests.Guards.GrammarDocumentEndCut.plain_strict_any hp) (opt hs (fun _ _ => inline))

/-- The entire original implicit-key source produces exact native-colon
requirements without a separate supplied line, length or column premise. -/
lemma implicit_key_requirements {a b : SurfPos} {ev : List Event} (h : TImplicitKey a b ev) :
    KeyOneLine a b ∧ a.col≤b.col ∧ b.chars.length<a.chars.length :=
  ⟨(implicit_key_line h).keyLine,(implicit_key_line h).col,implicit_key_strict h⟩

lemma original_implicit_colon_grant {i : String} {s p t : ScannerState}
    {key q r : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hs : scanNextToken s=.ok (some t)) (hcorr : ScannerSurfCorr p q)
    (hz : p.flowLevel=0) (hl : GLit ':' q r) (hd : scanValue (adOf p)=.ok t)
    (ho : Active p key) (hkey : TImplicitKey key q ev) :
    NativeWarrant i t (.implicitValue key q) := by
  obtain ⟨hline,hcol,hspan⟩ := implicit_key_requirements hkey
  exact colon_from_origin path hp hs hcorr hz hl hd ho hcol hspan hline

end L4YAML.Tests.Guards.GrammarBlockKeySource
