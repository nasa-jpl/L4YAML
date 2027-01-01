module
public import L4YAML.Proofs.GrammarEquivalence.DocumentRaised
public import L4YAML.Proofs.GrammarEquivalence.S0Closure
public import L4YAML.Proofs.GrammarEquivalence.EntrySiteClosure
public import L4YAML.Proofs.GrammarEquivalence.IffGapCensus

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.TokenParser L4YAML.Scanner
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.NodeWalk
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.EntrySiteClosure
namespace L4YAML.Tests.Guards.TrailingFrontier
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
abbrev Toks := L4YAML.Proofs.TokenGrammar.Toks
def keyHas (p : ParseState) : Bool :=
  match p.advance.peek? with
  | some .value | some .blockEnd => false
  | _ => true

/-- The two exact mapping-entry site facts still needed from the scanner.
The key is the one the parser actually read, not an arbitrary earlier key. -/
def KeyValueSites (ts : Toks) : Prop :=
  ∀ (p : ParseState) (fuel : Nat) (key : YamlValue) (q : ParseState),
    p.tokens = ts → p.peek? = some .key → flowNesting ts p.pos = 0 →
    (if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)) = .ok (key,q) →
    q.peek? = some .value →
    PropHeadOK q.advance (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col ∧
    BlockHeadOK q.advance (keyHas p) (p.peekPos?.getD {offset:=0,line:=0,col:=0}).line

/-- Scanner-side block mapping starts are outside flow. -/
def BlockOpenAtTop (ts : Toks) : Prop :=
  ∀ p : ParseState, p.tokens = ts → p.peek? = some .blockMappingStart → flowNesting ts p.pos = 0

/-- The parser-facing normal return from entry value has the same array. -/
lemma entry_k {ts : Toks} {fuel : Nat}
    (node : ∀ p : ParseState, K ts p → Ok 30 (K ts) (parseNode p fuel))
    (p : ParseState) (hp : K ts p) (khc : Bool) (kl kc : Nat)
    (hprop : p.peek? = some .value → PropHeadOK p.advance kc)
    (hblock : p.peek? = some .value → BlockHeadOK p.advance khc kl) :
    Ok 30 (K ts) (parseBlockMappingEntryValue p fuel khc kl kc) := by
  refine ⟨entry_safe p fuel khc kl kc (fun q hq => (node q (hq.trans hp)).err) hprop hblock,?_⟩
  intro a ha
  rcases a with ⟨v,q⟩
  have cf := parseBlockMappingEntryValue_cf (parseNode_cf_all fuel) _ _ (Nat.le_refl _) _ _ _ _ _ ha
  exact cf.1.trans hp

def keyLabel (idx : Nat) (key : YamlValue) : String :=
  match key with | .scalar s => s.content | _ => s!"{idx}"

lemma key_entry_k {ts : Toks} {fuel : Nat}
    (node : ∀ p : ParseState, K ts p → Ok 30 (K ts) (parseNode p fuel))
    (sites : KeyValueSites ts) (p : ParseState) (idx : Nat)
    (hk : p.peek? = some .key) (hp : K ts p) (hz : flowNesting ts p.pos = 0) :
    Ok 30 (K ts) (handleBlockMappingKeyEntry p fuel idx) := by
  unfold handleBlockMappingKeyEntry
  change Ok 30 (K ts) (do
    let (key,q) ← if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)
    let keyContent := keyLabel idx key
    let savedPath := q.currentPath
    let q' := {q with currentPath := savedPath.push (.key keyContent)}
    let (val,r) ← parseBlockMappingEntryValue q' fuel (keyHas p)
      (p.peekPos?.getD {offset:=0,line:=0,col:=0}).line
      (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col
    .ok (key,val,{r with currentPath := savedPath}))

  have finish (key : YamlValue) (q : ParseState)
      (ha : (if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)) = .ok (key,q))
      (haK : K ts q) : Ok 30 (K ts) (do
        let keyContent := keyLabel idx key
        let savedPath := q.currentPath
        let q' := {q with currentPath := savedPath.push (.key keyContent)}
        let (val,r) ← parseBlockMappingEntryValue q' fuel (keyHas p)
          (p.peekPos?.getD {offset:=0,line:=0,col:=0}).line
          (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col
        .ok (key,val,{r with currentPath := savedPath})) := by
    refine ok_bindK (α := YamlValue × ParseState) ts ?_ ?_
    · refine entry_k node {q with currentPath := q.currentPath.push (.key (keyLabel idx key))} (by exact haK) _ _ _ ?_ ?_
      · intro hv
        exact (sites p fuel key q hp hk hz ha hv).1
      · intro hv
        exact (sites p fuel key q hp hk hz ha hv).2
    · intro a ha haK
      exact ok_ok haK
  dsimp only []
  split
  · rename_i hkc
    refine ok_bindK (α := YamlValue × ParseState) ts (node _ hp) ?_
    intro a ha haK
    rcases a with ⟨key,q⟩
    dsimp only []
    exact finish key q (by simpa [hkc] using ha) haK
  · rename_i hkc
    exact finish emptyNode p.advance (by simp [hkc]) hp

lemma props_ok30 {ps : ParseState} {ts : Toks} (ht : ps.tokens = ts) :
    Ok 30 (K ts) (parseNodeProperties ps) := by
  have h : Ok 30 (fun _ => True) (parseNodeProperties ps) := by
    unfold parseNodeProperties; dokw0 ts
    all_goals dsimp only []
    all_goals dokw0 ts
  exact ⟨h.err, fun a ha => (parseNodeProperties_tokens ps a.1 a.2 ha).trans ht⟩

lemma val_ok30 {input : String} {ts : Toks} {p q : ParseState} {props : NodeProperties}
    (hs : scanFiltered input = .ok ts) (ht : p.tokens = ts)
    (hp : parseNodeProperties p = .ok (props,q)) : Ok 30 (fun _ => True) (validateNodeProps q p.pos props) :=
  ⟨fun e he => S0Closure.validate_no30 hs ht hp e he,fun _ _ => trivial⟩

macro "tokcarry30" : tactic => `(tactic| first
  | assumption
  | (simp only [K, Last.st, id, tryConsume_tokens, ParseState.advance, applyNodeFinalization_tokens] at *; assumption)
  | ktok)

macro "dokw30" ts:ident : tactic => `(tactic| (
  repeat' first
    | dok_have $ts
    | ((with_reducible refine ok_ok ?_) <;> first | tokcarry30 | (simp only [K,Last.st,id] at *; rw [applyNodeFinalization_tokens]; assumption))
    | ((with_reducible refine ok_pure ?_) <;> tokcarry30)
    | ((with_reducible refine ok_err ?_) <;> walk_ne)
    | ((with_reducible refine ok_throw ?_) <;> walk_ne)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (apply_assumption <;> first | assumption | tokcarry30)
    | ((with_reducible refine props_ok30 ?_) <;> tokcarry30)
    | (with_reducible refine val_ok30 ‹scanFiltered _ = .ok $ts› ?_ ‹_› <;> tokcarry30)
    | ((with_reducible refine @ok_bindK _ _ _ ?inst $ts _ _ _ ?_ ?_); case inst => infer_instance)
    | (with_reducible refine ok_bind (Q' := fun _ => True) ?_ ?_)
    | (with_reducible apply ok_forIn)
    | intro _
    | (dsimp only [])
    | split))

variable {ts : Toks} {input : String}
structure AllTrailingOk (ts : Toks) (fuel : Nat) : Prop where
  node : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseNode ps fuel)
  content : ∀ (ps : ParseState) props b, ps.tokens = ts → Ok 30 (K ts) (parseNodeContent ps fuel props b)
  bseq : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseBlockSequence ps fuel)
  bseqLoop : ∀ (ps : ParseState) items, ps.tokens = ts → Ok 30 (K ts) (parseBlockSequenceLoop ps fuel items)
  iseq : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseImplicitBlockSequence ps fuel)
  iseqLoop : ∀ (ps : ParseState) items, ps.tokens = ts → Ok 30 (K ts) (parseImplicitBlockSequenceLoop ps fuel items)
  bmap : ∀ (ps : ParseState), ps.peek? = some .blockMappingStart → ps.tokens = ts → Ok 30 (K ts) (parseBlockMapping ps fuel)
  keyEntry : ∀ (ps : ParseState) i, ps.peek? = some .key → ps.tokens = ts → flowNesting ts ps.pos = 0 → Ok 30 (K ts) (handleBlockMappingKeyEntry ps fuel i)
  valueEntry : ∀ (ps : ParseState) i, ps.tokens = ts → Ok 30 (K ts) (handleBlockMappingValueEntry ps fuel i)
  bmapLoop : ∀ (ps : ParseState) pairs, ps.tokens = ts → flowNesting ts ps.pos = 0 → Ok 30 (K ts) (parseBlockMappingLoop ps fuel pairs)
  fseq : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseFlowSequence ps fuel)
  fseqLoop : ∀ (ps : ParseState) items, ps.tokens = ts → Ok 30 (K ts) (parseFlowSequenceLoop ps fuel items)
  fmap : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseFlowMapping ps fuel)
  fmapValue : ∀ (ps : ParseState) p key, ps.tokens = ts → Ok 30 (K ts) (parseFlowMappingValue ps fuel p key)
  explicitKey : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseExplicitKey ps fuel)
  fmapLoop : ∀ (ps : ParseState) pairs, ps.tokens = ts → Ok 30 (K ts) (parseFlowMappingLoop ps fuel pairs)
  single : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseSinglePairMapping ps fuel)

/-! The six functions that pass their fuel on unchanged: from their callees at the same fuel. -/

lemma content_ok {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseBlockSequence ps fuel)) (_ : ∀ (ps : ParseState), ps.peek? = some .blockMappingStart → ps.tokens = ts → Ok 30 (K ts) (parseBlockMapping ps fuel)) (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseImplicitBlockSequence ps fuel)) (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseFlowSequence ps fuel)) (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseFlowMapping ps fuel)) :
    ∀ (ps : ParseState) props b, ps.tokens = ts → Ok 30 (K ts) (parseNodeContent ps fuel props b) := by
  intros; unfold parseNodeContent; dokw30 ts
lemma keyEntry_ok {ts : Toks} {fuel : Nat}
    (sites : KeyValueSites ts) (node : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState) i, ps.peek? = some .key → ps.tokens = ts → flowNesting ts ps.pos = 0 → Ok 30 (K ts) (handleBlockMappingKeyEntry ps fuel i) := by
  intro p idx hk hp hz
  exact key_entry_k node sites p idx hk hp hz
lemma valueEntry_ok {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState) i, ps.tokens = ts → Ok 30 (K ts) (handleBlockMappingValueEntry ps fuel i) := by
  intros; unfold handleBlockMappingValueEntry; dokw30 ts
lemma fmapValue_ok {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState) p key, ps.tokens = ts → Ok 30 (K ts) (parseFlowMappingValue ps fuel p key) := by
  intros; unfold parseFlowMappingValue; dokw30 ts
lemma explicitKey_ok {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseExplicitKey ps fuel) := by
  intros; unfold parseExplicitKey; dokw30 ts

/-- The joint induction on fuel. -/
lemma all_ok (hs : scanFiltered input = .ok ts) (sites : KeyValueSites ts) (blockTop : BlockOpenAtTop ts) : ∀ fuel, AllTrailingOk ts fuel := by
  intro fuel
  induction fuel with
  | zero =>
    have node : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseNode ps 0) := by
      intros; unfold parseNode; dokw30 ts
    have bseq : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseBlockSequence ps 0) := by
      intros; unfold parseBlockSequence; dokw30 ts
    have iseq : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseImplicitBlockSequence ps 0) := by
      intros; unfold parseImplicitBlockSequence; dokw30 ts
    have bmap : ∀ (ps : ParseState), ps.peek? = some .blockMappingStart → ps.tokens = ts → Ok 30 (K ts) (parseBlockMapping ps 0) := by
      intros; unfold parseBlockMapping; dokw30 ts
    have fseq : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseFlowSequence ps 0) := by
      intros; unfold parseFlowSequence; dokw30 ts
    have fmap : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseFlowMapping ps 0) := by
      intros; unfold parseFlowMapping; dokw30 ts
    exact
      { node, bseq, iseq, bmap, fseq, fmap
        content := content_ok bseq bmap iseq fseq fmap
        keyEntry := keyEntry_ok sites node
        valueEntry := valueEntry_ok node
        fmapValue := fmapValue_ok node
        explicitKey := explicitKey_ok node
        bseqLoop := by intros; unfold parseBlockSequenceLoop; dokw30 ts
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; dokw30 ts
        bmapLoop := by intros; unfold parseBlockMappingLoop; dokw30 ts
        fseqLoop := by intros; unfold parseFlowSequenceLoop; dokw30 ts
        fmapLoop := by intros; unfold parseFlowMappingLoop; dokw30 ts
        single := by intros; unfold parseSinglePairMapping; dokw30 ts }
  | succ n ih =>
    have n_node := ih.node
    have n_content := ih.content
    have n_bseqLoop := ih.bseqLoop
    have n_iseqLoop := ih.iseqLoop
    have n_keyEntry := ih.keyEntry
    have n_valueEntry := ih.valueEntry
    have n_bmapLoop := ih.bmapLoop
    have n_fseqLoop := ih.fseqLoop
    have n_fmapValue := ih.fmapValue
    have n_explicitKey := ih.explicitKey
    have n_fmapLoop := ih.fmapLoop
    have n_single := ih.single
    have node : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseNode ps (n + 1)) := by
      intros; unfold parseNode; dokw30 ts
    have bseq : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseBlockSequence ps (n + 1)) := by
      intros; unfold parseBlockSequence; dokw30 ts
    have iseq : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseImplicitBlockSequence ps (n + 1)) := by
      intros; unfold parseImplicitBlockSequence; dokw30 ts
    have bmap : ∀ (ps : ParseState), ps.peek? = some .blockMappingStart → ps.tokens = ts → Ok 30 (K ts) (parseBlockMapping ps (n + 1)) := by
      intro ps hpk ht
      have hz := blockTop ps ht hpk
      have hza : flowNesting ts ps.advance.pos = 0 :=
        (advance_preserves_flowNesting ts ps hpk ht (by nofun) (by nofun) (by nofun) (by nofun)).trans hz
      unfold parseBlockMapping
      refine ok_bindK ts (n_bmapLoop ps.advance #[] ht hza) ?_
      intro a ha htA
      rcases a with ⟨pairs,p⟩
      dsimp only []
      split <;> exact ok_ok htA
    have fseq : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseFlowSequence ps (n + 1)) := by
      intros; unfold parseFlowSequence; dokw30 ts
    have fmap : ∀ (ps : ParseState), ps.tokens = ts → Ok 30 (K ts) (parseFlowMapping ps (n + 1)) := by
      intros; unfold parseFlowMapping; dokw30 ts
    exact
      { node, bseq, iseq, bmap, fseq, fmap
        content := content_ok bseq bmap iseq fseq fmap
        keyEntry := keyEntry_ok sites node
        valueEntry := valueEntry_ok node
        fmapValue := fmapValue_ok node
        explicitKey := explicitKey_ok node
        bseqLoop := by intros; unfold parseBlockSequenceLoop; dokw30 ts
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; dokw30 ts
        bmapLoop := by
          intro ps pairs ht hz
          unfold parseBlockMappingLoop
          split
          · rename_i hkey
            refine ok_bindK ts (n_keyEntry ps pairs.size hkey ht hz) ?_
            intro a ha htA
            rcases a with ⟨key,val,q⟩
            have hwb := handleBlockMappingKeyEntry_wb ts n n (Nat.le_refl _) (parseNode_wb_all ts (scan_flow_aware_psv input ts hs) (scan_flow_brackets_matched input ts hs) n) ps pairs.size (key,val,q) ht hkey ha
            exact n_bmapLoop q (pairs.push (key,val)) htA (hwb.2.2.2.2.1.trans hz)
          · rename_i hkey hval
            refine ok_bindK ts (n_valueEntry ps pairs.size ht) ?_
            intro a ha htA
            rcases a with ⟨val,q⟩
            have hwb := handleBlockMappingValueEntry_wb ts n n (Nat.le_refl _) (parseNode_wb_all ts (scan_flow_aware_psv input ts hs) (scan_flow_brackets_matched input ts hs) n) ps pairs.size (val,q) ht hval ha
            exact n_bmapLoop q (pairs.push (emptyNode,val)) htA (hwb.2.2.1.trans hz)
          · exact ok_ok ht
        fseqLoop := by intros; unfold parseFlowSequenceLoop; dokw30 ts
        fmapLoop := by intros; unfold parseFlowMappingLoop; dokw30 ts
        single := by intros; unfold parseSinglePairMapping; dokw30 ts }

lemma prepare_ok30 (p : ParseState) (ht : p.tokens = ts) :
    Ok 30 (K ts) (prepareDocumentState p) := by
  have he : Ok 30 (fun _ => True) (prepareDocumentState p) := by
    unfold prepareDocumentState
    dokw30 ts
  exact ⟨he.err,fun a ha => (prepareDocumentState_tokens_preserved p a.1 a.2 ha).trans ht⟩

lemma doc_ok30 (hs : scanFiltered input = .ok ts) (sites : KeyValueSites ts) (blockTop : BlockOpenAtTop ts)
    (p : ParseState) (ht : p.tokens = ts) : Ok 30 (K ts) (parseDocument p) := by
  unfold parseDocument
  refine ok_bindK (α := Array Directive × ParseState) ts (prepare_ok30 p ht) ?_
  intro a ha htA
  rcases a with ⟨dirs,q⟩
  dsimp only []
  have hnode := (all_ok hs sites blockTop (4*q.tokens.size+4)).node
  dokw30 ts

def Reset (p : ParseState) : ParseState :=
  {p with anchors := #[], anchorIndex := .empty, declaredAnchors := #[], declaredIndex := .empty,
          nodePositions := #[], currentPath := #[]}

/-- The document loop's reached states, not arbitrary positions inside a
token array. Each successor corresponds to an actual successful loop body. -/
inductive StreamReach (ts : Toks) (track : Bool) : ParseState → Array YamlDocument → StreamState → Prop where
  | seed {p : ParseState} :
      ({tokens := ts, trackPositions := track} : ParseState).expect .streamStart "STREAM-START" = .ok p →
      StreamReach ts track p #[] .initial
  | suffix {p : ParseState} {docs : Array YamlDocument} {st : StreamState} :
      StreamReach ts track p docs st → p.peek? = some .documentEnd →
      StreamReach ts track (p.tryConsume .documentEnd).2 docs .afterDocumentEnd
  | doc {p q : ParseState} {docs : Array YamlDocument} {st : StreamState} {t : YamlToken} {d : YamlDocument} :
      StreamReach ts track p docs st → p.peek? = some t → t ≠ .streamEnd → t ≠ .documentEnd →
      st.validNextToken t = true → parseDocument p = .ok (d,q) →
      ((Reset q).tryConsume .documentEnd).2.pos ≠ p.pos →
      StreamReach ts track ((Reset q).tryConsume .documentEnd).2 (docs.push d)
        (if ((Reset q).tryConsume .documentEnd).1 then .afterDocumentEnd else .afterDocument)

/-- S3: a reached document that parses successfully makes progress. -/
def DocumentProgress (ts : Toks) : Prop :=
  ∀ track p docs st t d q, StreamReach ts track p docs st →
    p.peek? = some t → t ≠ .streamEnd → t ≠ .documentEnd →
    st.validNextToken t = true → parseDocument p = .ok (d,q) →
    ((Reset q).tryConsume .documentEnd).2.pos ≠ p.pos

/-- The shape.36 site's exact premise, using the same reached states. -/
def DocumentStartOK (ts : Toks) : Prop :=
  ∀ track p docs st t, StreamReach ts track p docs st →
    p.peek? = some t → t ≠ .streamEnd → t ≠ .documentEnd → st.validNextToken t = true

lemma streamLoop_ok30 {input : String} {ts : Toks} {track : Bool}
    (hs : scanFiltered input = .ok ts) (sites : KeyValueSites ts) (blockTop : BlockOpenAtTop ts) (prog : DocumentProgress ts)
    (p : ParseState) (docs : Array YamlDocument) (st : StreamState) (fuel : Nat)
    (ht : p.tokens = ts) (hr : StreamReach ts track p docs st)
    (e : ScanError) (he : parseStreamLoop p docs st fuel = .error e) : e.ctorIdx ≠ 30 := by
  induction fuel generalizing p docs st with
  | zero => unfold parseStreamLoop at he; cases he
  | succ k ih =>
    unfold parseStreamLoop at he
    split at he
    · cases he
    · cases he
    · rename_i hp
      rw [tryConsume_of_peek p _ hp] at he
      dsimp only [] at he
      have hreach := StreamReach.suffix hr hp
      rw [tryConsume_of_peek p _ hp] at hreach
      exact ih _ _ _ (by exact ht : p.advance.tokens = ts) hreach he
    · rename_i t hnotEnd hnotDoc hp
      split at he
      · cases he; exact Nat.ne_of_beq_eq_false rfl
      · rename_i hv
        have hv' : st.validNextToken t = true := by cases h : st.validNextToken t <;> simp_all
        have hd := doc_ok30 hs sites blockTop p ht
        generalize hdoc : parseDocument p = pr at he
        rcases pr with err | ⟨d,q⟩
        · cases he; exact hd.err _ hdoc
        · have htk : q.tokens = ts := hd.post (d,q) hdoc
          have hprog := prog track p docs st t d q hr hp hnotEnd hnotDoc hv' hdoc
          dsimp only [] at he
          split at he
          · rename_i hno
            exfalso
            apply hprog
            exact eq_of_beq hno
          · have hreach := StreamReach.doc hr hp hnotEnd hnotDoc hv' hdoc hprog
            have ht' : ((Reset q).tryConsume .documentEnd).2.tokens = ts := by
              rw [tryConsume_tokens]
              exact htk
            exact ih _ _ _ ht' hreach he

lemma parser_ok30 {input : String} {ts : Toks} (hs : scanFiltered input = .ok ts)
    (sites : KeyValueSites ts) (blockTop : BlockOpenAtTop ts) (prog : DocumentProgress ts)
    (track : Bool) (e : ScanError) (he : parseStream ts track = .error e) : e.ctorIdx ≠ 30 := by
  unfold parseStream at he
  simp only [bind,Except.bind] at he
  generalize hex : ({tokens := ts,trackPositions := track} : ParseState).expect .streamStart "STREAM-START" = r at he
  rcases r with err | p
  · cases he
    unfold ParseState.expect at hex
    repeat' split at hex
    all_goals first | (cases hex; exact Nat.ne_of_beq_eq_false rfl) | contradiction
  · have ht := (L4YAML.Proofs.ParserWellBehaved.expect_tokens _ _ _ _ hex)
    exact streamLoop_ok30 hs sites blockTop prog p #[] .initial ts.size ht (.seed hex) e he

lemma shape30_from_sites
    (hsite : ∀ input ts, scanFiltered input = .ok ts → KeyValueSites ts)
    (hblock : ∀ input ts, scanFiltered input = .ok ts → BlockOpenAtTop ts)
    (hprog : ∀ input ts, scanFiltered input = .ok ts → DocumentProgress ts) : ShapeAt 30 :=
  fun _input _ts e hs hp he => (parser_ok30 hs (hsite _ _ hs) (hblock _ _ hs) (hprog _ _ hs) false e hp he).elim

/-- The only producer of invalidBareDocument is the stream-boundary decision. -/
lemma document_no36 (p : ParseState) (e : ScanError)
    (he : parseDocument p = .error e) : e.ctorIdx ≠ 36 := by
  have h := (L4YAML.Tests.Guards.DocumentRaised.parseDocument_ok p).ok e he
  cases e <;> simp_all [L4YAML.Tests.Guards.DocumentRaised.Raised, ScanError.ctorIdx]

lemma streamLoop_ok36 {ts : Toks} {track : Bool}
    (starts : DocumentStartOK ts)
    (p : ParseState) (docs : Array YamlDocument) (st : StreamState) (fuel : Nat)
    (hr : StreamReach ts track p docs st)
    (e : ScanError) (he : parseStreamLoop p docs st fuel = .error e) : e.ctorIdx ≠ 36 := by
  induction fuel generalizing p docs st with
  | zero => unfold parseStreamLoop at he; cases he
  | succ k ih =>
    unfold parseStreamLoop at he
    split at he
    · cases he
    · cases he
    · rename_i hp
      rw [tryConsume_of_peek p _ hp] at he
      dsimp only [] at he
      have hreach := StreamReach.suffix hr hp
      rw [tryConsume_of_peek p _ hp] at hreach
      exact ih _ _ _ hreach he
    · rename_i t hnotEnd hnotDoc hp
      have hv := starts track p docs st t hr hp hnotEnd hnotDoc
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
      generalize hdoc : parseDocument p = pr at he
      rcases pr with err | ⟨d,q⟩
      · cases he; exact document_no36 p _ hdoc
      · dsimp only [] at he
        split at he
        · cases he; exact Nat.ne_of_beq_eq_false rfl
        · rename_i hno
          have hprog : ((Reset q).tryConsume .documentEnd).2.pos ≠ p.pos := by
            intro h
            apply hno
            exact beq_iff_eq.mpr h
          exact ih _ _ _ (StreamReach.doc hr hp hnotEnd hnotDoc hv hdoc hprog) he

lemma parser_ok36 {ts : Toks} (starts : DocumentStartOK ts)
    (track : Bool) (e : ScanError) (he : parseStream ts track = .error e) : e.ctorIdx ≠ 36 := by
  unfold parseStream at he
  simp only [bind,Except.bind] at he
  generalize hex : ({tokens := ts,trackPositions := track} : ParseState).expect .streamStart "STREAM-START" = r at he
  rcases r with err | p
  · cases he
    unfold ParseState.expect at hex
    repeat' split at hex
    all_goals first | (cases hex; exact Nat.ne_of_beq_eq_false rfl) | contradiction
  · exact streamLoop_ok36 starts p #[] .initial ts.size (.seed hex) e he

lemma shape36_from_start
    (hstart : ∀ input ts, scanFiltered input = .ok ts → DocumentStartOK ts) : ShapeAt 36 :=
  fun _input _ts e hs hp he => (parser_ok36 (hstart _ _ hs) false e hp he).elim


end L4YAML.Tests.Guards.TrailingFrontier
