module
public import L4YAML.Proofs.GrammarEquivalence.KeyProducerOrigin

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.KeySlot
open L4YAML.Proofs.CursorReplay
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.LineBoundClosure
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.PendingLineOrigin
open L4YAML.Tests.Guards.KeyProducerOrigin
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.ValueStampPersistence
open L4YAML.Tests.Guards.BlockStartOrigin
open L4YAML.Tests.Guards.BlockOpeningFollower
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.FlowPropertyTransport
namespace L4YAML.Tests.Guards.ExplicitLineClosure
set_option maxHeartbeats 5000000

lemma key_cursor {p q : ScannerState} (h : scanKey p = .ok q) (hpk : p.peek? = some '?') :
    q.line = p.line ∧ q.col = p.col+1 := by
  obtain ⟨m,hm,hl,hc,_,_⟩ := L4YAML.Proofs.ColFloor.scanKey_shape h
  have hmpk : m.peek? = some '?' := by
    rcases hm with rfl | rfl
    · rw [(L4YAML.Proofs.ColFloor.pushMappingIndent_cursor p _).2.2]; exact hpk
    · exact hpk
  have ⟨hml,hmc⟩ : m.line = p.line ∧ m.col = p.col := by
    rcases hm with rfl | rfl
    · exact ⟨(L4YAML.Proofs.ColFloor.pushMappingIndent_cursor p _).1,
        (L4YAML.Proofs.ColFloor.pushMappingIndent_cursor p _).2.1⟩
    · exact ⟨rfl,rfl⟩
  have hs := L4YAML.Proofs.ColFloor.emit_advance_cursor (t:=.key) hmpk (by decide)
  exact ⟨hl.trans (hs.1.trans hml),hc.trans (by rw [hs.2,hmc])⟩

lemma step_col_same {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (h : scanNextToken s = .ok (some q)) (hl : q.line = s.line) : s.col < q.col := by
  have path' : ScanPrefix input q := .step path h
  obtain ⟨a,ha⟩ := corr_of_prefix path
  obtain ⟨b,hb⟩ := corr_of_prefix path'
  have atS := at_of_corr (cursorInv_of_prefix path).1 ha (cursorInv_of_prefix path).2
  have atQ := at_of_corr (cursorInv_of_prefix path').1 hb (cursorInv_of_prefix path').2
  have hp := At.past atS atQ (scanNextToken_progress _ _ h)
  unfold Past at hp
  change s.line < q.line ∨ s.line = q.line ∧ s.col < q.col at hp
  omega

lemma tail_same_line {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (tail : Tail s q) (hl : q.line = s.line) : s.col ≤ q.col := by
  have mono (t : ScannerState) (ht : Tail s t) : s.line ≤ t.line ∧ ScanPrefix input t := by
    induction ht with
    | refl => exact ⟨Nat.le_refl _,path⟩
    | step _ h ih => exact ⟨Nat.le_trans ih.1 (step_line_le ih.2 h),.step ih.2 h⟩
  induction tail with
  | refl => exact Nat.le_refl _
  | @step a b ht h ih =>
    have hp := mono a ht
    have hle := step_line_le hp.2 h
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (step_col_same hp.2 h (by omega)))

lemma preprocess_col_same {s p : ScannerState} {c : Char}
    (h : scanNextToken_preprocess s = .ok (some (p,c))) (hl : p.line = s.line) : s.col ≤ p.col := by
  obtain ⟨u,k,hskip,hsave,hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have hlu : u.line = k.line := by
    rcases hu with rfl | rfl
    · rfl
    · exact unwindIndents_preserves_line _ _
  have hlk : k.line = s.line := by
    rw [←hlu,←hl,hsave,L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  have hge := L4YAML.Proofs.StaleCursorFloor.skipToContent_col_ge_of_line_eq hskip hlk
  have hcu : u.col = k.col := by
    rcases hu with rfl | rfl
    · rfl
    · exact L4YAML.Proofs.PreprocessIndentStable.unwindIndents_col _ _
  rw [hsave,L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_col,L4YAML.Proofs.PreprocessIndentStable.saveSimpleKey_col,hcu]
  exact hge


/-- A keyless explicit colon for an earlier-line key cannot have a
depth-zero key token already emitted on its own line. An implicit earlier
key would have stamped the line; an explicit earlier key would locate
every older pending mark at or left of that key, while the cursor has
strictly advanced beyond it. -/
lemma explicit_colon_no_prior_same_line_key {input : String} {s p q : ScannerState}
    {c : Char} {l j : Nat} {v : PT}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hdispatch : scanNextToken_dispatchBlockIndicators (adOf p) c = .ok (some q))
    (hf : p.inFlow = false)
    (he : (scanValueClearKey (adOf p)).explicitKeyLine = some l)
    (hc : ((adOf p).col : Int) = (scanValueClearKey (adOf p)).explicitKeyCol)
    (hl : l ≠ p.line)
    (hv : s.tokens[j]? = some v) (ht : v.val = .key)
    (hz : flowNesting s.tokens j = 0) :
    v.pos.line ≠ p.line := by
  intro hsame
  obtain ⟨a,r,b,d,ha,hstep,hp,hbv,htail,hrf,hcase⟩ := block_key_origin path hv ht hz
  have hbp : ScanPrefix input b := .step ha hstep
  have hadline : (adOf r).line = r.line := by unfold adOf; split <;> rfl
  have hadcol : (adOf r).col = r.col := by unfold adOf; split <;> rfl
  have hadflow : (adOf r).inFlow = false := by unfold adOf; split <;> exact hrf
  have hpeek := preprocess_peek_eq _ _ _ hp
  have hpge := preprocess_line_ge hpre
  have mono (t : ScannerState) (h : Tail b t) : b.line ≤ t.line ∧ ScanPrefix input t := by
    induction h with
    | refl => exact ⟨Nat.le_refl _,hbp⟩
    | step _ h ih => exact ⟨Nat.le_trans ih.1 (step_line_le ih.2 h),.step ih.2 h⟩
  have hbge := (mono s htail).1
  have hdf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hf
  have hdline : (adOf p).line = p.line := by unfold adOf; split <;> rfl
  rcases hcase with ⟨hd,hkey,hend,hpos⟩ | ⟨hd,hkey,hposs,hidx,hpos⟩
  · have hrpk : (adOf r).peek? = some '?' := by
      unfold adOf; split <;> exact hd ▸ hpeek
    have ⟨hbl,hbc⟩ := key_cursor hkey hrpk
    rw [hadline] at hbl
    rw [hadcol] at hbc
    have hvl : v.pos.line = r.line := congrArg YamlPos.line hpos
    have hvc : v.pos.col = r.col := congrArg YamlPos.col hpos
    have hbs : b.line = s.line := by omega
    have hsp : s.line = p.line := by omega
    have hpcol := preprocess_col_same hpre hsp.symm
    have hbcol := tail_same_line hbp htail hbs.symm
    obtain ⟨mi,e,hm,hmc⟩ := explicit_mark_at_colon path hpre hf he hc
    have hms := preprocess_marks hpre mi e l hm
    have hmb := earlier_mark_tail hbp htail hbs.symm hms (by rwa [hbl,←hvl,hsame])
    have howner := explicit_key_owner_at_preprocess ha hp hrf hkey
    have hi : b.currentIndent = (r.col : Int) := by simp [ScannerState.currentIndent,howner]
    have heMem : e ∈ b.indents := Array.mem_of_getElem? hmb.2.1
    have hS := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix hbp
    have hbound := hS.mono.le_currentIndent e heMem
    rw [hmc,hi] at hbound
    omega
  · have hpk : (adOf r).peek? = some ':' := by unfold adOf; split <;> exact hd ▸ hpeek
    have hbl := L4YAML.Proofs.ColFloor.scanValue_line hpk hkey
    rw [hadline] at hbl
    have hcl := scanValueClearKey_sameLine_reads (adOf r)
    have hval : scanValueValidate (scanValueClearKey (adOf r)) = .ok () := by
      unfold scanValue at hkey
      simp only [bind,Except.bind] at hkey
      split at hkey
      · contradiction
      · rename_i u hu; cases u; exact hu
    have hkl := L4YAML.Proofs.ColFloor.scanValueValidate_key_line hval
      (hcl.2.2.2.1.trans hadflow) hposs
    have hke := scanValueClearKey_keeps (adOf r) hposs
    have hadk : (adOf r).simpleKey = r.simpleKey := by unfold adOf; split <;> rfl
    rw [hke,hadk,hcl.2.1,hadline] at hkl
    have hvl : v.pos.line = r.line := by rw [hpos,hkl]
    have hbs : b.line = s.line := by omega
    have hsp : s.line = p.line := by omega
    have hstamp := resolved_value_stamp hkey hadflow hposs
    have hstamp' : b.implicitValueLine = some b.line := by rwa [hadline,←hbl] at hstamp
    have hst := stamp_tail_same_line hbp htail hbs.symm hstamp'
    have hkeep := preprocess_preserves_implicitValueLine _ _ _ hpre
    have hbad := (dispatchBlock_ok_sameLine_false hdispatch hdf).1
    rw [adOf_ivl,hkeep,hst,hdline,hsp] at hbad
    simp at hbad


open L4YAML.Proofs.DirectiveRuns
lemma value_dispatch_of_actual {s p q : ScannerState} {c : Char} {j : Nat} {v : PT}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (step : scanNextToken s = .ok (some q))
    (hscan : scanValue (adOf p) = .ok q)
    (hend : j+1 = q.tokens.size) (hqv : q.tokens[j]? = some v) (hvv : v.val = .value) :
    scanNextToken_dispatchBlockIndicators (adOf p) c = .ok (some q) := by
  obtain ⟨p',c',he,harms⟩ := step_arms step
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hsz := scanValue_adds_tokens _ _ hscan
  have hj : j < q.tokens.size := by omega
  have hv : q.tokens[j].val = .value := by
    rw [Array.getElem?_eq_getElem hj] at hqv
    rw [Option.some.inj hqv,hvv]
  have hlo : (adOf p).tokens.size ≤ j := by omega
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · exact (structural_no_value hstr (by rwa [hadt] at hlo) hj hv).elim
  · obtain ⟨t,ht,hm⟩ := flow_push_mark hflow
    have hn : ∀ u ∈ [t], u ≠ .value := by
      intro u hu he
      obtain rfl : u = t := by simpa using hu
      rw [he] at hm
      simp [L4YAML.Proofs.FlowReplay.isBracket] at hm
    exact (append_no_value ht hn hlo hj hv).elim
  · exact hblock
  · obtain ⟨t,ht,hplain⟩ := L4YAML.Proofs.FlowReplay.dispatchContent_pushPlain (adOf p) c q hcontent
    have hn : ∀ u ∈ [t], u ≠ .value := by
      intro u hu he
      obtain rfl : u = t := by simpa using hu
      rw [he] at hplain
      cases hplain
    exact (append_no_value ht hn hlo hj hv).elim

/-- Universal completion of the same-line block opening coordinate leg:
a depth-zero key on a value's line cannot occur anywhere before that
value when the value is immediately followed by a same-line block start.
No parser reachability restriction is needed for this stronger result. -/
lemma no_same_line_key_before_block_value {input : String} {ts : Array PT}
    (h : scanFiltered input = .ok ts)
    {k i : Nat} (hk : k < i) (hi : i+1 < ts.size)
    (hkey : (ts[k]'(by omega)).val = .key) (hzK : flowNesting ts k = 0)
    (hv : (ts[i]'(by omega)).val = .value) (hz : flowNesting ts i = 0)
    (hs : IsStart ts[i+1].val)
    (hl : (ts[i]'(by omega)).pos.line = ts[i+1].pos.line) :
    (ts[k]'(by omega)).pos.line ≠ ts[i+1].pos.line := by
  intro hsame
  obtain ⟨raw,j,v,s,p,q,c,end_,l,hraw,hts,hsite,hrawv,hvv,path,step,hpre,hc,hscan,hf,hend,hqv,htail,hpref,hn,he,hlv,hce⟩ :=
    same_line_block_value_explicit h hi hv hz hs hl
  have hk' : k < (raw.filter keep).size := by rw [←hts]; omega
  obtain ⟨r,hr⟩ := filter_site raw k hk'
  have hrj : r < j := by
    have hc1 := hr.2.2.2.1
    have hc2 := hsite.2.2.2.1
    by_cases hle : j ≤ r
    · have hm := L4YAML.Tests.Guards.FlowFollowTransport.count_mono raw.toList keep hle
      omega
    · omega
  have hrv := hr.1
  have hrEq := hr.2.1
  rw [←hts,getElem!_pos ts k (by omega : k < ts.size),getElem!_pos raw r hrv] at hrEq
  have hkeyraw : raw[r].val = .key := by rwa [←hrEq]
  have hvEq := hsite.2.1
  rw [←hts,getElem!_pos ts i (by omega : i < ts.size),getElem!_pos raw j hsite.1] at hvEq
  rw [Array.getElem?_eq_getElem hsite.1] at hrawv
  have hve := Option.some.inj hrawv
  have hlines : raw[r].pos.line = v.pos.line := by rw [←hrEq,hsame,←hl,hvEq,hve]
  have hqpath : ScanPrefix input q := .step path step
  have hfr := value_receipt_frozen path hpre hf hscan
  obtain ⟨hEndPath,hfEnd,heq⟩ := frozen_tail hqpath htail hfr
  -- The successful value freezes the raw prefix. Consequently the earlier
  -- key was already present in q and is identical to the final raw key.
  have hqk : r < q.tokens.size := by omega
  have hqe : q.tokens[r]? = some raw[r] := by
    have hrEnd : r < end_.tokens.size := by have := hfEnd.1; omega
    have hEnd := List.prefix_iff_getElem?.mp hpref r (by simpa using hrEnd)
    rw [Array.getElem?_toList,Array.getElem?_eq_getElem hrv] at hEnd
    rw [←heq r hqk,Array.getElem?_eq_getElem hrEnd]
    exact hEnd.symm
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hqkey : q.tokens[r].val = .key := by
    rw [Array.getElem?_eq_getElem hqk] at hqe
    rw [Option.some.inj hqe,hkeyraw]
  have hpr : r < p.tokens.size := by
    by_cases hpr : r < p.tokens.size
    · exact hpr
    · have hh : (adOf p).tokens.size ≤ r := by rw [hadt]; omega
      exact (value_no_append_key hscan hh hqk hqkey).elim
  have hpe : p.tokens[r]? = some raw[r] := by
    have hh : r < (adOf p).tokens.size := by rwa [hadt]
    have hkeep := cleared_value_old hscan hn hh
    rw [hadt] at hkeep
    exact hkeep.symm.trans hqe
  obtain ⟨p',c',n,hpre',hP,hD⟩ := actual_halves path step
  rw [hpre] at hpre'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj hpre' |> Option.some.inj)
  have hsr : r < s.tokens.size := by
    by_cases hsr : r < s.tokens.size
    · exact hsr
    · obtain ⟨t,he,hvv,_⟩ := hP.mid (by omega) hpr
      have h_eq := Option.some.inj (he.symm.trans hpe)
      rw [←h_eq] at hkeyraw
      rcases hvv with hvv | hvv <;> rw [hvv] at hkeyraw <;> cases hkeyraw
  have hse : s.tokens[r]? = some raw[r] := (hP.old r hsr).symm.trans hpe
  have hrDepth := depth_kept (depth_trans (step_depth path step)
    (depth_trans (tail_depth hqpath htail).2 (prefix_depth hpref))) r (by omega)
  have hzS : flowNesting s.tokens r = 0 := by
    rw [←hrDepth,←hr.2.2.2.2,←hts]
    exact hzK
  have hline : v.pos.line = p.line := by
    have hpPeek := preprocess_peek_eq _ _ _ hpre
    have hadPk : (adOf p).peek? = some ':' := by unfold adOf; split <;> exact hc ▸ hpPeek
    have hb : q.tokens.back? = some v := by
      rw [Array.back?_eq_getElem?,show q.tokens.size-1 = j by omega]; exact hqv
    rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ hscan] at hb
    simp [ScannerState.emit,Array.back?_push] at hb
    rw [←hb]
    change (scanValuePrepare (scanValueClearKey (adOf p))).line = p.line
    rw [(L4YAML.Proofs.ColFloor.scanValuePrepare_fields _).1,
      (scanValueClearKey_sameLine_reads (adOf p)).2.1]
    unfold adOf; split <;> rfl
  have hdc := value_dispatch_of_actual hpre step hscan hend hqv hvv
  have hadc : (adOf p).col = p.col := by unfold adOf; split <;> rfl
  exact explicit_colon_no_prior_same_line_key path hpre hdc hf he hce
    (by rwa [←hline]) hse hkeyraw hzS (hlines.trans hline)


open L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Tests.Guards.ParserFloor
open L4YAML.Tests.Guards.EntrySiteClosure
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.KeySiteCoordinateReduction

/-- The block-head component of KeyValueSites is now universally paid
for every successful scanned input and every actual parsed key. -/
lemma block_head_universal {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) (p q : ParseState) (fuel : Nat) (key : YamlValue)
    (ht : p.tokens = ts) (hp : p.peek? = some .key) (hz : flowNesting ts p.pos = 0)
    (h : (if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)) = .ok (key,q))
    (hv : q.peek? = some .value) :
    BlockHeadOK q.advance (keyHas p) (p.peekPos?.getD {offset:=0,line:=0,col:=0}).line := by
  intro _ hb he
  obtain ⟨hqt,hpq,hzq⟩ := key_span ht hp hz h
  have hpi := pos_lt_of_peek hp
  have hqi := pos_lt_of_peek hv
  have hri : q.advance.pos < q.advance.tokens.size := by
    rcases hb with hb | hb <;> exact pos_lt_of_peek hb
  have hri' : q.pos+1 < ts.size := by simpa [ParseState.advance,hqt] using hri
  have hpkey : (ts[p.pos]'(by omega)).val = .key := by
    simpa [←ht] using peek_val hp
  have hqval : (ts[q.pos]'(by omega)).val = .value := by
    simpa [←hqt] using peek_val hv
  have hstart : IsStart ts[q.pos+1].val := by
    rcases hb with hb | hb
    · left; simpa [ParseState.advance,hqt] using peek_val hb
    · right; simpa [ParseState.advance,hqt] using peek_val hb
  have hkl : (p.peekPos?.getD {offset:=0,line:=0,col:=0}).line = ts[p.pos].pos.line := by
    rw [peekPos_eq hpi]; simpa [ht]
  have hrl : (q.advance.peekPos?.getD {offset:=0,line:=0,col:=0}).line = ts[q.pos+1].pos.line := by
    rw [peekPos_eq hri]; simpa [ParseState.advance,hqt]
  have hord := ordered_filtered hs
  have h1 : ts[p.pos].pos.line ≤ ts[q.pos].pos.line := ordered_get hord (by omega) (by omega) (by omega)
  have h2 : ts[q.pos].pos.line ≤ ts[q.pos+1].pos.line := ordered_get hord (by omega) hri' (by omega)
  have hsame : ts[q.pos].pos.line = ts[q.pos+1].pos.line := by rw [hkl,hrl] at he; omega
  exact no_same_line_key_before_block_value hs hpq hri' hpkey hz hqval hzq hstart hsame (by omega)

end L4YAML.Tests.Guards.ExplicitLineClosure
