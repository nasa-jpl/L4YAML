module
public import L4YAML.Proofs.GrammarEquivalence.TrailingFrontier
public import L4YAML.Proofs.Scanner.DocStartLiveInv
public import L4YAML.Proofs.Serialization.ScannerShape

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.TokenParser L4YAML.Scanner
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.Serialization.ScannerShape
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Tests.Guards.TrailingFrontier
namespace L4YAML.Tests.Guards.DocumentProgress
set_option maxHeartbeats 3000000

lemma shape_reach {input : String} {ts : TrailingFrontier.Toks} {track : Bool}
    (hs : scanFiltered input = .ok ts) {p : ParseState} {docs : Array YamlDocument}
    {st : StreamState} (hr : StreamReach ts track p docs st) :
    p.tokens = ts ∧ p.pos ≤ ts.size ∧ p.declaredAnchors = #[] := by
  induction hr with
  | seed hex =>
    unfold ParseState.expect at hex
    split at hex
    · rename_i t hp
      split at hex
      · cases hex
        have h := pos_lt_of_peek hp
        exact ⟨rfl, by change 0 < ts.size at h; change 1 ≤ ts.size; omega, rfl⟩
      · cases hex
    · cases hex
  | suffix hprev hp ih =>
    rw [tryConsume_of_peek _ _ hp]
    obtain ⟨ht, hb, hd⟩ := ih
    have hlt := pos_lt_of_peek hp
    exact ⟨ht, by simp [ParseState.advance]; rw [ht] at hlt; omega, hd⟩
  | doc hprev hp hne1 hne2 hv hdoc hprog ih =>
    obtain ⟨ht, hb, hd⟩ := ih
    have hc := parseDocument_cf _ _ _ hdoc (by rw [ht]; exact hb)
      (ht ▸ scanFiltered_DirectivesClosed input ts hs) (ht ▸ scanFiltered_TagUsesShaped input ts hs) hd
    rename_i p0 q0 docs0 st0 tok0 d0
    have htc := tryConsume_eq (Reset q0) .documentEnd _ _ rfl
    rcases htc with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
    · change ((Reset q0).tryConsume .documentEnd).2 = Reset q0 at h2
      rw [h2]
      exact ⟨hc.1.trans ht, by rw [← ht]; exact hc.2.2.1, rfl⟩
    · change ((Reset q0).tryConsume .documentEnd).2 = (Reset q0).advance at h3
      rw [h3]
      have hlt := pos_lt_of_peek h2
      refine ⟨hc.1.trans ht, ?_, rfl⟩
      change q0.pos + 1 ≤ ts.size
      change q0.pos < q0.tokens.size at hlt
      rw [hc.1, ht] at hlt
      omega

/-- The only remaining progress obstruction is a dead token at an actually reached document head. -/
def NoDeadHead (ts : TrailingFrontier.Toks) : Prop :=
  ∀ track p docs st t, StreamReach ts track p docs st →
    p.peek? = some t → t ≠ .streamEnd → t ≠ .documentEnd →
    st.validNextToken t = true → ¬ DeadAt ts p.pos

lemma progress_of_noDead {input : String} {ts : TrailingFrontier.Toks}
    (hs : scanFiltered input = .ok ts) (live : NoDeadHead ts) : DocumentProgress ts := by
  intro track p docs st t d q hr hp hne1 hne2 hv hdoc hbad
  obtain ⟨ht, hb, hd⟩ := shape_reach hs hr
  have hc := parseDocument_cf p d q hdoc (by rw [ht]; exact hb)
      (ht ▸ scanFiltered_DirectivesClosed input ts hs) (ht ▸ scanFiltered_TagUsesShaped input ts hs) hd
  have hm := tryConsume_pos_mono (Reset q) .documentEnd
  change q.pos ≤ _ at hm
  have hzero : q.pos = p.pos := by have := hc.2.1; omega
  exact live track p docs st t hr hp hne1 hne2 hv (ht ▸ hc.2.2.2.1 hzero)

open L4YAML.Proofs.DocStartLive L4YAML.Proofs.DirectiveRuns

lemma filtered_live {input : String} {ts : TrailingFrontier.Toks}
    (hs : scanFiltered input = .ok ts) : LiveF (toks ts) := by
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    rw [toks_filter]
    exact LiveF_of_Shape _ (L4YAML.Proofs.DocStartLiveInv.scan_shape input raw hraw).1
  · cases hs

lemma after_boundary_not_dead {input : String} {ts : TrailingFrontier.Toks}
    (hs : scanFiltered input = .ok ts) (i : Nat) (t u : YamlToken)
    (hi : 0 < i) (ht : tok ts i = some t)
    (hu : tok ts (i-1) = some u) (hb : u = .streamStart ∨ u = .documentEnd)
    (hne1 : t ≠ .streamEnd) (hne2 : t ≠ .documentEnd) : ¬ DeadAt ts i := by
  have hf := filtered_live hs
  have htl : (toks ts)[i]? = some t := (L4YAML.Proofs.StreamShape.toks_getElem? ts i).trans ht
  have hul : (toks ts)[i-1]? = some u := (L4YAML.Proofs.StreamShape.toks_getElem? ts (i-1)).trans hu
  have hl : liveTok t = true := by
    cases h : liveTok t
    · obtain ⟨v,hv,hb'⟩ := hf i t hi htl h
      have eq : v = u := Option.some.inj (hv.symm.trans hul)
      subst v
      rcases hb with rfl | rfl <;> cases hb'
    · rfl
  have hncom : ∀ x, t ≠ .comment x := by
    intro x he
    have hmem := List.mem_of_getElem? htl
    have htag := L4YAML.Proofs.TagShape.scanFiltered_emitOk input ts hs t hmem
    rw [he] at htag
    cases htag
  have hnph : t ≠ .placeholder := by
    intro he
    subst t
    have hmem := List.mem_of_getElem? htl
    unfold scanFiltered at hs
    split at hs
    · rename_i raw hraw
      cases hs
      rw [toks_filter] at hmem
      have := (List.mem_filter.mp hmem).2
      cases this
    · cases hs
  intro hdead
  rcases hdead with hd | ⟨hd, _, hprev⟩
  · rw [ht] at hd
    cases t <;> simp_all [deadTok, liveTok]
  · have eq : u = .blockEntry := Option.some.inj (hu.symm.trans hprev)
    rcases hb with h | h <;> rw [h] at eq <;> cases eq

/-- A reached stream cursor is past STREAM-START; if the state isn't
afterDocument, the previous token was an actual stream/document boundary. -/
lemma reach_boundary {input : String} {ts : TrailingFrontier.Toks} {track : Bool}
    (hs : scanFiltered input = .ok ts) {p : ParseState} {docs : Array YamlDocument}
    {st : StreamState} (hr : StreamReach ts track p docs st) :
    0 < p.pos ∧ (st ≠ .afterDocument →
      tok ts (p.pos-1) = some .streamStart ∨ tok ts (p.pos-1) = some .documentEnd) := by
  induction hr with
  | seed hex =>
    unfold ParseState.expect at hex
    split at hex
    · rename_i t hp
      split at hex
      · rename_i hbeq
        cases hex
        refine ⟨by change 0 < 1; decide, fun _ => Or.inl ?_⟩
        have e := eq_of_beq hbeq
        subst t
        rw [peek_eq_tok] at hp
        exact hp
      · cases hex
    · cases hex
  | suffix prev hp ih =>
    rename_i p0 docs0 st0
    rw [tryConsume_of_peek _ _ hp]
    refine ⟨by simp [ParseState.advance], fun _ => Or.inr ?_⟩
    have h := (shape_reach hs prev).1
    change tok ts (p0.pos + 1 - 1) = some .documentEnd
    rw [Nat.add_sub_cancel]
    rw [peek_eq_tok, h] at hp
    exact hp
  | doc prev hp hne1 hne2 hv hdoc hprog ih =>
    rename_i p0 q0 docs0 st0 t0 d0
    obtain ⟨ht,hb,hd⟩ := shape_reach hs prev
    have hc := parseDocument_cf _ _ _ hdoc (by rw [ht]; exact hb)
      (ht ▸ scanFiltered_DirectivesClosed input ts hs) (ht ▸ scanFiltered_TagUsesShaped input ts hs) hd
    have htc := tryConsume_eq (Reset q0) .documentEnd _ _ rfl
    rcases htc with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
    · change ((Reset q0).tryConsume .documentEnd).1 = false at h1
      change ((Reset q0).tryConsume .documentEnd).2 = Reset q0 at h2
      rw [h1,h2]
      refine ⟨?_, fun h => (h rfl).elim⟩
      change 0 < q0.pos
      have := hc.2.1
      have := ih.1
      omega
    · change ((Reset q0).tryConsume .documentEnd).1 = true at h1
      change ((Reset q0).tryConsume .documentEnd).2 = (Reset q0).advance at h3
      rw [h1,h3]
      refine ⟨by simp [ParseState.advance], fun _ => Or.inr ?_⟩
      change tok ts (q0.pos + 1 - 1) = some .documentEnd
      rw [Nat.add_sub_cancel]
      rw [peek_eq_tok] at h2
      change tok q0.tokens q0.pos = some .documentEnd at h2
      rwa [hc.1,ht] at h2

/-- One shared scanner-to-parser boundary obligation now covers S3 and shape.36.
Every successfully reached *unterminated* document boundary is a token boundary,
not a partially consumed node. Initial and suffix states need no premise. -/
def AfterDocumentBoundary (ts : TrailingFrontier.Toks) : Prop :=
  ∀ track p docs, StreamReach ts track p docs .afterDocument →
    L4YAML.Proofs.StreamShape.isBoundary (tok ts p.pos) = true

lemma starts_of_boundary {input : String} {ts : TrailingFrontier.Toks}
    (hs : scanFiltered input = .ok ts) (hb : AfterDocumentBoundary ts) : DocumentStartOK ts := by
  intro track p docs st t hr hp _ _
  cases st with
  | initial => rfl
  | afterDocumentEnd => rfl
  | afterDocument =>
    have h := hb track p docs hr
    rw [peek_eq_tok, (shape_reach hs hr).1] at hp
    rw [hp] at h
    cases t <;> simp_all [L4YAML.Proofs.StreamShape.isBoundary, StreamState.validNextToken]

lemma live_of_boundary {input : String} {ts : TrailingFrontier.Toks}
    (hs : scanFiltered input = .ok ts) (hb : AfterDocumentBoundary ts) : NoDeadHead ts := by
  intro track p docs st t hr hp hne1 hne2 _
  rw [peek_eq_tok, (shape_reach hs hr).1] at hp
  by_cases he : st = .afterDocument
  · subst st
    have h := hb track p docs hr
    rw [hp] at h
    intro hd
    rcases hd with hd | ⟨hd,_,_⟩ <;> rw [hp] at hd <;>
      cases t <;> simp_all [L4YAML.Proofs.StreamShape.isBoundary, deadTok]
  · obtain ⟨hbpos,hprev⟩ := reach_boundary hs hr
    rcases hprev he with h | h
    · exact after_boundary_not_dead hs p.pos t .streamStart hbpos hp h (Or.inl rfl) hne1 hne2
    · exact after_boundary_not_dead hs p.pos t .documentEnd hbpos hp h (Or.inr rfl) hne1 hne2

lemma progress_of_boundary {input : String} {ts : TrailingFrontier.Toks}
    (hs : scanFiltered input = .ok ts) (hb : AfterDocumentBoundary ts) : DocumentProgress ts :=
  progress_of_noDead hs (live_of_boundary hs hb)

open L4YAML.Tests.Guards.IffGapCensus

lemma paired_shape_from_boundary
    (hkeys : ∀ input ts, scanFiltered input = .ok ts → KeyValueSites ts)
    (hblock : ∀ input ts, scanFiltered input = .ok ts → BlockOpenAtTop ts)
    (hboundary : ∀ input ts, scanFiltered input = .ok ts → AfterDocumentBoundary ts) :
    ShapeAt 30 ∧ ShapeAt 36 :=
  ⟨shape30_from_sites hkeys hblock (fun i t h => progress_of_boundary h (hboundary i t h)),
   shape36_from_start (fun i t h => starts_of_boundary h (hboundary i t h))⟩

end L4YAML.Tests.Guards.DocumentProgress
