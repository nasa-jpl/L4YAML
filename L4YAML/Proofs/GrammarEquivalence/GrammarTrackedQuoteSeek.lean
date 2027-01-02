module
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Need Read Action After)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment PhaseAction)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape
open L4YAML.Tests.Guards.GrammarTrackedSpanCut
open L4YAML.Tests.Guards.GrammarQuoteAcceptance
namespace L4YAML.Tests.Guards.GrammarTrackedQuoteSeek

inductive QuoteLex : Char → SurfPos → SurfPos → Prop where
  | single {n ctx s r} : SCSingleQuoted n ctx s r → NotQuote r → QuoteLex '\'' s r
  | double {n ctx s r} : SCDoubleQuoted n ctx s r → QuoteLex '"' s r

def QuoteChar (c : Char) := c='"' ∨ c='\''

lemma read_seek {act : Action} {before : Role} {s m q : SurfPos} {c : Char}
    (h : Read true s m act) (hn : Need true before act)
    (hq : skipSep s=q) (hch : q.chars.head?=some c) (hc : QuoteChar c) :
    (skipSep m=q ∧ act=.trivia) ∨ (act=.json ∧ QuoteLex c q m) := by
  have he : (skipSep s).chars.head?=some c := hq ▸ hch
  cases h with
  | sep h => exact .inl ⟨(sep_skip h).symm.trans hq,rfl⟩
  | inlineSep h => exact .inl ⟨(sepInLine_skip h).symm.trans hq,rfl⟩
  | indent h => exact .inl ⟨(sindent_skip h).symm.trans hq,rfl⟩
  | comments h => exact .inl ⟨(sslComments_skip h).symm.trans hq,rfl⟩
  | lineComment h => exact .inl ⟨(slComment_skip h).symm.trans hq,rfl⟩
  | emptyNode h => cases h; exact .inl ⟨hq,rfl⟩
  | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ | dash _ => simp [Need] at hn
  | plain h _ _ =>
    rw [skipSep_stop (contentHead_sepStop (plain_contentHead h))] at he
    obtain ⟨_,hf,_⟩ := plain_steps h
    cases hf with
    | nonIndicator ch rest col _ hi =>
      simp at he; subst c
      rcases hc with rfl | rfl <;> exact (hi (by decide)).elim
    | dashSafe _ _ _ _ | colonSafe _ _ _ _ | questionSafe _ _ _ _ => rcases hc with rfl | rfl <;> simp at he
  | quotedSingle h hnq _ =>
    have h' : skipSep s=s := (L4YAML.Tests.Guards.GrammarTapeNext.content_starts (sq_contentHead h)).1
    rw [h'] at hq; subst q
    have hh : s.chars.head?=some '\'' := by cases h with | mk _ _ _ hl _ _ => cases hl; rfl
    rw [hh] at hch; cases hch
    exact .inr ⟨rfl,.single h hnq⟩
  | quotedDouble h _ =>
    have h' : skipSep s=s := (L4YAML.Tests.Guards.GrammarTapeNext.content_starts (dq_contentHead h)).1
    rw [h'] at hq; subst q
    have hh : s.chars.head?=some '"' := by cases h with | mk _ _ _ hl _ _ => cases hl; rfl
    rw [hh] at hch; cases hch
    exact .inr ⟨rfl,.double h⟩
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; rcases hc with rfl|rfl <;> simp [skipSep,skip] at he
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; rcases hc with rfl|rfl <;> simp [skipSep,skip] at he
  | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; rcases hc with rfl|rfl <;> simp [skipSep,skip] at he
  | colon h _ | gluedColon h | comma h | question h _ => cases h <;> rcases hc with rfl|rfl <;> simp [skipSep,skip] at he



end L4YAML.Tests.Guards.GrammarTrackedQuoteSeek
