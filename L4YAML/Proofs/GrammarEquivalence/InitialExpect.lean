module
public import L4YAML.Proofs.GrammarEquivalence.DocumentProgress

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.DocStartLive
open L4YAML.Proofs.Serialization.ParseCheckFrom
namespace L4YAML.Tests.Guards.InitialExpect

lemma filtered_head {input : String} {ts : Toks}
    (hs : scanFiltered input = .ok ts) : tok ts 0 = some .streamStart := by
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    change L4YAML.Proofs.TokenGrammar.tok _ 0 = some .streamStart
    rw [← L4YAML.Proofs.StreamShape.toks_getElem?, toks_filter]
    have h := (L4YAML.Proofs.DocStartLiveInv.scan_shape input raw hraw).2
    cases hlist : toks raw with
    | nil => simp [hlist] at h
    | cons t l =>
      simp [hlist] at h
      subst t
      simp [nonPh]
  · cases hs

/-- The stream's expectedToken site is impossible after an actual successful scan. -/
lemma expect_streamStart {input : String} {ts : Toks}
    (hs : scanFiltered input = .ok ts) (track : Bool) :
    ({ tokens := ts, trackPositions := track } : ParseState).expect .streamStart "STREAM-START" =
      .ok ({ tokens := ts, trackPositions := track } : ParseState).advance := by
  unfold ParseState.expect
  have h : ({tokens := ts,trackPositions := track} : ParseState).peek? = some .streamStart := by rw [peek_eq_tok]; exact filtered_head hs
  rw [h]
  rfl
end L4YAML.Tests.Guards.InitialExpect
