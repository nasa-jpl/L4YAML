module
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyLexical

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarPropertyLexical
open L4YAML.Proofs.StructureProduction
namespace L4YAML.Tests.Guards.GrammarTagLexical

/-- Split the exact original tag run at its maximal word prefix, matching
    the native named/primary tag dispatch. No reconstruction from emitted
    string text or assumed maximal native landing is used. -/
lemma split_word {q r : SurfPos} (h : GStar (GChar isTagCharProp) q r) :
    ∃ a, GStar (GChar isWordCharProp) q a ∧ GStar (GChar isTagCharProp) a r ∧
      (a=r ∨ ∃ c, a.chars.head?=some c ∧ ¬isWordCharProp c ∧ isTagCharProp c) := by
  induction h with
  | nil => exact ⟨_,.nil _,.nil _,.inl rfl⟩
  | cons q a r h1 ht ih =>
    cases h1 with
    | mk c rest col hc =>
      by_cases hw : isWordCharProp c
      · obtain ⟨a,hp,hs,hh⟩ := ih
        exact ⟨a,.cons _ _ _ (.mk _ _ _ hw) hp,hs,hh⟩
      · exact ⟨_,.nil _,.cons _ _ _ (.mk _ _ _ hc) ht,.inr ⟨c,rfl,hw,hc⟩⟩

lemma tag_stop_head {r : SurfPos} (h : TagStop r) : ∀ c, r.chars.head?=some c → c≠'!' ∧ c≠'<' := by
  intro c hc
  cases r with | mk cs col =>
    cases cs with
    | nil => cases hc
    | cons d ds => simp at hc; subst d; exact h

lemma original_tag_ok {q r : SurfPos} (h : SCNsTagProperty q r) (hs : TagStop r) : TagOk q r := by
  cases h with
  | verbatim rest col s1 s2 f hl huri hr hesc =>
    exact .verbatim _ _ _ _ _ hl huri hr hesc
  | secondary rest col f hrun hmax hesc =>
    exact .secondary _ _ _ hrun (gnot_max hmax) hesc
  | named rest col s1 s2 f hhandle hl hrun hmax hesc =>
    exact .named _ _ _ _ _ hhandle hl hrun (gnot_max hmax) hesc
  | nonSpecific rest col hmax =>
    refine .primary _ _ _ _ (.nil _) ?_ (.nil _) (gnot_max hmax) ?_ ?_
    · intro c hc
      exact ⟨fun hw => gnot_max hmax c hc (word_tag hw),(tag_stop_head hs c hc).1⟩
    · intro hc; exact (tag_stop_head hs '<' hc).2 rfl
    · exact ⟨[],by simp,by decide⟩
  | primary rest col f hrun hmax hesc =>
    obtain ⟨a,hw,ht,ha⟩ := split_word (GPlus_toGStar hrun)
    refine .primary _ _ a _ hw ?_ ht (gnot_max hmax) (plus_head_not hrun (by decide)) hesc
    intro c hc
    rcases ha with rfl|⟨d,hd,hn,ht⟩
    · exact ⟨fun hw => gnot_max hmax c hc (word_tag hw),(tag_stop_head hs c hc).1⟩
    · have he := Option.some.inj (hc.symm.trans hd)
      subst c
      exact ⟨hn,ht.2.1⟩






end L4YAML.Tests.Guards.GrammarTagLexical
