module
public import L4YAML.Proofs.Production.Acceptance.Properties
public import L4YAML.Proofs.GrammarEquivalence.GrammarStreamClosure

@[expose] public section
open L4YAML.Proofs.ScalarCoupling
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.StructureProduction
namespace L4YAML.Tests.Guards.StreamTag

lemma maximum_char {q : SurfPos} {P : Char → Prop} (h : GNot (GChar P) q) :
    ∀ c, q.chars.head?=some c → ¬P c := by
  obtain ⟨cs,col⟩ := q
  cases cs with
  | nil => simp
  | cons c cs =>
    intro d hd
    cases hd
    exact gnot_head h

lemma word_split {q r : SurfPos} (h : GStar (GChar isTagCharProp) q r)
    (hm : GNot (GChar isTagCharProp) r) (ht : TagStop r) :
    ∃ a, GStar (GChar isWordCharProp) q a ∧
      (∀ c, a.chars.head? = some c → ¬ isWordCharProp c ∧ c ≠ '!') ∧ GStar (GChar isTagCharProp) a r := by
  induction h with
  | nil q =>
    refine ⟨_,.nil _,?_,.nil _⟩
    intro c hc
    refine ⟨fun hh => maximum_char hm c hc (word_tag hh),?_⟩
    unfold TagStop at ht
    cases he : q.chars with
    | nil => rw [he] at hc; cases hc
    | cons d cs => rw [he] at hc ht; cases hc; exact ht.1
  | cons _ _ _ hx hs ih =>
    cases hx with
    | mk c rest col hh =>
      by_cases hw : isWordCharProp c
      · obtain ⟨_,h1,h2,h3⟩ := ih hm ht
        exact ⟨_,.cons _ _ _ (.mk _ _ _ hw) h1,h2,h3⟩
      · refine ⟨_,.nil _,?_,.cons _ _ _ (.mk _ _ _ hh) hs⟩
        intro d hd; cases hd; exact ⟨hw,fun h => by subst c; exact not_tag_bang hh⟩

lemma accepted {q r : SurfPos} (h : SCNsTagProperty q r) (ht : TagStop r) : TagOk q r := by
  cases h with
  | verbatim => exact .verbatim _ _ _ _ _ ‹GLit '<' _ _› ‹GPlus (GChar isUriCharProp) _ _› ‹GLit '>' _ _› ‹UriEscapes _ _›
  | secondary => rename_i hs hm he; exact .secondary _ _ _ hs (maximum_char hm) he
  | named => rename_i hw hb hs hm he; exact .named _ _ _ _ _ hw hb hs (maximum_char hm) he
  | nonSpecific rest col hm =>
    obtain ⟨_,h1,h2,h3⟩ := word_split (.nil _) hm ht
    refine .primary _ _ _ _ h1 h2 h3 (maximum_char hm) ?_ ⟨[],rfl,rfl⟩
    cases rest <;> simp [TagStop] at ht ⊢; exact ht.2
  | primary rest col _ hg hm he =>
    obtain ⟨_,h1,h2,h3⟩ := word_split (GPlus_toGStar hg) hm ht
    refine .primary _ _ _ _ h1 h2 h3 (maximum_char hm) ?_ he
    intro hl; cases rest <;> cases hl; exact not_tag_lt (gplus_head hg)

lemma same_run {a b run : List Char} (h : UriEscapes a b) (he : a=run++b) : uriEscapesOk run=true := by
  obtain ⟨cs,hc,hok⟩ := h
  have := List.append_cancel_right (hc.symm.trans he)
  rwa [←this]

lemma suffix_ok {s t : ScannerState} {q r : SurfPos} {acc out : String} {fuel : Nat}
    (hc : ScannerSurfCorr s q) (he : collectTagSuffixLoop s acc fuel=(out,t))
    (ht : ScannerSurfCorr t r) (hx : UriEscapes (acc.toList ++ q.chars) r.chars) :
    uriEscapesOk out.toList=true := by
  obtain ⟨a,L,ha,hl,hout⟩ := collectTagSuffixLoop_run fuel s q acc hc
  rw [he] at ha hout
  obtain rfl := ScannerSurfCorr_unique ht ha
  apply same_run hx
  change out.toList=_ at hout
  rw [hout,hl,List.append_assoc]

/-- Strengthen Acceptance.scanTag_accepts with exact preservation of the original escaped run. -/
lemma paid (sc : ScannerState) {sp sp' : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hder : TagOk sp sp') :
    ∃ s' handle suffix, scanTag sc = .ok s' ∧ ScannerSurfCorr s' sp' ∧
      s'.tokens = sc.tokens.push { pos := sc.currentPos, val := .tag handle suffix } ∧ uriEscapesOk suffix.toList=true := by
  cases hder with
  | verbatim rest col s₁ s₂ s' hlt huri hgt hx =>
    have hadv₁ := advance_corr hcorr (by decide) (by decide)
    cases hlt with
    | mk rest₂ _ =>
      have hpk₁ := (peek_of_corr hadv₁).1
      have hadv₂ := advance_corr hadv₁ (by decide) (by decide)
      have hfuel := fuel_of_corr hadv₂
      have hlt := GPlus_length_lt huri
      obtain ⟨sc', uri', heq, hcorr', hk, hlen⟩ :=
        collectVerbatimTagLoop_accepts (GPlus_toGStar huri) hgt sc.advance.advance ""
          (sc.currentPos.offset + sc.advance.inputEnd - sc.advance.advance.offset) hadv₂
          (by have := (keeps_advance sc).2.1; have := (keeps_advance sc.advance).2.1; omega)
      have hne : uri'.isEmpty = false := by
        dsimp only at hlen hlt
        simp only [String.length_empty, Nat.zero_add] at hlen
        cases hn : uri'.isEmpty
        · rfl
        · have : uri'.length = 0 := by simpa [String.isEmpty_iff] using hn
          omega
      have hc := corr_of_emitAt sc.currentPos (YamlToken.tag "" uri') hcorr'
      refine ⟨{ sc'.emitAt sc.currentPos (YamlToken.tag "" uri') with
          simpleKeyAllowed := false }, "", uri', ?_,
        ⟨hc.chars_from, hc.col_eq, hc.end_eq, hc.input_prefix, hc.indent_cols_nonneg, hc.line_col⟩, ?_, ?_⟩
      · simp [scanTag, hpk₁, scanVerbatimTag, heq, hne, Functor.map, Except.map]
      · simp [ScannerState.emitAt, (((keeps_advance sc).trans (keeps_advance sc.advance)).trans hk).1]
      · obtain ⟨a,L,ha,hout,hl⟩ := collectVerbatimTagLoop_run (sc.currentPos.offset + sc.advance.inputEnd - sc.advance.advance.offset) _ _ "" hadv₂
        rw [heq] at ha hout hl
        obtain rfl := ScannerSurfCorr_unique hcorr' ha
        have he := hl rfl
        cases hgt
        apply same_run hx
        simp only [String.toList_empty,List.nil_append] at hout
        rw [hout]; exact he
  | secondary srest col s' hsuf hmax hx =>
    have hadv₁ := advance_corr hcorr (by decide) (by decide)
    have hpk₁ := (peek_of_corr hadv₁).1
    have hadv₂ := advance_corr hadv₁ (by decide) (by decide)
    have hfuel := fuel_of_corr hadv₂
    obtain ⟨sc', suf', heq, hcorr', hk⟩ :=
      collectTagSuffixLoop_accepts hsuf hmax sc.advance.advance ""
        (sc.currentPos.offset + sc.advance.inputEnd - sc.advance.advance.offset) hadv₂
        (by have := (keeps_advance sc).2.1; have := (keeps_advance sc.advance).2.1
            dsimp only at hfuel ⊢; omega)
    have hc := corr_of_emitAt sc.currentPos (YamlToken.tag "!!" suf') hcorr'
    refine ⟨{ sc'.emitAt sc.currentPos (YamlToken.tag "!!" suf') with
        simpleKeyAllowed := false }, "!!", suf', ?_,
      ⟨hc.chars_from, hc.col_eq, hc.end_eq, hc.input_prefix, hc.indent_cols_nonneg, hc.line_col⟩, ?_, ?_⟩
    · simp [scanTag, hpk₁, scanSecondaryTag, heq]
    · simp [ScannerState.emitAt, (((keeps_advance sc).trans (keeps_advance sc.advance)).trans hk).1]
    · exact suffix_ok hadv₂ heq hcorr' hx
  | named rest col s₁ s₂ s' hhand hbang hsuf hmax hx =>
    have hadv₁ := advance_corr hcorr (by decide) (by decide)
    have hfuel := fuel_of_corr hadv₁
    obtain ⟨sc₁, chars', heq₁, hcorr₁, hk₁⟩ :=
      collectTagHandleLoop_accepts_bang (GPlus_toGStar hhand) hbang sc.advance ""
        (sc.inputEnd - sc.advance.offset) hadv₁ (by have := (keeps_advance sc).2.1; omega)
    have hfuel₂ := fuel_of_corr hcorr₁
    have hie₁ : sc₁.inputEnd = sc.inputEnd := by
      have h1 := hk₁.2.1; have h2 := (keeps_advance sc).2.1; omega
    obtain ⟨sc₂, suf', heq₂, hcorr₂, hk₂⟩ :=
      collectTagSuffixLoop_accepts hsuf hmax sc₁ "" (sc.inputEnd - sc₁.offset) hcorr₁ (by omega)
    have hpk₁ : ∃ c, sc.advance.peek? = some c ∧ c ≠ '<' ∧ c ≠ '!' := by
      cases hhand with
      | mk _ _ hstep _ =>
        cases hstep with
        | mk c _ _ hc => exact ⟨c, (peek_of_corr hadv₁).1, wordChar_ne_lt_bang hc⟩
    obtain ⟨c, hpk₁, hne₁, hne₂⟩ := hpk₁
    have hc := corr_of_emitAt sc.currentPos (YamlToken.tag ("!" ++ chars' ++ "!") suf') hcorr₂
    refine ⟨{ sc₂.emitAt sc.currentPos (YamlToken.tag ("!" ++ chars' ++ "!") suf') with
        simpleKeyAllowed := false }, "!" ++ chars' ++ "!", suf', ?_,
      ⟨hc.chars_from, hc.col_eq, hc.end_eq, hc.input_prefix, hc.indent_cols_nonneg, hc.line_col⟩, ?_, ?_⟩
    · simp [scanTag, hpk₁, hne₁, hne₂, scanNamedTag, heq₁, heq₂]
    · simp [ScannerState.emitAt, (((keeps_advance sc).trans hk₁).trans hk₂).1]
    · exact suffix_ok hcorr₁ heq₂ hcorr₂ hx
  | primary rest col s₁ s' hhand hmax hsuf hmax₂ hlt hx =>
    have hadv₁ := advance_corr hcorr (by decide) (by decide)
    have hfuel := fuel_of_corr hadv₁
    obtain ⟨sc₁, chars', heq₁, hcorr₁, hk₁⟩ :=
      collectTagHandleLoop_accepts_open hhand hmax sc.advance ""
        (sc.inputEnd - sc.advance.offset) hadv₁ (by have := (keeps_advance sc).2.1; omega)
    have hfuel₂ := fuel_of_corr hcorr₁
    have hie₁ : sc₁.inputEnd = sc.inputEnd := by
      have h1 := hk₁.2.1; have h2 := (keeps_advance sc).2.1; omega
    obtain ⟨sc₂, suf', heq₂, hcorr₂, hk₂⟩ :=
      collectTagSuffixLoop_accepts hsuf hmax₂ sc₁ chars' (sc.inputEnd - sc₁.offset) hcorr₁ (by omega)
    have hc := corr_of_emitAt sc.currentPos (YamlToken.tag "!" suf') hcorr₂
    refine ⟨{ sc₂.emitAt sc.currentPos (YamlToken.tag "!" suf') with
        simpleKeyAllowed := false }, "!", suf', ?_,
      ⟨hc.chars_from, hc.col_eq, hc.end_eq, hc.input_prefix, hc.indent_cols_nonneg, hc.line_col⟩, ?_, ?_⟩
    · cases rest with
      | nil =>
        have hpk₁ := peek_none_of_corr hadv₁
        simp [scanTag, hpk₁, scanNamedTag, heq₁, heq₂]
      | cons c tl =>
        have hpk₁ := (peek_of_corr hadv₁).1
        have hne₁ : c ≠ '<' := by intro e; subst e; exact hlt rfl
        have hne₂ : c ≠ '!' := by
          cases hhand with
          | nil _ => exact (hmax c rfl).2
          | cons _ _ _ hstep _ =>
            cases hstep with
            | mk _ _ _ hc => exact (wordChar_ne_lt_bang hc).2
        simp [scanTag, hpk₁, hne₁, hne₂, scanNamedTag, heq₁, heq₂]
    · simp [ScannerState.emitAt, (((keeps_advance sc).trans hk₁).trans hk₂).1]


    · obtain ⟨a,L,ha,hout,hl⟩ := collectTagHandleLoop_run (sc.inputEnd-sc.advance.offset) _ _ "" hadv₁
      rw [heq₁] at ha hout hl
      obtain rfl := ScannerSurfCorr_unique hcorr₁ ha
      have he := hl rfl
      apply suffix_ok hcorr₁ heq₂ hcorr₂
      simp only [String.toList_empty,List.nil_append] at hout
      rw [hout,←he]; exact hx

lemma good {s : ScannerState} {q r : SurfPos} (hc : ScannerSurfCorr s q)
    (h : SCNsTagProperty q r) (ht : TagStop r) :
    (∃ t, scanTag s=.ok t) ∧ propertyScanEscapesOk (scanTag s)=true := by
  obtain ⟨t,handle,suffix,he,_,htok,hesc⟩ := paid s hc (accepted h ht)
  exact ⟨⟨_,he⟩,by simp [propertyScanEscapesOk,he,htok,hesc]⟩

end L4YAML.Tests.Guards.StreamTag
