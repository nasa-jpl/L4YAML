module
public import L4YAML.Proofs.GrammarEquivalence.GrammarJournalAliasGuard
public import L4YAML.Proofs.GrammarEquivalence.GrammarTagLexical

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarAnchorJournal
open L4YAML.Tests.Guards.GrammarTagLexical
namespace L4YAML.Tests.Guards.GrammarPropertyFollower

/-- The forward property guard's exact source language. Only a verbatim
tag may stop immediately before a source value marker. -/
def Follower (cs : List Char) : Prop :=
  cs.head?.all (fun c => isWhiteSpaceBool c || isLineBreakBool c || c == ',' || c == ']' || c == '}') = true

def ColonFollower (flow : Bool) (cs : List Char) : Prop :=
  cs.head?=some ':' ∧ cs.tail.head?.all (fun c => isWhiteSpaceBool c || isLineBreakBool c ||
    (flow && (c == ',' || c == ']' || c == '}'))) = true

def PropertyEnd (flow : Bool) (q : SurfPos) : Prop :=
  Follower q.chars ∨ ColonFollower flow q.chars

lemma sep_follower {q : SurfPos} (h : SepHead q) (hc : 0<q.col) : Follower q.chars := by
  obtain ⟨cs,col⟩ := q
  cases cs with
  | nil => rfl
  | cons c rest =>
    simp only [SepHead] at h
    rcases h with rfl|rfl|rfl|rfl|⟨rfl,hz⟩
    all_goals first | rfl | (simp at hc; omega)

lemma source_follower_native {s : ScannerState} {q : SurfPos}
    (hc : ScannerSurfCorr s q) (h : Follower q.chars) : propertyFollowerOk s=true := by
  unfold propertyFollowerOk
  rw [peek_eq_head_of_corr hc]
  cases he : q.chars with
  | nil => rfl
  | cons c rest => rw [he] at h; exact h

lemma anchor_noncolon {q r : SurfPos} (h : SCNsAnchorProperty q r) :
    r.chars.head? ≠ some ':' := by
  cases h with
  | mk _ _ _ _ hm => intro he; exact maximal_from_not hm ':' he (by unfold isNsAnchorChar isNsChar; decide)
lemma alias_noncolon {q r : SurfPos} (h : SCNsAliasNode q r) :
    r.chars.head? ≠ some ':' := by
  cases h with
  | mk _ _ _ _ hm => intro he; exact maximal_from_not hm ':' he (by unfold isNsAnchorChar isNsChar; decide)

lemma anchor_follower {p : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr p q) (h : SCNsAnchorProperty q r) (he : PropertyEnd p.inFlow r) :
    propertyFollowerOk (anchorNameEnd p)=true := by
  rcases he with he|he
  · exact source_follower_native (name_anchor_event hc h).2 he
  · exact (anchor_noncolon h he.1).elim

lemma alias_follower {p : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr p q) (h : SCNsAliasNode q r) (he : PropertyEnd p.inFlow r) :
    propertyFollowerOk (anchorNameEnd p)=true := by
  rcases he with he|he
  · exact source_follower_native (name_alias_event hc h).2 he
  · exact (alias_noncolon h he.1).elim

lemma tag_colon_verbatim {q r : SurfPos} (h : SCNsTagProperty q r)
    (hc : r.chars.head?=some ':') : q.chars[1]?=some '<' := by
  cases h with
  | verbatim _ _ _ _ _ hl _ _ _ => cases hl; rfl
  | secondary _ _ _ _ hmax _ | named _ _ _ _ _ _ _ _ hmax _ | primary _ _ _ _ hmax _ =>
    exact (L4YAML.Tests.Guards.GrammarPropertyLexical.gnot_max hmax ':' hc (by decide)).elim
  | nonSpecific _ _ hmax => exact (L4YAML.Tests.Guards.GrammarPropertyLexical.gnot_max hmax ':' hc (by decide)).elim

lemma verbatim_token {p t : ScannerState} (h : scanTag p=.ok t) (hp : p.advance.peek?=some '<') :
    ∃ suffix, (t.tokens.back?.map (·.val))=some (.tag "" suffix) := by
  unfold scanTag at h
  simp only [hp,bind,Except.bind,pure,Except.pure] at h
  generalize hj : scanVerbatimTag p.advance p.currentPos=z at h
  cases z with
  | error => simp at h
  | ok u =>
    simp at h
    subst t
    unfold scanVerbatimTag at hj
    dsimp only [] at hj
    split at hj
    · contradiction
    · split at hj
      · contradiction
      · cases hj
        simp [ScannerState.emitAt]

lemma colon_guard_native {p t : ScannerState} {q : SurfPos}
    (hc : ScannerSurfCorr t q) (h : ColonFollower p.inFlow q.chars)
    (hf : t.inFlow=p.inFlow)
    (htok : ∃ suffix, t.tokens.back?.map (·.val)=some (.tag "" suffix)) :
    verbatimKeyColonOk t=true := by
  obtain ⟨suf,hsuf⟩ := htok
  obtain ⟨cs,col⟩ := q
  cases cs with
  | nil => simp [ColonFollower] at h
  | cons c rest =>
    have he : c=':' := Option.some.inj h.1
    subst c
    have hp : t.peek?=some ':' := (peek_eq_head_of_corr hc).trans rfl
    have hnext : t.peekAt? 1=rest.head? := by rw [peekAt_of_corr hc]; cases rest <;> rfl
    unfold verbatimKeyColonOk
    rw [hsuf,hp,hnext,hf]
    cases rest with
    | nil => rfl
    | cons d ds => simpa using h.2

lemma tag_follower {p : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr p q) (h : SCNsTagProperty q r)
    (hs : TagStop r) (he : PropertyEnd p.inFlow r) :
    propertyScanFollowerOk (scanTag p)=true := by
  obtain ⟨t,handle,suffix,ht,hcorr,htok⟩ := scanTag_accepts p hc (original_tag_ok h hs)
  rw [ht]
  unfold propertyScanFollowerOk
  rcases he with he|he
  · simp [source_follower_native hcorr he]
  · have hlex := tag_colon_verbatim h he.1
    have hp' : p.advance.peek?=some '<' := by
      obtain ⟨_,_,rfl⟩ := tag_head h
      have haa := advance_corr hc (by decide : '!'≠'\n') (by decide : '!'≠'\r')
      rw [peek_eq_head_of_corr haa]
      rename_i rest col
      cases rest <;> simp_all
    have hflow : t.inFlow=p.inFlow := by
      unfold ScannerState.inFlow
      rw [L4YAML.Proofs.ScannerCorrectness.scanTag_preserves_flowLevel p t ht]
    simp [colon_guard_native hcorr he hflow (verbatim_token ht hp')]

/-- End evidence from the original grammar boundary, not only a
maximality test on the tag/anchor collector. -/
def SafePropertyEnd (flow : Bool) (q : SurfPos) : Prop :=
  0<q.col → PropertyEnd flow q

lemma property_sep {flow : Bool} {n : Nat} {c : YamlContext} {q r : SurfPos}
    (h : SSeparate n c q r) : SafePropertyEnd flow q :=
  fun hc => .inl (sep_follower (sep_sepHead h hc) hc)

lemma property_comments {flow : Bool} {q r : SurfPos} (h : SSLComments q r) :
    SafePropertyEnd flow q := by
  intro hc
  rcases sslComments_shape' h with ⟨_,hz⟩|he
  · omega
  · exact .inl (sep_follower he hc)

lemma property_opt_sep {flow : Bool} {n : Nat} {c : YamlContext} {q r : SurfPos}
    (h : GOpt (SSeparate n c) q r) (hr : SafePropertyEnd flow r) : SafePropertyEnd flow q := by
  cases h with
  | none => exact hr
  | some _ h => exact property_sep h

lemma property_key_follow {q : SurfPos} (h : KeyFollow q) : SafePropertyEnd false q := by
  obtain ⟨t,hs,hc⟩ := h
  obtain ⟨rest,col,rfl,hblank⟩ := colonAt_shape hc
  apply property_opt_sep (n:=0) (c:=.blockKey) hs
  intro _
  right
  refine ⟨rfl,?_⟩
  cases rest with
  | nil => rfl
  | cons d ds =>
    change (isWhiteSpaceBool d || isLineBreakBool d || (false && _))=true
    rcases hblank d ds rfl with rfl|rfl|rfl|rfl <;> rfl

lemma property_ordinary_colon {q r : SurfPos}
    (hl : GLit ':' q r)
    (h : GrammarRoleTape.OrdinaryColonFollow r.chars) : SafePropertyEnd true q := by
  cases hl
  rename_i rest col
  intro _
  right
  refine ⟨rfl,?_⟩
  cases rest with
  | nil => rfl
  | cons d ds =>
    obtain ⟨h,hb,hc⟩ := h
    simp only [ColonFollow] at h
    rcases h with rfl|rfl|rfl|rfl|h
    all_goals try rfl
    simp [isFlowIndicatorProp] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> simp_all <;> decide

lemma property_estop {q : SurfPos} (h : EStop q) : SafePropertyEnd true q := by
  intro _
  obtain ⟨cs,col⟩ := q
  left
  cases cs with
  | nil => simp [EStop] at h
  | cons d ds => rcases h with rfl|rfl|rfl <;> rfl

lemma property_efollow {n : Nat} {c : YamlContext} {q : SurfPos} (h : EFollow n c q) :
    SafePropertyEnd true q := by
  obtain ⟨t,hs,he⟩ := h
  exact property_opt_sep hs (property_estop he)

end L4YAML.Tests.Guards.GrammarPropertyFollower
