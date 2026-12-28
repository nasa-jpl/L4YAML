/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.PropWalkPrice

/-!
# `HeadPeel .bare`: the head peeled at a property with none in front (item 962)

Outside flow with no property in front, a finished reading of the head stops in front of the property, or is read by
the head behind it with every level kept.  Capstone: 7.7 `parse_iff_grammar`, through `HereLeaf .anchor` and `.tag`
(`PropWalkPrice.hereLeaf_prop_of`), both open.

The core is `node_peel`: a block node read at a property is comments, the same node behind the property, or a mapping's
first key at it.  The park's production behind the property is the one in front (`PropBehind.run`), so only the key
changes form: behind the property it is `PropKey` or the bare `:` (`key_peel`).

Indices (Rule 8): `a`, `q`, `x`, `m`, `u` surface positions, `n` the production's indentation, `i`, `s`, `s'` the input
and two scanner states.  None ranges over the scan's history; no lemma has a `TraceOf` premise.
Rows: `Tests/AdversarialInstantiation/HeadPeelBareRows.lean`.
-/

namespace L4YAML.Tests.Guards.HeadPeelBare
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf mapTail_of_entries)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.NodeWalkPrice (Front bareFront)
open L4YAML.Tests.Guards.PropWalkPrice

/-- The property at `q` ends at `x`. -/
def EndsAt (q x : SurfPos) : Prop := ∀ y, Prop1 q y → TagStop y → y = x

lemma prop_ns {q : SurfPos} (h : Hd PropP q) : Hd NsP q :=
  h.mono fun _ _ p => by rcases p with rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- No property where the separations end at another character. -/
lemma prop_clash {P : Char → List Char → Prop} {a x : SurfPos} (hq : Hd PropP (skipSep a)) (hs : skipSep a = skipSep x)
    (hx : Hd P x) (hP : ∀ ch r, P ch r → NsP ch r ∧ ¬ PropP ch r) : False := by
  rw [hs, skipSep_stop (nsP_sepStop (hx.mono fun _ _ h => (hP _ _ h).1))] at hq
  exact hq.clash hx fun _ _ q p => (hP _ _ p).2 q

/-- A position behind `a` at the end of a property. -/
def Behind (a x : SurfPos) : Prop := 1 ≤ x.col ∧ x.chars <:+ a.chars

lemma Behind.of_skip {a x : SurfPos} (h : Behind (skipSep a) x) : Behind a x :=
  ⟨h.1, h.2.trans (skip_suffix _ _ _)⟩

/-- A run of properties, its first taken off. -/
lemma props_peel {n : Nat} {c : YamlContext} {q P x : SurfPos} {ev : List Event} (hE : EndsAt q x)
    (h : TCNsProperties n c q P ev) (hP : TagStop P) :
    Behind q x ∧ (P = x ∨ (SSeparate n c x (skipSep x) ∧ ∃ e, TCNsProperties n c (skipSep x) P e)) := by
  obtain ⟨P₁, t, ⟨h1, r⟩ | ⟨h1, r⟩⟩ := props_split h hP
  · obtain rfl := hE _ (.inl h1) t
    exact ⟨⟨prop1_col (.inl h1), scNsTagProperty_suffix h1⟩, r.imp (·.1.symm) fun r => ⟨r.1, prop1_props (.inr r.2.1)⟩⟩
  · obtain rfl := hE _ (.inr h1) t
    exact ⟨⟨prop1_col (.inr h1), scNsAnchorProperty_suffix h1⟩,
      r.imp (·.1.symm) fun r => ⟨r.1, prop1_props (.inl r.2.1)⟩⟩

lemma prop_tabNext {n : Nat} {c : YamlContext} {a q P : SurfPos} {ev : List Event} (h : TCNsProperties n c q P ev) :
    TopTabOk n a q := .of_next <| by
  obtain ⟨_, _, _, rfl, rfl | rfl⟩ := props_hd h <;> rfl

/-- A flow node read at a property, the property taken off. -/
lemma flow_peel {n : Nat} {c : YamlContext} {q m x : SurfPos} {ev : List Event} (hE : EndsAt q x) (hq : Hd PropP q)
    (h : TFlowNode n c q m ev) (hm : ∀ {e}, TCNsProperties n c q m e → TagStop m) : Behind q x ∧ (m = x ∨ ∃ s₂ e, SSeparate n c x s₂ ∧
      (c = .flowOut → TopTabOk n x s₂) ∧ TFlowNode n c s₂ m e) := by
  rcases flow_props_split h hq with ⟨P, s₂, _, _, hp, hs, ht, hc, -⟩ | hp
  · obtain ⟨hb, rfl | ⟨hs', e', hp'⟩⟩ := props_peel hE hp (sepHead_tagStop (sep_sepHead hs (props_col hp)))
    · exact ⟨hb, .inr ⟨s₂, _, hs, ht, .content _ _ _ _ _ hc⟩⟩
    · exact ⟨hb, .inr ⟨_, _, hs', fun _ => prop_tabNext hp', .propsContent _ _ _ _ _ _ _ _ hp' hs ht hc⟩⟩
  · obtain ⟨hb, rfl | ⟨hs', e', hp'⟩⟩ := props_peel hE hp (hm hp)
    · exact ⟨hb, .inl rfl⟩
    · exact ⟨hb, .inr ⟨_, _, hs', fun _ => prop_tabNext hp', .propsEmpty _ _ _ _ _ hp'⟩⟩

lemma comments_tagStop {a m : SurfPos} (h : SSLComments a m) (hc : 1 ≤ a.col) : TagStop a := by
  rcases sslComments_shape' h with ⟨-, h0⟩ | h
  · omega
  · exact sepHead_tagStop h

/-- A tab-led landing seen from a later position is one seen from the earlier. -/
lemma topTab_behind {n : Nat} {a x b : SurfPos} (h : TopTabOk n a b) (hx : x.chars <:+ a.chars)
    (hb : b.chars <:+ x.chars) : TopTabOk n x b := by
  intro hn ht
  refine h hn ?_
  obtain ⟨p, hp⟩ := hb
  obtain ⟨r, hr⟩ := hx
  have h1 : span x b = p := by unfold span; rw [← hp]; simp
  have h2 : span a b = r ++ p := by unfold span; rw [← hr, ← hp, ← List.append_assoc, List.length_append,
    Nat.add_sub_cancel, List.take_left']; rfl
  simp only [lineTabLed, h1, h2, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
  obtain ⟨⟨hl, h3⟩, h4⟩ := ht
  have hd : (r ++ p).drop ((r ++ p).length - b.col) = p.drop (p.length - b.col) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]; congr 1; simp; omega
  rw [hd]
  exact ⟨⟨by simp; omega, h3⟩, h4⟩

/-- A block scalar's properties, the first taken off. -/
lemma scalar_peel {n : Nat} {c : YamlContext} {a s₁ s₂ x : SurfPos} {ev : List Event} (hE : EndsAt (skipSep a) x)
    (hq : Hd PropP (skipSep a)) (hs : SSeparate n c a s₁)
    (ho : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) s₁ s₂ ev) (ht : TopTabOk n a s₂) (hb : Hd BarP s₂) :
    Behind a x ∧ s₁ = skipSep a ∧ TopTabOk n x s₂ ∧
      ∃ s₁' e, SSeparate n c x s₁' ∧ TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) s₁' s₂ e := by
  rcases optPropsSep_cases ho with ⟨rfl, -⟩ | ⟨P, hp, hs2⟩
  · exact (prop_clash hq (sep_skip hs) hb fun _ _ p => by
      rcases p with rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, by rintro (h | h) <;> cases h⟩).elim
  · obtain rfl := sep_det hs (nsP_sepStop (prop_ns (props_hd hp)))
    obtain ⟨hx, rfl | ⟨hs', e', hp'⟩⟩ := props_peel hE hp (sepHead_tagStop (sep_sepHead hs2 (props_col hp)))
    · exact ⟨hx.of_skip, rfl, topTab_behind ht hx.of_skip.2 (sSeparate_suffix hs2), s₂, _, hs2, .none _⟩
    · exact ⟨hx.of_skip, rfl, topTab_behind ht hx.of_skip.2 ((sSeparate_suffix hs2).trans ((tprops_suffix hp').trans
        (sSeparate_suffix hs'))), _, _, hs', .some _ _ _ (.mk _ _ _ _ _ hp' ⟨hs2, rfl⟩)⟩

/-- A collection's properties, the first taken off; or the collection's first entry stands at the property. -/
lemma coll_peel {n : Nat} {c : YamlContext} {a s₁ s₂ x : SurfPos} {ev : List Event} (hE : EndsAt (skipSep a) x)
    (ho : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) a s₁ ev) (hc : SSLComments s₁ s₂) :
    s₁ = a ∨ (Behind a x ∧ SSeparate n c a (skipSep a) ∧
      ∃ s₁' e, TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) x s₁' e ∧ SSLComments s₁' s₂) := by
  rcases optSepProps_cases ho with ⟨rfl, -⟩ | ⟨hs, hp⟩
  · exact .inl rfl
  · obtain ⟨hx, rfl | ⟨hs', e', hp'⟩⟩ := props_peel hE hp (comments_tagStop hc (props_col hp))
    · exact .inr ⟨hx.of_skip, hs, _, _, .none _, hc⟩
    · exact .inr ⟨hx.of_skip, hs, _, _, .some _ _ _ (.mk _ _ _ _ _ ⟨hs', rfl⟩ hp'), hc⟩

/-- `entry_key` at a property. -/
lemma entry_key' {k : Nat} {q m : SurfPos} {ev : List Event} (h : TBlockMapEntry k q m ev) (hq : Hd PropP q) :
    ∃ u e₁ e₂, TImplicitKey q u e₁ ∧ TSeq (Lift (GLit ':')) (Val k) u m e₂ := by
  have no : ∀ {d : Char} {b : SurfPos}, d = '?' ∨ d = ':' → GLit d q b → False := by
    rintro d b hd hl
    obtain ⟨_, _, _, rfl, p⟩ := hq
    cases hl; rcases hd with rfl | rfl <;> rcases p with p | p <;> cases p
  cases h with
  | explicit _ _ _ _ _ _ _ _ _ hl => exact (no (.inl rfl) hl).elim
  | explicitEmpty _ _ _ _ _ hl => exact (no (.inl rfl) hl).elim
  | implicitKeyNode _ _ s₁ s₂ _ e₁ e₂ hk hl hn => exact ⟨s₁, _, _, hk, .mk _ _ _ [] _ ⟨hl, rfl⟩ (.left _ _ _ hn)⟩
  | implicitKeyEmpty _ _ s₁ s₂ _ _ hk hl hc => exact ⟨s₁, _, _, hk, .mk _ _ _ [] _ ⟨hl, rfl⟩ (.right _ _ _ ⟨hc, rfl⟩)⟩
  | emptyKeyNode _ _ _ _ _ hl => exact (no (.inr rfl) hl).elim
  | emptyKeyEmpty _ _ _ _ hl => exact (no (.inr rfl) hl).elim

/-- An entry at a property and the mapping's other entries: a mapping's first key there. -/
lemma keyAt_of {q m b : SurfPos} {e₁ e₂ : List Event} (h : TBlockMapEntry q.col q m e₁) (hq : Hd PropP q)
    (ht : TCompactMapTail q.col m b e₂) : ∃ e, KeyAt q b e := by
  obtain ⟨u, k₁, k₂, hk, hv⟩ := entry_key' h hq
  cases hv; rename_i hc hv
  exact ⟨_, u, k₁, _, hk, rfl, .mk _ _ _ _ _ hc (.mk _ _ _ _ _ hv ht)⟩

/-- **A block node read at a property**: comments, the same node behind the property, or a mapping's first key. -/
lemma node_peel {n : Nat} {c : YamlContext} {a m x : SurfPos} {ev : List Event} (hn : n ≤ a.col)
    (hE : EndsAt (skipSep a) x) (hq : Hd PropP (skipSep a)) (h : TBlockNode n c a m ev) :
    SSLComments a m ∨ (n ≤ (skipSep a).col ∧ ((Behind a x ∧ ∃ e, TBlockNode n c x m e) ∨ ∃ e, KeyAt (skipSep a) m e)) := by
  cases h with
  | blockLiteral _ _ _ _ _ _ _ hs ho ht hl hb =>
    obtain ⟨hx, rfl, ht', _, _, hs', ho'⟩ := scalar_peel hE hq hs ho ht (scl_head (.inl hl))
    exact .inr ⟨sep_ge hs hn, .inl ⟨hx, _, .blockLiteral _ _ _ _ _ _ _ hs' ho' ht' hl hb⟩⟩
  | blockFolded _ _ _ _ _ _ _ hs ho ht hl hb =>
    obtain ⟨hx, rfl, ht', _, _, hs', ho'⟩ := scalar_peel hE hq hs ho ht (scl_head (.inr hl))
    exact .inr ⟨sep_ge hs hn, .inl ⟨hx, _, .blockFolded _ _ _ _ _ _ _ hs' ho' ht' hl hb⟩⟩
  | blockSeq _ _ k _ _ _ _ _ _ ho hc he =>
    rcases coll_peel hE ho hc with rfl | ⟨hx, hs, _, _, ho', hc'⟩
    · obtain ⟨y, hy, hd⟩ := seqEntries_first he
      exact (prop_clash hq ((sslComments_skip hc).trans (sindent_skip hy)) hd fun _ _ p =>
        ⟨indP_ns ⟨by decide, by decide⟩ p, by rintro (h | h) <;> exact absurd (p.1 ▸ h) (by decide)⟩).elim
    · exact .inr ⟨sep_ge hs hn, .inl ⟨hx, _, .blockSeq _ _ k _ _ _ _ _ _ ho' hc' he⟩⟩
  | blockMap _ _ k _ s₁ s₂ _ _ _ ho hc he =>
    rcases coll_peel hE ho hc with h | ⟨hx, hs, _, _, ho', hc'⟩
    · subst h
      have at_q : ∀ {y m' e}, SIndent (n + k) s₂ y → TBlockMapEntry (n + k) y m' e →
          y = skipSep s₁ ∧ (skipSep s₁).col = n + k := fun hy hen => by
        obtain ⟨-, h1, h2⟩ := indent_land (sslComments_end hc) hy ((mapEntry_head hen).mono fun _ _ => mapP_ns)
        rw [sslComments_skip hc, ← h1]; exact ⟨rfl, h2⟩
      cases he with
      | single _ _ y _ _ hi hen =>
        obtain ⟨rfl, hc⟩ := at_q hi hen
        exact .inr ⟨by omega, .inr (keyAt_of (hc ▸ hen) hq (.nil _ _))⟩
      | cons _ _ y _ _ _ _ hi hen hl ht =>
        obtain ⟨rfl, hc⟩ := at_q hi hen
        exact .inr ⟨by omega, .inr (keyAt_of (hc ▸ hen) hq (hc ▸ mapTail_of_entries ht hl))⟩
    · exact .inr ⟨sep_ge hs hn, .inl ⟨hx, _, .blockMap _ _ k _ _ _ _ _ _ ho' hc' he⟩⟩
  | flowInBlock _ _ _ _ _ _ _ hs _ hf hc =>
    obtain rfl := sep_det hs (nsP_sepStop ((flowNode_head hf).mono fun _ _ => flowP_ns))
    obtain ⟨hx, rfl | ⟨s₂, _, hs', ht', hf'⟩⟩ := flow_peel hE hq hf fun hp => comments_tagStop hc (props_col hp)
    · exact .inr ⟨sep_ge hs hn, .inl ⟨hx.of_skip, _, .emptyNode _ _ _ _ hc⟩⟩
    · exact .inr ⟨sep_ge hs hn, .inl ⟨hx.of_skip, _, .flowInBlock _ _ _ _ _ _ _ hs' (ht' rfl) hf' hc⟩⟩
  | emptyNode _ _ _ _ hc => exact .inl hc

/-- What a block production reads at a property: comments, a production `P` behind it, or a mapping's first key. -/
def Peeled (P : TRel) (a x m : SurfPos) : Prop :=
  (Behind a x ∧ ∃ e, P x m e) ∨ ∃ e, KeyAt (skipSep a) m e

/-- `node_peel` behind an indicator at column `n`. -/
lemma indented_peel {n : Nat} {c : YamlContext} {a m x : SurfPos} {ev : List Event} (hcol : a.col = n + 1)
    (hE : EndsAt (skipSep a) x) (hq : Hd PropP (skipSep a)) (h : TBlockIndented n c a m ev) :
    SSLComments a m ∨ (n ≤ (skipSep a).col ∧ Peeled (TAlt (TBlockNode (n + 1) c) (Lift SSLComments)) a x m) := by
  cases h with
  | compactSeq _ _ k _ s₁ _ _ hi hs =>
    cases hs; rename_i hl _
    cases hl
    exact (prop_clash (P := fun ch _ => ch = '-') hq (sindent_skip hi) ⟨_, _, _, rfl, rfl⟩ fun _ _ p => by
      subst p; exact ⟨⟨by decide, by decide⟩, by rintro (h | h) <;> cases h⟩).elim
  | compactMap _ _ k _ s₁ _ _ hi hs =>
    cases hs; rename_i y e₁ e₂ he ht
    obtain rfl : skipSep a = s₁ := by
      rw [sindent_skip hi, skipSep_stop (nsP_sepStop ((mapEntry_head he).mono fun _ _ => mapP_ns))]
    have hw : (skipSep a).col = n + 1 + k := by rw [sindent_col hi, hcol]
    exact .inr ⟨by omega, .inr (keyAt_of (hw ▸ he) hq (hw ▸ ht))⟩
  | node _ _ _ _ _ hn =>
    rcases node_peel (by omega) hE hq hn with hc | ⟨hw, ⟨hx, e, h⟩ | h⟩
    · exact .inl hc
    · exact .inr ⟨by omega, .inl ⟨hx, e, .left _ _ _ h⟩⟩
    · exact .inr ⟨by omega, .inr h⟩
  | empty _ _ _ _ hc => exact .inl hc

/-- A bare document read at a property. -/
lemma bare_peel {a m x : SurfPos} {ev : List Event} (hE : EndsAt (skipSep a) x) (hq : Hd PropP (skipSep a))
    (h : TLBareDocument a m ev) : SSLComments a m ∨ Peeled TLBareDocument a x m := by
  cases h with
  | mk _ _ _ hn hf =>
    rcases node_peel (Nat.zero_le _) hE hq hn with hc | ⟨-, ⟨hx, e, h⟩ | h⟩
    · exact .inl hc
    · obtain ⟨p, hp⟩ := hx.2
      exact .inr (.inl ⟨hx, e, .mk _ _ _ h (ForbiddenFree.tail hf hp.symm fun h0 => absurd h0 (by have := hx.1; omega))⟩)
    · exact .inr (.inr h)

/-- Any document read at a property is a bare one. -/
lemma optAny_peel {a m x : SurfPos} {ev : List Event} (hE : EndsAt (skipSep a) x) (hq : Hd PropP (skipSep a))
    (h : TOpt TLAnyDocument a m ev) : skipSep m = skipSep a ∨ Peeled TLBareDocument a x m := by
  have no : ∀ {P : Char → List Char → Prop}, Hd P a → (∀ ch r, P ch r → ch = '%' ∨ ch = '-') → False := fun hd hP =>
    prop_clash hq rfl hd fun _ _ p => by
      rcases hP _ _ p with rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, by rintro (h | h) <;> cases h⟩
  cases h with
  | none => exact .inl rfl
  | some _ _ _ h =>
    cases h with
    | directive _ _ _ h => exact (no (dirDoc_hd h) fun _ _ => .inl).elim
    | explicit _ _ _ h => exact (no (explicit_hd h).2 fun _ _ => .inr).elim
    | bare _ _ _ h => exact (bare_peel hE hq h).imp (fun hc => (sslComments_skip hc).symm) id

/-- A mapping's first key read at a property, behind the property: its rest or the bare `:`. -/
lemma key_peel {q m x : SurfPos} {ev : List Event} (hE : EndsAt q x) (hq : Hd PropP q) (h : KeyAt q m ev) :
    (∃ u e r col, TImplicitKey q u e ∧ u = ⟨':' :: r, col⟩) ∧ ∃ e, PropKey q.col x m e ∨ ColonVal q.col x m e := by
  obtain ⟨u, e₁, e₂, hk, -, hv⟩ := h
  cases hv; rename_i u₁ x₁ x₂ hl hv
  obtain ⟨hl, -⟩ := hl
  have hu : ∃ r col, u = ⟨':' :: r, col⟩ := by cases hl; exact ⟨_, _, rfl⟩
  obtain ⟨r, col, hu⟩ := hu
  refine ⟨⟨u, _, r, col, hk, hu⟩, ?_⟩
  cases hk with
  | jsonKey _ s₁ _ _ hf ho =>
    have hs : TagStop s₁ := by
      cases ho with
      | none => rw [hu]; simp [TagStop]
      | some _ hs => cases hs with
        | whites _ _ hg => cases hg; rename_i hw _; exact sepHead_tagStop (sswhite_head hw)
        | startOfLine => rw [hu]; simp [TagStop]
    obtain ⟨-, rfl | ⟨s₂, _, hs', -, hf'⟩⟩ := flow_peel hE hq hf fun _ => hs
    · exact ⟨_, .inr (.mk _ _ _ [] _ ⟨⟨u, ho, hl⟩, rfl⟩ hv)⟩
    · exact ⟨_, .inl (.mk _ _ _ [] _ ⟨hs', rfl⟩ (.mk _ _ _ _ _ hf' (.mk _ _ _ [] _ ⟨ho, rfl⟩ (.mk _ _ _ [] _ ⟨hl, rfl⟩ hv))))⟩
  | yamlKey _ _ _ hp _ => exact (hq.clash (contentHead_flowHead (plain_contentHead hp)) fun _ _ p q => q.2 p).elim

/-- A reading that stops in front of the property, where a tail can start. -/
def Stops (s : ScannerState) (a m : SurfPos) : Prop :=
  skipSep m = skipSep a ∧ (m.col = 0 ∨ m.chars = [] ∨ levelsOf s = [])

/-- A reading at the top level's column or right of it: the park's production behind the property, or a first key. -/
def Reads (i : String) (s s' : ScannerState) (a x m : SurfPos) : Prop :=
  topWidth s ≤ (skipSep a).col ∧ ((levelsOf s' = levelsOf s → ∃ e, PropNode i s' x m e) ∨ ∃ e, KeyAt (skipSep a) m e)

/-- **The park's production read at a property with none in front**: it stops in front of the property, or is read
behind it. -/
lemma park_peel {i : String} {s s' : ScannerState} {a m x : SurfPos} {ev : List Event} (hp : (propsOf s).isEmpty = true)
    (hp' : levelsOf s' = levelsOf s → (propsOf s').isEmpty = false ∧ parkOf s' = parkOf s)
    (hE : EndsAt (skipSep a) x) (hq : Hd PropP (skipSep a)) (h : Node i s a m ev)
    (hv : parkOf s = .value → explicitKey i s (topWidth s) = false → topWidth s + 1 ≤ a.col)
    (hi : parkOf s = .blockEntry ∨ parkOf s = .key ∨ (parkOf s = .value ∧ explicitKey i s (topWidth s) = true) →
      a.col = topWidth s + 1)
    (hD : parkOf s = .streamStart ∨ parkOf s = .documentStart ∨ parkOf s = .documentEnd ∨ parkOf s = .directive →
      levelsOf s = []) : Stops s a m ∨ Reads i s s' a x m := by
  have com : SSLComments a m → Stops s a m := fun hc => by
    refine ⟨(sslComments_skip hc).symm, ?_⟩
    rcases comments_stop hc with h | h | ⟨h, h'⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inl (h ▸ h')
  -- one production `P` of the park, behind the property
  have mk : ∀ {P : TRel}, topWidth s ≤ (skipSep a).col → Peeled P a x m →
      (levelsOf s' = levelsOf s → ∀ {e}, P x m e → PropNode i s' x m e) → Stops s a m ∨ Reads i s s' a x m :=
    fun hw h hN => .inr ⟨hw, h.imp_left fun ⟨_, e, hb⟩ hk => ⟨e, hN hk hb⟩⟩
  have wid : levelsOf s' = levelsOf s → topWidth s' = topWidth s := fun h => by simp [topWidth, h]
  -- a document, behind separations that keep where the property stands
  have opt : ∀ {a₁ : SurfPos} {e}, levelsOf s = [] → skipSep a₁ = skipSep a → TOpt TLAnyDocument a₁ m e →
      (levelsOf s' = levelsOf s → ∀ {e}, TLBareDocument x m e → PropNode i s' x m e) → Stops s a m ∨ Reads i s s' a x m := by
    intro a₁ e hl hs hd hN
    rcases optAny_peel (hs ▸ hE) (hs ▸ hq) hd with h | ⟨_, e, hb⟩ | h
    · exact .inl ⟨h.trans hs, .inr (.inr hl)⟩
    · exact .inr ⟨by simp [topWidth, hl], .inl fun hk => ⟨e, hN hk hb⟩⟩
    · exact .inr ⟨by simp [topWidth, hl], .inr (hs ▸ h)⟩
  cases hpk : parkOf s <;> simp only [Node, hpk] at h
  case streamStart =>
    simp only [hp, ↓reduceIte] at h
    cases h; rename_i a₁ _ _ hpre hdoc
    refine opt (hD (.inl hpk)) ?_ hdoc fun hk _ hb => by simpa [PropNode, Node, Val, (hp' hk).2, hpk, (hp' hk).1] using hb
    cases hpre.1 with
    | comments _ _ hc => exact (gstar_slComment_skip hc).symm
    | bom rest col _ hc =>
      rw [skipSep_stop (by simp [SepStop])] at hq
      obtain ⟨_, _, _, heq, hcp⟩ := hq
      cases heq; rcases hcp with h | h <;> cases h
  case documentStart =>
    have hl := hD (.inr (.inl hpk))
    rcases body_cases h with hb | hc
    · rcases bare_peel hE hq hb with hc | h
      · exact .inl (com hc)
      · exact mk (by simp [topWidth, hl]) h fun hk _ hb => by
          simp only [PropNode, Node, (hp' hk).2, hpk]; exact .left _ _ _ hb
    · exact .inl (com hc.1)
  case documentEnd =>
    simp only [hp, ↓reduceIte] at h
    cases h; rename_i a₁ _ _ hc h
    cases h; rename_i a₂ _ _ hc' hdoc
    exact opt (hD (.inr (.inr (.inl hpk)))) ((sslComments_skip hc.1).trans (gstar_slComment_skip hc'.1)).symm hdoc
      fun hk _ hb => by simpa [PropNode, Node, Val, (hp' hk).2, hpk, (hp' hk).1] using hb
  case directive =>
    cases h; rename_i a₁ _ _ hc h
    cases h; rename_i a₂ _ _ hd h
    cases h; rename_i a₃ _ _ he _
    have hs : skipSep a = skipSep a₁ := hc.1.elim (gstar_slComment_skip ·) (sslComments_skip ·)
    exact (prop_clash hq hs (dirs_head hd (by cases he.1; exact ⟨_, _, _, rfl, rfl⟩)) fun _ _ p => by
      rcases p with rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, by rintro (h | h) <;> cases h⟩).elim
  case value =>
    split at h
    · rename_i hx
      rcases indented_peel (hi (.inr (.inr ⟨hpk, hx⟩))) hE hq h with hc | ⟨hw, h⟩
      · exact .inl (com hc)
      · exact mk hw h fun hk _ hb => by simpa [PropNode, Node, Val, (hp' hk).2, hpk, wid hk] using hb
    · rename_i hx
      cases h with
      | left _ _ _ h =>
        rcases node_peel (hv hpk (by simpa using hx)) hE hq h with hc | ⟨hw, h⟩
        · exact .inl (com hc)
        · exact mk (P := TBlockNode (topWidth s + 1) .blockOut) (by omega) h fun hk _ hb => by
            simp only [PropNode, Val, (hp' hk).2, hpk, wid hk]; exact .left _ _ _ hb
      | right _ _ _ h => exact .inl (com h.1)
  case blockEntry =>
    rcases indented_peel (hi (.inl hpk)) hE hq h with hc | ⟨hw, h⟩
    · exact .inl (com hc)
    · exact mk hw h fun hk _ hb => by simpa [PropNode, Node, Val, (hp' hk).2, hpk, wid hk] using hb
  case key =>
    rcases indented_peel (hi (.inr (.inl hpk))) hE hq h with hc | ⟨hw, h⟩
    · exact .inl (com hc)
    · exact mk hw h fun hk _ hb => by simpa [PropNode, Node, Val, (hp' hk).2, hpk, wid hk] using hb
  case finished => exact h.elim
  case other => exact h.elim

/-- No `:` where the separations end at a property. -/
lemma colonVal_prop {k : Nat} {a b : SurfPos} {e : List Event} (h : ColonVal k a b e) (hq : Hd PropP (skipSep a)) : False := by
  cases h; rename_i hl _
  obtain ⟨⟨m, ho, hc⟩, -⟩ := hl
  have hs : skipSep a = skipSep m := by
    cases ho with
    | none => rfl
    | some _ hs => exact sepInLine_skip hs
  cases hc
  exact prop_clash (P := fun ch _ => ch = ':') hq hs ⟨_, _, _, rfl, rfl⟩ fun _ _ p => by
    subst p; exact ⟨⟨by decide, by decide⟩, by rintro (h | h) <;> cases h⟩

/-- **`HeadPeel .bare`.** -/
lemma headPeel_bare : HeadPeel .bare := by
  rintro i s s' m b fin e₁ e₂ e₃ ⟨hf, hp⟩ st hx hH - - -
  obtain ⟨hv, hi, hD⟩ := bareFront st.path hf hp
  have hq : Hd PropP (at_ i s) := by
    have h := st.head
    revert h; rcases at_ i s with ⟨_ | ⟨ch, r⟩, col⟩
    · simp
    · intro h; exact ⟨ch, r, col, rfl, by simpa [PropP] using h⟩
  have hE : EndsAt (at_ i s) (surf i s') := fun y h t => st.extent y h.symm t
  simp only [BlockHead, hp, ↓reduceIte] at hH
  by_cases hfin : parkOf s = .finished
  · simp only [hfin, ↓reduceIte] at hH
    cases hH with
    | left _ _ _ h => exact .inl ⟨(done_skip h).1, (done_stop h).imp id .inl⟩
    | right _ _ _ h => exact (colonVal_prop h.2 hq).elim
  simp only [hfin, ↓reduceIte] at hH
  rcases park_peel hp (fun h => ⟨st.behind.props, (st.behind.run h).1⟩) hE hq hH hv hi hD with
    h | ⟨hw, h⟩
  · exact .inl h
  -- the levels are kept, and the head behind the property reads one of its alternatives
  have hk : levelsOf s' = levelsOf s := (st.behind.cut hf).trans (cut_top _ hw)
  refine .inr ⟨hk, ?_⟩
  simp only [BlockHead, st.behind.props, Bool.false_eq_true, ↓reduceIte]
  rcases h with h | ⟨e, h⟩
  · obtain ⟨e, h⟩ := h hk
    exact ⟨e, hx, .right _ _ _ (.right _ _ _ (.right _ _ _ (.left _ _ _ h)))⟩
  · obtain ⟨⟨u, _, r, col, hku, hu⟩, e, h⟩ := key_peel hE hq h
    obtain ⟨ho, hc⟩ := st.behind.saved hf (.inl hp) u _ r col hku hu
    refine ⟨e, hx, .right _ _ _ (.right _ _ _ (.right _ _ _ (.right _ _ _ ?_)))⟩
    rcases h with h | h
    · exact .left _ _ _ ⟨ho, hc ▸ h⟩
    · exact .right _ _ _ ⟨ho, hc ▸ h⟩

#print axioms headPeel_bare

end L4YAML.Tests.Guards.HeadPeelBare
