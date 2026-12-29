module

public import Tests.Guards.Proofs.HereBlockPrice

/-!
# Item 1005 — the park's production read at a block scalar's `|` or `>`

`ScalarRead` (`HereBlockPrice`) is not proved here.  Proved: outside flow with no property in front, the park's
production (`Node`) read from a position whose separations end at `|` or `>` reads nothing but separations, or reads the
scalar to the scanner's stop under the park's node indentation and then comments (`park_bar`).
-/

@[expose] public section

namespace L4YAML.Tests.Guards.ScalarReadPrice
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere

/-- A block scalar at `q` under a node's `n`: the scanner's stop, then comments. -/
def BarAt (n : Nat) (q b : SurfPos) : Prop := ∃ p, blockScalarStop n q = some p ∧ SSLComments p b

/-- The indentation of the node a park outside flow owes: one past the top level behind an indicator, 0 at a document. -/
def nodeN (s : ScannerState) : Nat :=
  if parkOf s = .value ∨ parkOf s = .blockEntry ∨ parkOf s = .key then topWidth s + 1 else 0

/-- No entry of a collection, flow node, property, marker or directive starts at a scalar's `|` or `>`. -/
lemma bar_clash {q : SurfPos} {P : Char → List Char → Prop} (hq : Hd BarP q) (h : Hd P q)
    (hP : ∀ ch r, P ch r → ch ≠ '|' ∧ ch ≠ '>') : False :=
  hq.clash h fun _ _ p q => by
    rcases p with rfl | rfl
    · exact (hP _ _ q).1 rfl
    · exact (hP _ _ q).2 rfl

lemma mapP_bar (ch : Char) (r : List Char) (h : MapP ch r) : ch ≠ '|' ∧ ch ≠ '>' := by
  rcases h with h | h | h
  · exact ⟨h.2.2.1, h.2.2.2.1⟩
  · rw [h.1]; decide
  · rw [h.1]; decide

/-- A block collection's first entry is not at a `|` or `>`. -/
lemma coll_bar {n k : Nat} {c : YamlContext} {a s₁ s₂ x : SurfPos} {ev : List Event} {P : Char → List Char → Prop}
    (hq : Hd BarP (skipSep a)) (ho : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) a s₁ ev)
    (hc : SSLComments s₁ s₂) (hi : SIndent k s₂ x) (hx : Hd P x) (hns : ∀ ch r, P ch r → NsP ch r)
    (hP : ∀ ch r, P ch r → ch ≠ '|' ∧ ch ≠ '>') : False := by
  rcases optSepProps_cases ho with ⟨rfl, -⟩ | ⟨-, hp⟩
  · obtain ⟨-, e, -⟩ := indent_land (sslComments_end hc) hi (hx.mono hns)
    rw [sslComments_skip hc, ← e] at hq
    exact bar_clash hq hx hP
  · exact bar_clash hq (props_hd hp) fun _ _ h => by rcases h with rfl | rfl <;> decide

/-- **A block node read at `|` or `>`**: it is empty, or the scalar to the scanner's stop and its comments. -/
lemma node_bar {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (h : TBlockNode n c a b e)
    (hq : Hd BarP (skipSep a)) : (SSLComments a b ∧ e = []) ∨ BarAt n (skipSep a) b := by
  have key : ∀ {s₁ s₂ : SurfPos} {ev : List Event} {m : SurfPos}, SSeparate n c a s₁ →
      TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) s₁ s₂ ev → SCLLiteral n s₂ m ∨ SCLFolded n s₂ m →
      s₂ = skipSep a := by
    intro s₁ s₂ ev m hsep ho hsc
    have st := nsP_sepStop ((scl_head hsc).mono fun _ _ => barP_ns)
    rcases optPropsSep_cases ho with ⟨rfl, -⟩ | ⟨P, hp, -⟩
    · exact sep_det hsep st
    · have e₁ := sep_det hsep (nsP_sepStop ((props_hd hp).mono fun _ _ => propP_ns))
      subst e₁
      exact (bar_clash hq (props_hd hp) fun _ _ h => by rcases h with rfl | rfl <;> decide).elim
  cases h with
  | blockLiteral _ _ _ _ _ _ _ hsep ho _ hl he =>
    obtain ⟨p, hp, -, hc⟩ := he
    exact .inr ⟨p, key hsep ho (.inl hl) ▸ hp, hc⟩
  | blockFolded _ _ _ _ _ _ _ hsep ho _ hl he =>
    obtain ⟨p, hp, -, hc⟩ := he
    exact .inr ⟨p, key hsep ho (.inr hl) ▸ hp, hc⟩
  | blockSeq _ _ _ _ _ _ _ _ _ ho hc he =>
    obtain ⟨x, hi, hd⟩ := seqEntries_first he
    exact (coll_bar hq ho hc hi hd (fun _ _ => indP_ns ⟨by decide, by decide⟩) fun _ _ h => by rw [h.1]; decide).elim
  | blockMap _ _ _ _ _ _ _ _ _ ho hc he =>
    obtain ⟨x, _, _, hi, hen⟩ := mapEntries_first he
    exact (coll_bar hq ho hc hi (mapEntry_head hen) (fun _ _ => mapP_ns) mapP_bar).elim
  | flowInBlock _ _ _ _ _ _ _ hsep _ hn _ =>
    have e := sep_det hsep (nsP_sepStop ((flowNode_head hn).mono fun _ _ => flowP_ns))
    subst e
    exact (bar_clash hq (flowNode_head hn) fun _ _ h => ⟨h.2.2.1, h.2.2.2.1⟩).elim
  | emptyNode _ _ _ _ hc => exact .inl ⟨hc, rfl⟩

/-- **A block-indented production read at `|` or `>`**: no compact collection starts there. -/
lemma indented_bar {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (h : TBlockIndented n c a b e)
    (hq : Hd BarP (skipSep a)) : (SSLComments a b ∧ e = []) ∨ BarAt (n + 1) (skipSep a) b := by
  have st : ∀ {P : Char → List Char → Prop} {m : Nat} {s₁ : SurfPos}, SIndent m a s₁ → Hd P s₁ →
      (∀ ch r, P ch r → NsP ch r) → (∀ ch r, P ch r → ch ≠ '|' ∧ ch ≠ '>') → False := by
    intro P m s₁ hi hd hns hP
    rw [sindent_skip hi, skipSep_stop (nsP_sepStop (hd.mono hns))] at hq
    exact bar_clash hq hd hP
  cases h with
  | compactSeq _ _ m _ s₁ _ _ hi hs =>
    exact (st hi (compactSeq_head hs) (fun _ _ => indP_ns ⟨by decide, by decide⟩) fun _ _ h => by rw [h.1]; decide).elim
  | compactMap _ _ m _ s₁ _ _ hi hs =>
    obtain ⟨_, _, he⟩ := compactMap_entry hs
    exact (st hi (mapEntry_head he) (fun _ _ => mapP_ns) mapP_bar).elim
  | node _ _ _ _ _ hn => exact node_bar hn hq
  | empty _ _ _ _ hc => exact .inl ⟨hc, rfl⟩

/-- No explicit or directive document starts where the separations end at `|` or `>`; a bare one is its node. -/
lemma optAny_bar {a b : SurfPos} {e : List Event} (h : TOpt TLAnyDocument a b e) (hq : Hd BarP (skipSep a)) :
    (skipSep b = skipSep a ∧ e = []) ∨ BarAt 0 (skipSep a) b := by
  have pd : ∀ ch (r : List Char), ch = '%' ∨ ch = '-' → ch ≠ '|' ∧ ch ≠ '>' := by rintro _ _ (rfl | rfl) <;> decide
  cases h with
  | none => exact .inl ⟨rfl, rfl⟩
  | some _ _ _ h =>
    cases h with
    | directive _ _ _ h =>
      have hd := (dirDoc_hd h).mono (Q := fun ch _ => ch = '%' ∨ ch = '-') fun _ _ => Or.inl
      rw [← pct_dash_stop hd] at hd
      exact (bar_clash hq hd pd).elim
    | explicit _ _ _ h =>
      have hd := (explicit_hd h).2.mono (Q := fun ch _ => ch = '%' ∨ ch = '-') fun _ _ => Or.inr
      rw [← pct_dash_stop hd] at hd
      exact (bar_clash hq hd pd).elim
    | bare _ _ _ h =>
      cases h with
      | mk _ _ _ hn _ =>
        rcases node_bar hn hq with ⟨hc, rfl⟩ | hl
        · exact .inl ⟨(sslComments_skip hc).symm, rfl⟩
        · exact .inr hl

/-- **The park's production read at `|` or `>`**, outside flow with no property in front: it reads separations
only, or the scalar to the scanner's stop under the park's indentation and the comments behind it. -/
lemma park_bar {i : String} {s : ScannerState} {a b : SurfPos} {e : List Event} (hp : (propsOf s).isEmpty = true)
    (h : Node i s a b e) (hq : Hd BarP (skipSep a)) :
    (skipSep b = skipSep a ∧ e = []) ∨ BarAt (nodeN s) (skipSep a) b := by
  have fromC : ∀ {n : Nat} {b : SurfPos} {e : List Event}, (SSLComments a b ∧ e = []) ∨ BarAt n (skipSep a) b →
      (skipSep b = skipSep a ∧ e = []) ∨ BarAt n (skipSep a) b := by
    rintro n b e (⟨hc, rfl⟩ | hl)
    · exact .inl ⟨(sslComments_skip hc).symm, rfl⟩
    · exact .inr hl
  have pd : ∀ ch (r : List Char), ch = '%' ∨ ch = '-' → ch ≠ '|' ∧ ch ≠ '>' := by rintro _ _ (rfl | rfl) <;> decide
  cases hpk : parkOf s <;> simp only [Node, nodeN, hpk, reduceCtorEq, or_self, or_false, false_or, ↓reduceIte] at h ⊢
  · simp only [hp, ↓reduceIte] at h
    cases h; rename_i a₁ e₁ e₂ hpre hdoc
    obtain ⟨hpre, rfl⟩ := hpre
    have hs : skipSep a₁ = skipSep a := by
      cases hpre with
      | comments _ _ hc => exact (gstar_slComment_skip hc).symm
      | bom rest col _ hc =>
        rw [skipSep_stop (by simp [SepStop])] at hq
        exact (bar_clash (P := fun ch _ => ch = '\uFEFF') hq ⟨_, _, _, rfl, rfl⟩ (by rintro _ _ rfl; decide)).elim
    rcases optAny_bar hdoc (hs ▸ hq) with ⟨h1, rfl⟩ | hl
    · exact .inl ⟨h1.trans hs, rfl⟩
    · exact .inr (hs ▸ hl)
  · rcases body_cases h with hb | hc
    · cases hb with
      | mk _ _ _ hn _ => exact fromC (node_bar hn hq)
    · exact fromC (.inl hc)
  · simp only [hp, ↓reduceIte] at h
    cases h; rename_i a₁ e₁ e₂ hc h
    obtain ⟨hc, rfl⟩ := hc
    cases h; rename_i a₂ e₂ e₃ hc' hdoc
    obtain ⟨hc', rfl⟩ := hc'
    have hs : skipSep a₂ = skipSep a := ((sslComments_skip hc).trans (gstar_slComment_skip hc')).symm
    rcases optAny_bar hdoc (hs ▸ hq) with ⟨h1, rfl⟩ | hl
    · exact .inl ⟨h1.trans hs, rfl⟩
    · exact .inr (hs ▸ hl)
  · cases h; rename_i a₁ e₁ e₂ hc h
    obtain ⟨hc, rfl⟩ := hc
    cases h; rename_i a₂ e₂ e₃ hd h
    cases h; rename_i a₃ e₃ e₄ he _
    have hs : skipSep a₁ = skipSep a := by
      rcases hc with hc | hc
      · exact (gstar_slComment_skip hc).symm
      · exact (sslComments_skip hc).symm
    have hd' := dirs_head hd (by cases he.1; exact ⟨_, _, _, rfl, rfl⟩)
    rw [← pct_dash_stop hd', hs] at hd'
    exact (bar_clash hq hd' pd).elim
  · split at h
    · exact fromC (indented_bar h hq)
    · rcases h with _ | _
      · rename_i h; exact fromC (node_bar h hq)
      · rename_i h; exact fromC (.inl h)
  · exact fromC (indented_bar h hq)
  · exact fromC (indented_bar h hq)
  · exact h.elim
  · exact h.elim

end L4YAML.Tests.Guards.ScalarReadPrice
