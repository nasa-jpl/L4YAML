module

public import Tests.Guards.Proofs.StartBehindPlain

/-!
# Item 1054 — the grammar half of the cursor at the line start, and `StartBehindNode` with no premise

Capstone: `parse_iff_grammar`, through `Owed.start`.  The cursor relation behind a finished node reads `Done`,
then the tails, then the rest (`head_done`).  `Done` to a stop line is unique up to whole comment lines
(`done_stop`); the tails read nothing at a comment line (`tails_skip`) and may read nothing (`tails_nil`); the
rest reads the same from a comment line and from the stop line behind it (`rest_skip`).  With the scanner half
(`gap`, items 1053, 1056, 1057) and `cursor_startAt` (item 1055) that is `cursor_line`, and with items 1041,
1042, 1051 and 1052, `startBehindNode`: `StartBehindNode a` at every content arm.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.StartBehindAll
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf adOf)
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.StartRestSplit L4YAML.Tests.Guards.StartBehindNode
open L4YAML.Tests.Guards.PositionalStepFacts (PT cursorOf)
open L4YAML.Tests.Guards.StartBehindGap (lineStart StopLine blankOf CommentBlank gap)
open L4YAML.Tests.Guards.StartCursor (cursor_startAt)

/-- behind a finished node outside flow, with the key's reading refuted, the head read `Done`. -/
lemma head_done {i : String} {s : ScannerState} {L₀ : List PT} {v : PT} (hl : s.tokens.toList = L₀ ++ [v])
    (hv : finished v.val = true) (hf : s.flowLevel = 0)
    (hno : ∀ k b e, ¬ (keyOk s = true ∧ ColonVal k (surf i s) b e)) (hC : Cursor i s) :
    ∃ b fin ev, Done (blankOf i s) (surf i s) b [] ∧ TSeq (Tails i s (levelsOf s)) Rest b fin ev ∧ fin.chars = [] := by
  obtain ⟨hp, hpk⟩ := L4YAML.Tests.Guards.OwedStepFacts.park_finished hl hv
  obtain ⟨fin, ev, hC, hfin⟩ := hC
  cases hC; rename_i m e₁ e₂ hH hT
  simp only [OwedStatement.Head, hf, ↓reduceIte, BlockHead, hp, hpk] at hH
  cases hH with
  | left _ _ _ h => obtain rfl := h.1; exact ⟨m, fin, _, h, hT, hfin⟩
  | right _ _ _ h => exact (hno _ _ _ h).elim

/-- The rest of a line from its first break. -/
def lineEnd (l : List Char) : List Char := l.dropWhile fun c => !(c == '\n' || c == '\r')

/-- One line's end read as a comment line, as a node's trailing comment, or as a comment's text. -/
def LineR (a x : SurfPos) : Prop :=
  SLComment a x ∨ SSBComment a x ∨ ∃ m, SCNbCommentText a m ∧ SBComment m x

/-- A step that stays on the line: same first break, one column per character. -/
def OnLine (s s' : SurfPos) : Prop :=
  lineEnd s.chars = lineEnd s'.chars ∧ s'.col + s'.chars.length = s.col + s.chars.length

lemma OnLine.star {P : SurfPos → SurfPos → Prop} (hP : ∀ s s', P s s' → OnLine s s') {s s' : SurfPos}
    (h : GStar P s s') : OnLine s s' := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ h₁ _ ih => exact ⟨(hP _ _ h₁).1.trans ih.1, ih.2.trans (hP _ _ h₁).2⟩

lemma OnLine.white {s s' : SurfPos} (h : SSWhite s s') : OnLine s s' := by
  cases h <;> exact ⟨by simp [lineEnd], by simp; omega⟩

lemma OnLine.sep {s s' : SurfPos} (h : SSeparateInLine s s') : OnLine s s' := by
  cases h with
  | whites _ _ hp =>
    cases hp with
    | mk _ _ h₁ h₂ =>
      have a := OnLine.white h₁
      have b := OnLine.star (fun _ _ => OnLine.white) h₂
      exact ⟨a.1.trans b.1, b.2.trans a.2⟩
  | startOfLine => exact ⟨rfl, rfl⟩

lemma OnLine.text {s s' : SurfPos} (h : SCNbCommentText s s') : OnLine s s' := by
  cases h with
  | mk rest col _ hg =>
    have b := OnLine.star (P := SCommentChar) (fun _ _ h => by
      cases h with
      | mk c rest col hc =>
        refine ⟨?_, by simp; omega⟩
        have : ¬(c = '\n' ∨ c = '\r') := fun h => hc (by
          rcases h with rfl | rfl
          · exact .inl rfl
          · exact .inr rfl)
        have hb : (!(c == '\n' || c == '\r')) = true := by simpa using this
        simp only [lineEnd]; exact List.dropWhile_cons_of_pos (p := fun c => !(c == '\n' || c == '\r')) hb) hg
    exact ⟨by simpa [lineEnd] using b.1, by have := b.2; simp at this ⊢; omega⟩

lemma OnLine.optText {s s' : SurfPos} (h : GOpt SCNbCommentText s s') : OnLine s s' := by
  cases h with
  | none => exact ⟨rfl, rfl⟩
  | some _ h => exact OnLine.text h

/-- A break or the end read behind a stay on the line is read at the line's first break. -/
lemma OnLine.finish {a m x : SurfPos} (h : OnLine a m) (hb : SBComment m x) :
    SBComment ⟨lineEnd a.chars, a.col + (a.chars.length - (lineEnd a.chars).length)⟩ x := by
  have hm : lineEnd m.chars = m.chars := by
    cases hb with
    | «break» _ _ hbr => cases hbr <;> simp [lineEnd]
    | eof => rfl
  have hle : (lineEnd a.chars).length ≤ a.chars.length := (List.dropWhile_suffix _).length_le
  have e : (⟨lineEnd a.chars, a.col + (a.chars.length - (lineEnd a.chars).length)⟩ : SurfPos) = m := by
    obtain ⟨mc, mcol⟩ := m
    have h1 := h.1; have h2 := h.2
    simp only at hm h1 h2
    rw [h1, hm] at hle ⊢
    congr 1; omega
  rw [e]; exact hb

/-- Each reading of a line's end is a break or the end of input read at the line's first break. -/
lemma line_end {a x : SurfPos} (h : LineR a x) :
    SBComment ⟨lineEnd a.chars, a.col + (a.chars.length - (lineEnd a.chars).length)⟩ x := by
  have two : ∀ {s₁ s₂ : SurfPos}, SSeparateInLine a s₁ → GOpt SCNbCommentText s₁ s₂ → SBComment s₂ x → _ :=
    fun h₁ h₂ h₃ => OnLine.finish ⟨(OnLine.sep h₁).1.trans (OnLine.optText h₂).1,
      (OnLine.optText h₂).2.trans (OnLine.sep h₁).2⟩ h₃
  rcases h with h | h | ⟨m, h₁, h₂⟩
  · cases h with
    | mk _ _ _ h₁ h₂ h₃ => exact two h₁ h₂ h₃
  · cases h with
    | withSep _ _ _ h₁ h₂ h₃ => exact two h₁ h₂ h₃
    | noSep _ h₃ => exact OnLine.finish ⟨rfl, rfl⟩ h₃
  · exact OnLine.finish (OnLine.text h₁) h₂

/-- Two readings of a line's end agree, or differ by the `\n` of a `\r\n`. -/
lemma diamond {a x y : SurfPos} (hx : LineR a x) (hy : LineR a y) :
    x = y ∨ (SLComment x y ∧ ∀ z, SLComment x z → z = y) ∨ (SLComment y x ∧ ∀ z, SLComment y z → z = x) := by
  have lone : ∀ rest : List Char, SLComment ⟨'\n' :: rest, 0⟩ ⟨rest, 0⟩ ∧
      ∀ z, SLComment ⟨'\n' :: rest, 0⟩ z → z = ⟨rest, 0⟩ := fun rest =>
    ⟨.mk _ _ _ _ (.startOfLine _) (.none _) (.break _ _ (.lf _ _)), fun z hz => by
      have := line_end (.inl hz)
      simp only [lineEnd, List.dropWhile_cons, beq_self_eq_true, Bool.true_or, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.add_zero] at this
      cases this with
      | «break» _ _ hb => cases hb; rfl⟩
  have h₁ := line_end hx
  have h₂ := line_end hy
  generalize lineEnd a.chars = l at h₁ h₂
  generalize a.col + _ = k at h₁ h₂
  cases h₁ with
  | eof => cases h₂ with
    | eof => exact .inl rfl
    | «break» _ _ hb => cases hb
  | «break» _ _ hb₁ => cases h₂ with
    | eof => cases hb₁
    | «break» _ _ hb₂ =>
      cases hb₁ <;> cases hb₂
      · exact .inl rfl
      · exact .inr (.inr (lone _))
      · exact .inr (.inl (lone _))
      · exact .inl rfl
      · exact .inl rfl

/-- At a line start each reading is a comment line. -/
lemma line_col0 {a x : SurfPos} (h : LineR a x) (h0 : a.col = 0) : SLComment a x := by
  have st : SSeparateInLine a a := SSeparateInLine.startOfLine_of_col0 h0
  rcases h with h | h | ⟨m, h₁, h₂⟩
  · exact h
  · cases h with
    | withSep _ _ _ h₁ h₂ h₃ => exact .mk _ _ _ _ h₁ h₂ h₃
    | noSep _ h₃ => exact .mk _ _ _ _ st (.none _) h₃
  · exact .mk _ _ _ _ st (.some _ _ h₁) h₂

/-- `Done` stays, or reads a line's end and comment lines. -/
lemma done_norm {blank : Bool} {a b : SurfPos} (h : Done blank a b []) :
    (b = a ∧ (a.chars = [] ∨ a.col = 0)) ∨ ∃ x, LineR a x ∧ GStar SLComment x b := by
  obtain ⟨-, h, hc⟩ := h
  rcases h with rfl | h | ⟨-, m, h₁, m', h₂, h₃⟩
  · exact .inl ⟨rfl, hc.resolve_left (fun h => h rfl)⟩
  · cases h with
    | withComment _ x _ h₁ h₂ => exact .inr ⟨x, .inr (.inl h₁), h₂⟩
    | startOfLine chars _ hg =>
      cases hg with
      | nil => exact .inl ⟨rfl, .inr rfl⟩
      | cons _ x _ h₁ h₂ => exact .inr ⟨x, .inl h₁, h₂⟩
  · exact .inr ⟨m', .inr (.inr ⟨m, h₁, h₂⟩), h₃⟩

/-- Comment lines from one start to a stop line pass every other end. -/
lemma join {c b L : SurfPos} (hb : GStar SLComment c b) (hL : GStar SLComment c L) (hs : StopLine L) :
    GStar SLComment b L := by
  induction hb with
  | nil => exact hL
  | cons c x b hx _ ih =>
    refine ih ?_
    cases hL with
    | nil => exact absurd hx (hs.2.2 _)
    | cons _ y _ hy ry =>
      rcases diamond (.inl hx) (.inl hy) with rfl | ⟨hxy, -⟩ | ⟨hyx, hu⟩
      · exact ry
      · exact .cons _ _ _ hxy ry
      · cases ry with
        | nil => exact absurd hyx (hs.2.2 _)
        | cons _ z _ hz rz => rw [hu z hz] at rz; exact rz

/-- D3 (grammar): two `Done` readings from one position, the second to a stop line: the first stops there, or at
a line start with only comment lines up to it. -/
lemma done_stop {blank : Bool} {a b L : SurfPos} (h : Done blank a b []) (hL : Done blank a L []) (hs : StopLine L) :
    b = L ∨ (b ≠ L ∧ GStar SLComment b L) := by
  suffices hg : GStar SLComment b L by
    by_cases e : b = L
    · exact .inl e
    · exact .inr ⟨e, hg⟩
  rcases done_norm h with ⟨rfl, hb⟩ | ⟨x, hx, gx⟩ <;> rcases done_norm hL with ⟨rfl, -⟩ | ⟨y, hy, gy⟩
  · exact .nil _
  · rcases hb with hb | hb
    · exfalso
      have h1 := line_end hy
      rw [hb] at h1
      cases h1 with
      | «break» _ _ hbr => cases hbr
      | eof =>
        have := L4YAML.Proofs.SurfaceSpan.gstar_suffix (fun _ _ h => L4YAML.Proofs.SurfaceSpan.slComment_suffix h) gy
        exact hs.1 (List.suffix_nil.mp this)
    · exact .cons _ _ _ (line_col0 hy hb) gy
  · exact absurd (line_col0 hx hs.2.1) (hs.2.2 _)
  · rcases diamond hx hy with rfl | ⟨hxy, -⟩ | ⟨hyx, hu⟩
    · exact join gx gy hs
    · exact join gx (.cons _ _ _ hxy gy) hs
    · cases gy with
      | nil => exact absurd hyx (hs.2.2 _)
      | cons _ z _ hz rz => rw [hu z hz] at rz; exact join gx rz hs

/-- D4a: every level's tail may read nothing. -/
lemma tails_nil (i : String) (s : ScannerState) : ∀ (ls : List FrameLevel) (x : SurfPos), Tails i s ls x x []
  | [], _ => ⟨rfl, rfl⟩
  | e :: r, x => by
    refine .mk x x x [] [] ?_ (tails_nil i s r x)
    unfold LevelTail
    split
    · exact .nil _ _
    · split
      · exact .mk x x x [] [] (.left _ _ _ ⟨rfl, rfl⟩) (.nil _ _)
      · exact .nil _ _

/-- A line of blanks up to a comment, a break or the end. -/
def CLine : List Char → Prop
  | [] => True
  | d :: r => d = '\n' ∨ d = '\r' ∨ d = '#' ∨ ((d = ' ' ∨ d = '\t') ∧ CLine r)

lemma cline_end {s₁ s₂ y : SurfPos} (h₂ : GOpt SCNbCommentText s₁ s₂) (h₃ : SBComment s₂ y) : CLine s₁.chars := by
  cases h₂ with
  | some _ h => cases h; exact .inr (.inr (.inl rfl))
  | none =>
    cases h₃ with
    | eof => trivial
    | «break» _ _ hb => cases hb <;> simp [CLine]

lemma cline_whites {m s₁ : SurfPos} (hg : GStar SSWhite m s₁) (he : CLine s₁.chars) : CLine m.chars := by
  induction hg with
  | nil => exact he
  | cons _ _ _ hw _ ih => cases hw <;> exact Or.inr (.inr (.inr ⟨by simp, ih he⟩))

lemma cline_of_comment {b y : SurfPos} (h : SLComment b y) : CLine b.chars := by
  cases h with
  | mk s₁ s₂ _ h₁ h₂ h₃ =>
    have he := cline_end h₂ h₃
    cases h₁ with
    | startOfLine => exact he
    | whites _ _ hp =>
      cases hp with
      | mk _ _ hw hg =>
        have := cline_whites hg he
        cases hw <;> exact Or.inr (.inr (.inr ⟨by simp, this⟩))

lemma cline_indent {n : Nat} {b s₁ : SurfPos} (hi : SIndent n b s₁) (h : CLine b.chars) : CLine s₁.chars := by
  induction hi with
  | zero => exact h
  | succ _ _ _ _ _ ih =>
    rcases h with h | h | h | ⟨-, h⟩
    · cases h
    · cases h
    · cases h
    · exact ih h

/-- No block entry starts on a comment line. -/
lemma cline_head {s₁ : SurfPos} (h : CLine s₁.chars) :
    (∀ x, ¬ GLit '-' s₁ x) ∧ (∀ x, ¬ GLit ':' s₁ x) ∧ ¬ Hd MapP s₁ := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · cases hx; rcases h with h | h | h | ⟨h | h, -⟩ <;> cases h
  · cases hx; rcases h with h | h | h | ⟨h | h, -⟩ <;> cases h
  · rintro ⟨ch, rest, col, rfl, hp⟩
    have hc : ch = '\n' ∨ ch = '\r' ∨ ch = '#' ∨ ch = ' ' ∨ ch = '\t' := by
      rcases h with h | h | h | ⟨h | h, -⟩ <;> simp [h]
    rcases hp with hp | hp | hp
    · rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact absurd hp.1 (by decide)
      · exact absurd hp.1 (by decide)
      · exact hp.2.1 rfl
      · exact absurd hp.1 (by decide)
      · exact absurd hp.1 (by decide)
    · rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact absurd hp.1 (by decide)
    · rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact absurd hp.1 (by decide)

/-- D4a': at the start of a comment line the tails read nothing. -/
lemma tails_skip {i : String} {s : ScannerState} {b y : SurfPos} (hb : SLComment b y) :
    ∀ (ls : List FrameLevel) (m : SurfPos) (e : List Event), Tails i s ls b m e → m = b ∧ e = []
  | [], m, e, h => h
  | l :: r, m, e, h => by
    have hc := cline_of_comment hb
    have seq : ∀ {w m e}, TCompactSeqTail w b m e → m = b ∧ e = [] := by
      intro w m e h
      cases h with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ _ _ _ _ _ _ hi hl => exact ((cline_head (cline_indent hi hc)).1 _ hl).elim
    have map : ∀ {w m e}, TCompactMapTail w b m e → m = b ∧ e = [] := by
      intro w m e h
      cases h with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ _ _ _ _ _ hi _ he =>
        exact ((cline_head (cline_indent hi hc)).2.2 (mapEntry_head he)).elim
    cases h with
    | mk _ x _ e₁ e₂ h₁ h₂ =>
      have : x = b ∧ e₁ = [] := by
        unfold LevelTail at h₁
        split at h₁
        · exact seq h₁
        · split at h₁
          · cases h₁ with
            | mk _ z _ f₁ f₂ g₁ g₂ =>
              cases g₁ with
              | left _ _ _ g => obtain ⟨rfl, rfl⟩ := g; exact map g₂
              | right _ _ _ g =>
                obtain ⟨a₁, a₂, hi, hl, -⟩ := g
                exact ((cline_head (cline_indent hi hc)).2.1 _ hl).elim
          · exact map h₁
      obtain ⟨rfl, rfl⟩ := this
      exact tails_skip hb r m e₂ h₂

/-- No document marker starts on a comment line. -/
lemma cline_marker {x : SurfPos} (h : CLine x.chars) :
    (∀ y e, ¬ TLDocumentSuffix x y e) ∧ (∀ y e, ¬ TLExplicitDocument x y e) := by
  refine ⟨fun y e hx => ?_, fun y e hx => ?_⟩
  · cases hx with
    | mk _ _ _ hd => cases hd; rcases h with h | h | h | ⟨h | h, -⟩ <;> cases h
  · cases hx with
    | withContent _ _ _ _ hd => cases hd; rcases h with h | h | h | ⟨h | h, -⟩ <;> cases h

lemma star_skip {L : SurfPos} (hs : StopLine L) {x fin : SurfPos} {ev : List Event} (h : TStar StreamStep x fin ev) :
    GStar SLComment x L → fin.chars = [] → TStar StreamStep L fin ev := by
  induction h with
  | nil x =>
    intro hg hfin
    have := L4YAML.Proofs.SurfaceSpan.gstar_suffix (fun _ _ h => L4YAML.Proofs.SurfaceSpan.slComment_suffix h) hg
    rw [hfin] at this
    exact absurd (List.suffix_nil.mp this) hs.1
  | cons x y fin e₁ e₂ hstep htail ih =>
    intro hg hfin
    cases hg with
    | nil => exact .cons _ _ _ _ _ hstep htail
    | cons _ z _ hb hr =>
      have hx := cline_of_comment hb
      cases hstep with
      | left _ _ _ h =>
        cases h with
        | mk _ _ _ _ _ hp => cases hp with
          | mk _ _ _ _ _ hp => exact ((cline_marker hx).1 _ _ hp).elim
      | right _ _ _ h =>
        cases h with
        | mk _ c _ _ _ hl hrest =>
          obtain ⟨hl, rfl⟩ := hl
          have hc : GStar SLComment c L := join hl (.cons _ _ _ hb hr) hs
          cases hc with
          | nil => exact .cons _ _ _ _ _ (.right _ _ _ (.mk _ _ _ _ _ ⟨.nil _, rfl⟩ hrest)) htail
          | cons _ z' _ hb' hr' =>
            have hcl := cline_of_comment hb'
            cases hrest with
            | mk _ d _ _ _ ho hsuf =>
              cases ho with
              | some _ _ _ hd => exact ((cline_marker hcl).2 _ _ hd).elim
              | none =>
                cases hsuf with
                | cons _ _ _ _ _ hd => exact ((cline_marker hcl).1 _ _ hd).elim
                | nil => exact ih (.cons _ _ _ hb' hr') hfin

/-- D4b: the rest of the stream reads from the stop line what it read from comment lines in front of it. -/
lemma rest_skip {b L fin : SurfPos} {ev : List Event} (hg : GStar SLComment b L) (hs : StopLine L)
    (h : Rest b fin ev) (hfin : fin.chars = []) : Rest L fin ev := by
  cases hg with
  | nil => exact h
  | cons _ z _ hb hr =>
    cases h with
    | mk _ m _ e₁ e₂ h₁ h₂ =>
      cases h₁ with
      | cons _ _ _ _ _ hd => exact ((cline_marker (cline_of_comment hb)).1 _ _ hd).elim
      | nil => exact .mk _ _ _ _ _ (.nil _) (star_skip hs h₂ (.cons _ _ _ hb hr) hfin)

/-- The cursor at the start of the step's line, behind a scalar or an alias outside flow. -/
lemma cursor_line (hE : CommentBlank) {a : Arm} (hm : a ∈ OwedStart.content) {i : String} {s p s' : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hO : Owed i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hc : ¬(c = ' ' ∨ c = '\t') ∧ ¬(c = '\n' ∨ c = '\r') ∧ c ≠ '#')
    {L₀ : List PT} {v : PT} (hl : s.tokens.toList = L₀ ++ [v]) (hv : v.val.isNodeBody = true)
    (hf : s.flowLevel = 0) (hstep : scanNextToken s = .ok (some s')) (ha : a.At p c s')
    (hno : ∀ k b e, ¬ (keyOk s = true ∧ ColonVal k (surf i s) b e)) :
    Cursor i (OwedStart.startAt i s (L₀ ++ [v]) (p.offset - p.col)) := by
  have hfin : finished v.val = true := by cases h : v.val <;> simp [h, YamlToken.isNodeBody] at hv <;> rfl
  obtain ⟨b, fin, ev, hD, hT, hfe⟩ := head_done hl hfin hf hno hO.here
  obtain ⟨hG, hS, hcz⟩ := gap hE path hpre hl hv hf hc hm hstep ha
  refine cursor_startAt hl hfin hf hO.indents _ hcz (fin := fin) (ev := ev) ?_ hfe
  rcases done_stop hD hG hS with rfl | ⟨hne, hg⟩
  · exact hT
  · cases hT with
    | mk _ m _ e₁ e₂ h₁ h₂ =>
      cases hg with
      | nil => exact absurd rfl hne
      | cons _ y _ hb hr =>
        obtain ⟨rfl, rfl⟩ := tails_skip hb _ _ _ h₁
        exact .mk _ _ _ _ _ (tails_nil i s _ _) (rest_skip (.cons _ _ _ hb hr) hS h₂ hfe)

open L4YAML.Tests.Guards.StartBehindScan L4YAML.Tests.Guards.StartBehindColon in
/-- **`StartBehindNode a`** from the parts, with no premise. -/
lemma startBehindNode {a : Arm} (hm : a ∈ OwedStart.content) : StartBehindNode a := by
  intro i s s' p c m path hO hstep hpre ha hl hi
  obtain ⟨L₀, v, hl', hfin⟩ := front_finished hm path hstep hpre ha hl hi
  by_cases hf : s.flowLevel = 0
  · by_cases hc : v.val = .flowSequenceEnd ∨ v.val = .flowMappingEnd
    · exact behind_closer_all hm path hO hstep hpre ha hl' hc hf
    · have hb : v.val.isNodeBody = true := by
        cases hv : v.val <;> simp [hv, finished] at hfin hc <;> simp [YamlToken.isNodeBody]
      intro hpend
      have hcc : ¬(c = ' ' ∨ c = '\t') ∧ ¬(c = '\n' ∨ c = '\r') ∧ c ≠ '#' := by
        by_cases h : c = ':'
        · subst h; decide
        · exact content_char (content_ok hm ha) h
      have hline := L4YAML.Tests.Guards.StartBehindLine.line_behind_body hm path hstep hpre ha hl' hb hf
      obtain ⟨N, T, ht, hr', hT, hTl, hTo, hTc⟩ := content_pos hm hpre ha
      obtain ⟨_, _, _, _, _, hfl, hfs⟩ := OwedStart.content_step hm hpre ha
      have hrw := rewind_body (i := i) hl' hb ht hr' hT (hTl ▸ hline) hpend
      rw [hTo, hTc] at hrw
      refine ⟨_, hrw, ?_⟩
      have e : OwedStart.core (OwedStart.startAt i s' (L₀ ++ [v]) (p.offset - p.col)) =
          OwedStart.core (OwedStart.startAt i s (L₀ ++ [v]) (p.offset - p.col)) :=
        OwedStart.core_eq rfl rfl rfl rfl hfl hfs
      rw [OwedStart.cursor_of_head (OwedStart.head_core rfl), e]
      exact (OwedStart.cursor_of_head (OwedStart.head_core rfl)).1
        (cursor_line L4YAML.Tests.Guards.StartBehindPlain.comment_blank_all hm path hO hpre hcc hl' hb hf hstep ha
          fun k b e => no_colon_fin hm path hstep hpre ha hl' hfin hf k b e)
  · exact (no_content_in_flow hm hstep hpre ha hl' hfin hf).elim

/-- info: 'L4YAML.Tests.Guards.StartBehindAll.startBehindNode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.L4YAML.Proofs.Production.ScalarProduction.0.L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ._native.native_decide.ax_1_2,
 _private.L4YAML.Proofs.Production.ScalarProduction.0.L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ._native.native_decide.ax_1_3,
 _private.L4YAML.Proofs.Production.ScalarProduction.0.L4YAML.Proofs.ScalarProduction.isPlainSafe_not_newline._native.native_decide.ax_1_1,
 _private.L4YAML.Proofs.Production.ScalarProduction.0.L4YAML.Proofs.ScalarProduction.isPlainSafe_not_newline._native.native_decide.ax_1_2] -/
#guard_msgs in
#print axioms startBehindNode

end L4YAML.Tests.Guards.StartBehindAll
