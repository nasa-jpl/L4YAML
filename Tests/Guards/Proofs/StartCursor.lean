module

public import Tests.Guards.Proofs.StartBehindLine
public import Tests.Guards.Proofs.CursorReplayAgreement

/-!
# Item 1055 — the start of the line by the replayed cursor, and the cursor relation at the rebuilt start

Capstone: `parse_iff_grammar`, through `Owed.start` (`StartBehindNode`).  Two parts of the start behind a scalar
or an alias, proved apart from it; nothing is paid here.

* `white_col`: where only blanks stand between the start of a line and the landing of `skipToContent`, the byte
  `offset - col` replays to column 0.  As first stated (for every landing) the fact is false: in `é: "é" x` the
  state at `:` has `offset - col = 1`, a byte inside `é` (pinned in `StartCursorRows`).
* `cursor_startAt`: the state `rewind` builds at a byte that replays to column 0 holds `Cursor` as soon as the
  tails and the rest of the stream are read from that byte.  It reads `IndentReplay s`, a field of `Owed`.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.StartCursor
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Grammar
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf adOf)
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.StartRestSplit L4YAML.Tests.Guards.StartBehindNode
open L4YAML.Tests.Guards.PositionalStepFacts (PT cursorOf)

/-- A character in front does not lower the column. -/
lemma colOf_tail (c : Char) (r : List Char) : L4YAML.Proofs.CouplingBridge.colOf r ≤ L4YAML.Proofs.CouplingBridge.colOf (c :: r) := by
  induction r using L4YAML.Proofs.CouplingBridge.chars_snoc_induction with
  | h0 => simp [L4YAML.Proofs.CouplingBridge.colOf, L4YAML.Proofs.CouplingBridge.colRev]
  | hs l a ih =>
    rw [← List.cons_append, L4YAML.Proofs.CouplingBridge.colOf_snoc, L4YAML.Proofs.CouplingBridge.colOf_snoc]
    split <;> omega

/-- Behind blanks only, the byte `offset - col` replays to column 0. -/
lemma white_col {i : String} {s k : ScannerState} (path : ScanPrefix i s) (hk : skipToContent s = .ok k)
    {mid : SurfPos} (h : GStar SSWhite mid (surf i k)) (hm : mid.col = 0)
    (hsuf : mid.chars <:+ (surf i s).chars) : (cursorOf i (k.offset - k.col)).2 = 0 := by
  obtain ⟨sp, hcorr⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
  have hi := L4YAML.Tests.Guards.OwedHere.input_of_prefix path
  have hki : k.input = i := (L4YAML.Proofs.TabIndentBridge.skipToContent_input s k hk).trans hi
  obtain ⟨_, _, sp', -, -, -, hc', -, -⟩ :=
    L4YAML.Proofs.PreprocessProduction.skipToContent_anyCol_prod s sp k hcorr hk
  obtain rfl := L4YAML.Tests.Guards.OwedHere.surf_of_corr hi hcorr
  obtain rfl := L4YAML.Tests.Guards.OwedHere.surf_of_corr hki hc'
  obtain ⟨ws, hws, hall, hcol⟩ := L4YAML.Proofs.Serialization.TraceOf.ContentBridge.GStar_SSWhite_chars' h
  obtain ⟨ps, hps, -⟩ := hcorr.input_prefix
  obtain ⟨pk, hpk, hpo⟩ := hc'.input_prefix
  obtain ⟨X, hX⟩ := hsuf
  rw [hi] at hps; rw [hki] at hpk
  have hpre : pk = ps ++ X ++ ws := by
    have : pk ++ (surf i k).chars = (ps ++ X ++ ws) ++ (surf i k).chars := by
      rw [← hpk, hps, ← hX, hws]; simp
    exact List.append_cancel_right this
  have hw1 : ∀ c ∈ ws, c = ' ' ∨ c = '\t' := fun c hc => by
    simpa [isWhiteSpaceBool, CharPredicates.isSpaceBool, CharPredicates.isTabBool] using hall c hc
  have hbytes : L4YAML.Proofs.CouplingBridge.listByteSize ws = ws.length := by
    clear hws hcol hpre hall
    induction ws with
    | nil => rfl
    | cons c r ih =>
      have hr := ih (fun x hx => hw1 x (by simp [hx]))
      have h1 : c.utf8Size = 1 := by rcases hw1 c (by simp) with rfl | rfl <;> rfl
      simp [L4YAML.Proofs.CouplingBridge.listByteSize, h1, hr] at *
      omega
  have hkc : k.col = ws.length := by
    have := hc'.col_eq; rw [hm] at hcol; omega
  have hoff : k.offset - k.col = L4YAML.Proofs.CouplingBridge.listByteSize (ps ++ X) := by
    rw [← hpo, hpre, L4YAML.Proofs.CouplingBridge.listByteSize_append, hbytes, hkc]; omega
  have hsplit : i.toList = (ps ++ X) ++ (ws ++ (surf i k).chars) := by rw [hpk, hpre]; simp
  obtain ⟨-, -, -, -, hx, hca⟩ := hc'.line_col pk (by rw [hki]; exact hpk)
  have hnb : ∀ ch ∈ ws, (ch == '\n' || ch == '\r') = false := fun c hc => by rcases hw1 c hc with rfl | rfl <;> rfl
  rw [hoff, L4YAML.Tests.Guards.CursorReplayAgreement.cursorOf_eq_cursorAt hsplit]
  · show L4YAML.Proofs.CouplingBridge.colOf (L4YAML.Proofs.CursorReplay.stripBOM (ps ++ X)) = 0
    rw [hpre, hkc] at hca
    rcases hca with hca | ⟨h1, -, h3⟩
    · rw [L4YAML.Proofs.CouplingBridge.colOf_append _ _ hnb] at hca
      have h0 : L4YAML.Proofs.CouplingBridge.colOf (ps ++ X) = 0 := by omega
      unfold L4YAML.Proofs.CursorReplay.stripBOM
      split
      · rename_i r heq; have := colOf_tail '\uFEFF' r; rw [heq] at h0; omega
      · exact h0
    · have hlen : (ps ++ X).length = 1 := by simp at h3 ⊢; omega
      match hA : ps ++ X, hlen with
      | [c], _ =>
        rw [hA] at h1
        obtain rfl : c = '\uFEFF' := by simpa using h1
        rfl
  · rintro ⟨hl, hh⟩
    cases ws with
    | nil => exact hx ⟨by simpa [hpre] using hl, by simpa using hh⟩
    | cons w r => rcases hw1 w (by simp) with rfl | rfl <;> simp at hh

/-- The cursor relation at the start `rewind` builds, from the tails and the rest read at its byte. -/
lemma cursor_startAt {i : String} {s : ScannerState} {L₀ : List PT} {v : PT} (hl : s.tokens.toList = L₀ ++ [v])
    (hv : finished v.val = true) (hf : s.flowLevel = 0) (hR : IndentReplay s) (off : Nat) (hcol : (cursorOf i off).2 = 0)
    {fin : SurfPos} {ev : List Event}
    (h : TSeq (Tails i s (levelsOf s)) Rest (surfAt i off 0) fin ev) (hfin : fin.chars = []) :
    Cursor i (OwedStart.startAt i s (L₀ ++ [v]) off) := by
  have htok : (OwedStart.startAt i s (L₀ ++ [v]) off).tokens = s.tokens := by
    unfold OwedStart.startAt; dsimp only; rw [← hl]
  have hind : (OwedStart.startAt i s (L₀ ++ [v]) off).indents = s.indents := by
    unfold OwedStart.startAt; dsimp only; rw [← hl]; exact (OwedStart.indents_of_replay hR).symm
  have hlv : levelsOf (OwedStart.startAt i s (L₀ ++ [v]) off) = levelsOf s := by simp only [levelsOf, htok, hind]
  have hsf : surf i (OwedStart.startAt i s (L₀ ++ [v]) off) = surfAt i off 0 := by
    simp only [surf, OwedStart.startAt, hcol]
  have hl' : (OwedStart.startAt i s (L₀ ++ [v]) off).tokens.toList = L₀ ++ [v] := by rw [htok, hl]
  obtain ⟨hp, hpk⟩ := L4YAML.Tests.Guards.OwedStepFacts.park_finished hl' hv
  have hfl : (OwedStart.startAt i s (L₀ ++ [v]) off).flowLevel = 0 := hf
  refine ⟨fin, ev, ?_, hfin⟩
  rw [hlv, hsf, OwedHere.tails_congr (s := s) (fun _ => ?_)]
  · refine .mk _ _ _ [] _ ?_ h
    simp only [OwedStatement.Head, hfl, ↓reduceIte, BlockHead, hp, hpk]
    exact .left _ _ _ ⟨rfl, .inl rfl, .inr (.inr rfl)⟩
  · simp only [explicitOpen, explicitKey, htok]

/-- info: 'L4YAML.Tests.Guards.StartCursor.white_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms white_col

/-- info: 'L4YAML.Tests.Guards.StartCursor.cursor_startAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cursor_startAt

end L4YAML.Tests.Guards.StartCursor
