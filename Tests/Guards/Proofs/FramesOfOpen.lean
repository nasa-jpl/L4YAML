import Tests.AdversarialInstantiation.PhaseCalibRows
import Tests.Guards.Proofs.ClosedSound

/-!
# The frames of an open array and the prefixes of an array not failed (item 1084)

`frames_of_open`: the flow and block frames of an open phase are the array's replays.  `open_prefix`: the part in
front of an array whose phase is not failed is open.  Capstone: `parse_iff_grammar`, leaves `shape.27`, `shape.30`,
`shape.36`; nothing is paid here.
-/

namespace L4YAML.Tests.Guards.FramesOfOpen
open L4YAML L4YAML.Proofs.TokenGrammar L4YAML.Proofs.FlowReplay
open _root_.Tests.AdversarialInstantiation.P1059 _root_.Tests.AdversarialInstantiation.P1062
open _root_.Tests.AdversarialInstantiation.P1082 _root_.Tests.AdversarialInstantiation.P1084

/-- the frames statement at a symbol and a position -/
def Fr (ts : Array PT) (i : Nat) : Res → Prop
  | .done j => i ≤ j ∧ j ≤ ts.size ∧ ∀ st, seg ts i j st = st
  | .opn sp => ∀ st, seg ts i ts.size st = (st.1 ++ (framesS sp).1, st.2 ++ (framesS sp).2)
  | .fail => True

lemma seg_refl (ts : Array PT) (i : Nat) (st : List Bool × List Bool) : seg ts i i st = st := by
  have : ts.extract i i = #[] := by simp; omega
  simp [seg, this]

lemma seg_trans {ts : Array PT} {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) (st : List Bool × List Bool) :
    seg ts j k (seg ts i j st) = seg ts i k st := by
  unfold seg
  rw [← Array.foldl_append, Array.extract_append_extract, Nat.min_eq_left hij, Nat.max_eq_right hjk]

lemma seg_one {ts : Array PT} {i : Nat} {t : YamlToken} (h : tok ts i = some t) (st : List Bool × List Bool) :
    seg ts i (i + 1) st = stepF st t := by
  unfold tok at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
  have h0 : ts.extract i i = #[] := by simp; omega
  simp only [seg, Array.extract_succ_right (Nat.lt_succ_self i) hi, h0, Array.foldl_push, Array.foldl_empty]

/-- a token that moves neither stack -/
def Plain (o : Option YamlToken) : Prop := ∃ t, o = some t ∧ ∀ st, stepF st t = st

lemma plain_of {o : Option YamlToken} (h : isProp o = true ∨ isAnchor o = true ∨ isTag o = true ∨ isKey o = true ∨ isValue o = true ∨
    isBlockEntry o = true ∨ isDirective o = true ∨ isDocStart o = true ∨ isDocEnd o = true ∨
    (∃ a, o = some (.alias a)) ∨ o = some .flowEntry) : Plain o := by
  cases o with
  | none => simp [isProp, isAnchor, isTag, isKey, isValue, isBlockEntry, isDirective, isDocStart, isDocEnd] at h
  | some t =>
    refine ⟨t, rfl, fun st => ?_⟩
    cases t <;> simp [isProp, isAnchor, isTag, isKey, isValue, isBlockEntry, isDirective, isDocStart, isDocEnd] at h <;> rfl

lemma lt_of_tok {ts : Array PT} {i : Nat} {t : YamlToken} (h : tok ts i = some t) : i < ts.size := by
  unfold tok at h
  obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.mp h
  exact (Array.getElem?_eq_some_iff.mp hx).1

lemma Fr_shift {ts : Array PT} {i j : Nat} {r : Res} (hij : i ≤ j) (hj : j ≤ ts.size)
    (hn : ∀ st, seg ts i j st = st) (h : Fr ts j r) : Fr ts i r := by
  cases r with
  | fail => trivial
  | done m => exact ⟨by have := h.1; omega, h.2.1, fun st => by rw [← seg_trans hij h.1, hn, h.2.2]⟩
  | opn sp => exact fun st => by rw [← seg_trans hij hj, hn, h]

lemma Fr_skip {ts : Array PT} {i : Nat} {r : Res} (hp : Plain (tok ts i)) (h : Fr ts (i + 1) r) : Fr ts i r := by
  obtain ⟨t, ht, hn⟩ := hp
  exact Fr_shift (Nat.le_succ i) (lt_of_tok ht) (fun st => by rw [seg_one ht, hn]) h

lemma Fr_here {ts : Array PT} {i : Nat} (hi : i ≤ ts.size) : Fr ts i (.done i) :=
  ⟨Nat.le_refl i, hi, seg_refl ts i⟩

/-- a read at `p`, the tokens of `[i, p)` moving nothing -/
lemma Fr_rd {ts : Array PT} {i p : Nat} {K : Option YamlToken → Res} (hip : i ≤ p) (hp : p ≤ ts.size)
    (hn : ∀ st, seg ts i p st = st) (hK : p < ts.size → Fr ts i (K (tok ts p))) : Fr ts i (rd ts p K) := by
  unfold rd
  split
  · rename_i h
    exact hK h
  · have : p = ts.size := by omega
    subst this
    exact fun st => by simp [hn, framesS, flowFrames, blockFrames]

lemma Fr_rd0 {ts : Array PT} {i : Nat} {K : Option YamlToken → Res} (hi : i ≤ ts.size)
    (hK : i < ts.size → Fr ts i (K (tok ts i))) : Fr ts i (rd ts i K) :=
  Fr_rd (Nat.le_refl i) hi (seg_refl ts i) hK

lemma Fr_bnd {ts : Array PT} {i : Nat} {r : Res} {K : Nat → Res} (h : Fr ts i r)
    (hK : ∀ j, i ≤ j → j ≤ ts.size → Fr ts j (K j)) : Fr ts i (bnd r K) := by
  cases r with
  | fail => trivial
  | opn sp => exact h
  | done j => exact Fr_shift h.1 h.2.1 h.2.2 (hK j h.1 h.2.1)

lemma Fr_ite {ts : Array PT} {i : Nat} {r : Res} {b : Bool} (h : Fr ts i r) : Fr ts i (ite' b r) := by
  cases b
  · trivial
  · exact h

/-- the wrap of a symbol that is no collection -/
lemma Fr_wrap {ts : Array PT} {i : Nat} {r : Res} {s : Sym} (hs : isColl s = false) (h : Fr ts i r) :
    Fr ts i (match (generalizing := false) r with | .opn sp => .opn (s :: sp) | r => r) := by
  cases r with
  | fail => trivial
  | done j => exact h
  | opn sp =>
    have : framesS (s :: sp) = framesS sp := by
      cases s <;> simp [isColl] at hs <;> simp [framesS, flowFrames, blockFrames]
    exact fun st => by rw [this]; exact h st

/-- a collection: its opening token pushes `x`, its body, and the token that closes it -/
lemma Fr_coll {ts : Array PT} {i : Nat} {r : Res} {s : Sym} {o c : YamlToken} {x : List Bool × List Bool}
    {K : Nat → Res} (ho : tok ts i = some o)
    (hpush : ∀ st, stepF st o = (st.1 ++ x.1, st.2 ++ x.2))
    (hpop : ∀ st, stepF (st.1 ++ x.1, st.2 ++ x.2) c = st)
    (hs : ∀ sp, framesS (s :: sp) = (x.1 ++ (framesS sp).1, x.2 ++ (framesS sp).2))
    (hK : ∀ k, (K k = .opn [] ∧ ts.size ≤ k) ∨ K k = .fail ∨ (K k = .done (k + 1) ∧ tok ts k = some c))
    (h : Fr ts (i + 1) r) : Fr ts i (match bnd r K with | .opn sp => .opn (s :: sp) | r => r) := by
  have hi := lt_of_tok ho
  cases r with
  | fail => trivial
  | opn sp =>
    intro st
    rw [← seg_trans (Nat.le_succ i) hi, seg_one ho, hpush, h, hs]
    simp [List.append_assoc]
  | done k =>
    obtain ⟨hk1, hk2, hk3⟩ := h
    simp only [bnd]
    rcases hK k with ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩
    · rw [h1]
      have : k = ts.size := by omega
      subst this
      intro st
      rw [← seg_trans (Nat.le_succ i) hi, seg_one ho, hpush, hk3, hs]
      simp [framesS, flowFrames, blockFrames]
    · rw [h1]; trivial
    · rw [h1]
      refine ⟨by omega, lt_of_tok h2, fun st => ?_⟩
      rw [← seg_trans (j := k) (by omega) (Nat.le_succ k), ← seg_trans (Nat.le_succ i) hk1, seg_one ho, hpush, hk3,
        seg_one h2, hpop]

/-- a read one token on, the token at `i` moving nothing -/
lemma Fr_look {ts : Array PT} {i : Nat} {K : Option YamlToken → Res} (hp : Plain (tok ts i))
    (hK : i + 1 < ts.size → Fr ts i (K (tok ts (i + 1)))) : Fr ts i (rd ts (i + 1) K) := by
  obtain ⟨t, ht, hn⟩ := hp
  exact Fr_rd (Nat.le_succ i) (lt_of_tok ht) (fun st => by rw [seg_one ht, hn]) hK

lemma Fr_collRaw {ts : Array PT} {i : Nat} {r : Res} {s : Sym} {o c : YamlToken} {x : List Bool × List Bool}
    {K : Nat → Res} {B : Option YamlToken → Res} (hi : i < ts.size)
    (hB : ∀ t, (t = some o ∧ B t = bnd r K) ∨ B t = .fail)
    (hpush : ∀ st, stepF st o = (st.1 ++ x.1, st.2 ++ x.2))
    (hpop : ∀ st, stepF (st.1 ++ x.1, st.2 ++ x.2) c = st)
    (hs : ∀ sp, framesS (s :: sp) = (x.1 ++ (framesS sp).1, x.2 ++ (framesS sp).2))
    (hK : ∀ k, (K k = .opn [] ∧ ts.size ≤ k) ∨ K k = .fail ∨ (K k = .done (k + 1) ∧ tok ts k = some c))
    (h : Fr ts (i + 1) r) : Fr ts i (match rd ts i B with | .opn sp => .opn (s :: sp) | r => r) := by
  simp only [rd, hi, ite_true]
  rcases hB (tok ts i) with ⟨ho, hb⟩ | hb
  · rw [hb]
    exact Fr_coll ho hpush hpop hs hK h
  · rw [hb]
    trivial

lemma flowSep_seg {ts : Array PT} {first : Bool} {i q : Nat} (hi : i < ts.size) (h : flowSep ts first i = some q) :
    i ≤ q ∧ q ≤ ts.size ∧ ∀ st, seg ts i q st = st := by
  unfold flowSep at h
  split at h
  · cases h
    exact ⟨Nat.le_refl i, Nat.le_of_lt hi, seg_refl ts i⟩
  · split at h
    · rename_i ht
      cases h
      exact ⟨Nat.le_succ i, hi, fun st => by rw [seg_one ht]; rfl⟩
    · cases h

lemma Fr_end (ts : Array PT) : Fr ts ts.size (.opn []) :=
  fun st => by simp [seg_refl, framesS, flowFrames, blockFrames]

lemma checkN_frames (ts : Array PT) : ∀ f s i, i ≤ ts.size → (isColl s = true → i < ts.size) →
    Fr ts i (checkN ts f s i) := by
  intro f
  induction f with
  | zero => intro s i _ _; unfold checkN; trivial
  | succ f ih =>
    intro s i hi hc
    have ihn : ∀ s i, i ≤ ts.size → isColl s = false → Fr ts i (checkN ts f s i) :=
      fun s i h hs => ih s i h (by simp [hs])
    unfold checkN
    cases s
    all_goals simp only
    case blockSeq =>
      exact Fr_collRaw (o := .blockSequenceStart) (c := .blockEnd) (x := ([], [true]))
        (r := checkN ts f .seqEntries (i + 1)) (hc rfl)
        (fun t => by split; exact .inl ⟨rfl, rfl⟩; exact .inr rfl)
        (fun st => by simp [stepF, flowStep, blockStep]) (fun st => by simp [stepF, flowStep, blockStep])
        (fun sp => by simp [framesS, flowFrames, blockFrames])
        (fun k => by
          simp only [rd]
          split
          · split
            · exact .inr (.inr ⟨rfl, ‹_›⟩)
            · exact .inr (.inl rfl)
          · exact .inl ⟨rfl, by omega⟩)
        (ihn _ _ (hc rfl) rfl)
    case blockMap =>
      exact Fr_collRaw (o := .blockMappingStart) (c := .blockEnd) (x := ([], [false]))
        (r := checkN ts f .mapEntries (i + 1)) (hc rfl)
        (fun t => by split; exact .inl ⟨rfl, rfl⟩; exact .inr rfl)
        (fun st => by simp [stepF, flowStep, blockStep]) (fun st => by simp [stepF, flowStep, blockStep])
        (fun sp => by simp [framesS, flowFrames, blockFrames])
        (fun k => by
          simp only [rd]
          split
          · split
            · exact .inr (.inr ⟨rfl, ‹_›⟩)
            · exact .inr (.inl rfl)
          · exact .inl ⟨rfl, by omega⟩)
        (ihn _ _ (hc rfl) rfl)
    case flowSeq =>
      exact Fr_collRaw (o := .flowSequenceStart) (c := .flowSequenceEnd) (x := ([true], []))
        (r := checkN ts f (.flowSeqItems true) (i + 1)) (hc rfl)
        (fun t => by split; exact .inl ⟨rfl, rfl⟩; exact .inr rfl)
        (fun st => by simp [stepF, flowStep, blockStep]) (fun st => by simp [stepF, flowStep, blockStep])
        (fun sp => by simp [framesS, flowFrames, blockFrames])
        (fun k => by
          simp only [rd]
          split
          · split
            · exact .inr (.inr ⟨rfl, ‹_›⟩)
            · exact .inr (.inl rfl)
          · exact .inl ⟨rfl, by omega⟩)
        (ihn _ _ (hc rfl) rfl)
    case flowMap =>
      exact Fr_collRaw (o := .flowMappingStart) (c := .flowMappingEnd) (x := ([false], []))
        (r := checkN ts f (.flowMapEntries true) (i + 1)) (hc rfl)
        (fun t => by split; exact .inl ⟨rfl, rfl⟩; exact .inr rfl)
        (fun st => by simp [stepF, flowStep, blockStep]) (fun st => by simp [stepF, flowStep, blockStep])
        (fun sp => by simp [framesS, flowFrames, blockFrames])
        (fun k => by
          simp only [rd]
          split
          · split
            · exact .inr (.inr ⟨rfl, ‹_›⟩)
            · exact .inr (.inl rfl)
          · exact .inl ⟨rfl, by omega⟩)
        (ihn _ _ (hc rfl) rfl)
    case document =>
      apply Fr_wrap; rfl
      refine Fr_bnd (ihn _ _ hi rfl) fun d _ hd => Fr_rd0 hd fun hdlt => ?_
      split
      · rename_i h
        exact Fr_skip (plain_of (by simp [h])) (Fr_rd0 hdlt fun _ => Fr_ite (ihn _ _ hdlt rfl))
      · exact Fr_ite (ihn _ _ hd rfl)
    all_goals (apply Fr_wrap; rfl; refine Fr_rd0 hi fun hlt => ?_)
    case stream.h st =>
      split
      · exact Fr_here hi
      · rename_i ht
        exact Fr_skip (plain_of (by simp [ht, isDocEnd])) (ihn _ _ hlt rfl)
      · refine Fr_ite (Fr_bnd (ihn _ _ hi rfl) fun m _ hm => Fr_ite (Fr_rd0 hm fun hmlt => ?_))
        split
        · rename_i hd
          exact Fr_skip (plain_of (by simp [hd])) (ihn _ _ hmlt rfl)
        · exact ihn _ _ hm rfl
      · trivial
    case directives.h =>
      split
      · rename_i h
        exact Fr_skip (plain_of (by simp [h])) (ihn _ _ hlt rfl)
      · exact Fr_here hi
    case node.h =>
      split
      · rename_i ht
        exact Fr_skip (plain_of (by simp [ht])) (Fr_here hlt)
      · exact Fr_bnd (ihn _ _ hi rfl) fun m _ hm => Fr_rd0 hm fun _ => Fr_ite (ihn _ _ hm rfl)
    case props.h =>
      split
      · rename_i h
        refine Fr_look (plain_of (by simp [h])) fun hlt1 => ?_
        split
        · rename_i h2
          exact Fr_skip (plain_of (by simp [h])) (Fr_skip (plain_of (by simp [h2])) (Fr_here hlt1))
        · exact Fr_ite (Fr_skip (plain_of (by simp [h])) (Fr_here hlt))
      · split
        · rename_i h
          refine Fr_look (plain_of (by simp [h])) fun hlt1 => ?_
          split
          · rename_i h2
            exact Fr_skip (plain_of (by simp [h])) (Fr_skip (plain_of (by simp [h2])) (Fr_here hlt1))
          · exact Fr_ite (Fr_skip (plain_of (by simp [h])) (Fr_here hlt))
        · exact Fr_here hi
    case content.h se =>
      split
      · rename_i ht
        exact Fr_skip ⟨_, ht, fun _ => rfl⟩ (Fr_here hlt)
      · exact ih _ _ hi (fun _ => hlt)
      · exact ih _ _ hi (fun _ => hlt)
      · split
        · exact Fr_here hi
        · exact ihn _ _ hi rfl
      · exact ih _ _ hi (fun _ => hlt)
      · exact ih _ _ hi (fun _ => hlt)
      · exact Fr_ite (Fr_here hi)
    case seqEntries.h =>
      split
      · rename_i h
        exact Fr_skip (plain_of (by simp [h])) (Fr_bnd (ihn _ _ hlt rfl) fun m _ hm => ihn _ _ hm rfl)
      · exact Fr_here hi
    case mapEntries.h =>
      split
      · exact Fr_bnd (ihn _ _ hi rfl) fun m _ hm => ihn _ _ hm rfl
      · split
        · rename_i h
          exact Fr_skip (plain_of (by simp [h])) (Fr_bnd (ihn _ _ hlt rfl) fun m _ hm => ihn _ _ hm rfl)
        · exact Fr_here hi
    case keyEntry.h =>
      split
      · rename_i ht
        exact Fr_skip (plain_of (by simp [ht, isKey])) (Fr_bnd (ihn _ _ hlt rfl) fun m _ hm => ihn _ _ hm rfl)
      · trivial
    case entryValue.h khc kl kc =>
      split
      · rename_i hv
        refine Fr_skip (plain_of (by simp [hv])) (Fr_rd0 hlt fun hlt1 => ?_)
        by_cases hp : isProp (tok ts (i + 1)) = true
        · simp only [hp, ite_true]
          exact Fr_look (plain_of (.inl hp)) fun _ => Fr_ite (ihn _ _ hlt rfl)
        · have hp' : isProp (tok ts (i + 1)) = false := by simpa using hp
          simp only [hp', Bool.false_eq_true, ite_false]
          exact Fr_rd0 hlt fun _ => Fr_ite (ihn _ _ hlt rfl)
      · split
        · rename_i hk
          refine Fr_look (plain_of (by simp [hk])) fun hlt1 => ?_
          split
          · rename_i hv
            exact Fr_skip (plain_of (by simp [hk])) (Fr_skip (plain_of (by simp [hv])) (ihn _ _ hlt1 rfl))
          · exact Fr_here hi
        · exact Fr_here hi
    case flowSeqItems.h first =>
      split
      · exact Fr_here hi
      · split
        · trivial
        · rename_i q hq
          obtain ⟨h1, h2, h3⟩ := flowSep_seg hlt hq
          refine Fr_shift h1 h2 h3 (Fr_rd0 h2 fun hqlt => ?_)
          split
          · exact Fr_bnd (ihn _ _ h2 rfl) fun m _ hm => ihn _ _ hm rfl
          · split
            · exact Fr_ite (Fr_here h2)
            · exact Fr_bnd (ihn _ _ h2 rfl) fun m _ hm => ihn _ _ hm rfl
    case singlePair.h =>
      split
      · rename_i ht
        refine Fr_skip (plain_of (by simp [ht, isKey])) (Fr_bnd (ihn _ _ hlt rfl) fun r _ hr => Fr_rd0 hr fun hrlt => ?_)
        split
        · rename_i hv
          exact Fr_skip (plain_of (by simp [hv])) (ihn _ _ hrlt rfl)
        · exact Fr_here hr
      · trivial
    case flowMapEntries.h first =>
      split
      · exact Fr_here hi
      · split
        · trivial
        · rename_i q hq
          obtain ⟨h1, h2, h3⟩ := flowSep_seg hlt hq
          refine Fr_shift h1 h2 h3 (Fr_rd0 h2 fun hqlt => ?_)
          split
          · exact Fr_ite (Fr_here h2)
          · by_cases hk : isKey (tok ts q) = true
            · simp only [hk, ite_true]
              exact Fr_skip (plain_of (by simp [hk])) (Fr_bnd (ihn _ _ hqlt rfl) fun r _ hr =>
                Fr_bnd (ihn _ _ hr rfl) fun m _ hm => ihn _ _ hm rfl)
            · have hk' : isKey (tok ts q) = false := by simpa using hk
              simp only [hk', Bool.false_eq_true, ite_false]
              exact Fr_bnd (ihn _ _ h2 rfl) fun r _ hr => Fr_bnd (ihn _ _ hr rfl) fun m _ hm => ihn _ _ hm rfl
    case flowMapValue.h =>
      split
      · rename_i hk
        refine Fr_look (plain_of (by simp [hk])) fun hlt1 => ?_
        split
        · rename_i hv
          exact Fr_skip (plain_of (by simp [hk])) (Fr_skip (plain_of (by simp [hv])) (ihn _ _ hlt1 rfl))
        · exact Fr_skip (plain_of (by simp [hk])) (Fr_here hlt)
      · split
        · rename_i hv
          exact Fr_skip (plain_of (by simp [hv])) (ihn _ _ hlt rfl)
        · exact Fr_here hi

lemma seg_full (ts : Array PT) : seg ts 0 ts.size ([], []) = (flowReplay ts, blockReplay ts) := by
  have h : ∀ (l : List PT) (a b : List Bool), l.foldl (fun st t => stepF st t.val) (a, b) =
      (l.foldl (fun st t => flowStep st t.val) a, l.foldl (fun st t => blockStep st t.val) b) := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons t l ih => intro a b; exact ih _ _
  have hb : blockReplay ts = ts.foldl (fun st t => blockStep st t.val) [] := by
    unfold blockReplay
    congr 1
  rw [hb]
  simp only [seg, flowReplay, Array.extract_size, ← Array.foldl_toList, h]

lemma seg_first {ts : Array PT} (h : tok ts 0 = some .streamStart) (st : List Bool × List Bool) :
    seg ts 0 ts.size st = seg ts 1 ts.size st := by
  rw [← seg_trans (Nat.zero_le 1) (lt_of_tok h), seg_one h]
  rfl

lemma frames_of_open {ts : Array PT} {sp : List Sym} (h : phaseN ts = .opn sp) :
    flowFrames (.opn sp) = flowReplay ts ∧ blockFrames (.opn sp) = blockReplay ts := by
  unfold phaseN at h
  split at h
  · rename_i h0
    have h0 : ts = #[] := by simpa using h0
    cases h
    subst h0
    simp [flowFrames, blockFrames, flowReplay, blockReplay]
  · rename_i h0
    split at h
    · rename_i hs
      have h1 : 1 ≤ ts.size := by
        have : ts.size ≠ 0 := by simpa using h0
        omega
      have hf := checkN_frames ts (8 * ts.size + 8) (.stream .initial) 1 h1 (by simp [isColl])
      rw [h] at hf
      have := hf ([], [])
      rw [← seg_first hs, seg_full] at this
      simp only [List.nil_append, framesS, Prod.mk.injEq] at this
      exact ⟨this.1.symm, this.2.symm⟩
    · cases h

/-- the fuel `enough` gives the answer of any larger fuel -/
lemma checkN_fuel (ts : Array PT) : ∀ f f' s i, i ≤ ts.size → enough ts s i ≤ f → enough ts s i ≤ f' →
    checkN ts f s i = checkN ts f' s i := sorry

/-- `ts'` is the part of `ts` in front of `k` -/
def Pre (ts ts' : Array PT) (k : Nat) : Prop := ts'.size = k ∧ k ≤ ts.size ∧ ∀ p < k, ts'[p]? = ts[p]?

/-- the answer on the part in front: the same end, or open -/
def Rp : Res → Res → Prop
  | .done j, r' => r' = .done j ∨ ∃ sp, r' = .opn sp
  | .opn _, r' => ∃ sp, r' = .opn sp
  | .fail, _ => True

lemma checkN_prefix {ts ts' : Array PT} {k : Nat} (h : Pre ts ts' k) : ∀ f s i,
    Rp (checkN ts f s i) (checkN ts' f s i) := sorry

/-- a stream is done at a token it has read -/
lemma stream_done_lt (ts : Array PT) : ∀ f st i j, checkN ts f (.stream st) i = .done j → j < ts.size := sorry

lemma open_prefix {ts : Array PT} {k : Nat} (hk : k ≤ ts.size) (h : phaseN ts ≠ .fail)
    (hj : ∀ j, phaseN ts = .done j → k ≤ j) : ∃ sp, phaseN (ts.extract 0 k) = .opn sp := by
  have hpre : Pre ts (ts.extract 0 k) k := by
    refine ⟨by simp; omega, hk, fun p hp => ?_⟩
    simp [Array.getElem?_extract]
    omega
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨[], by simp [phaseN]⟩
  have hs : (ts.extract 0 k).size = k := hpre.1
  have h0 : (ts.size == 0) = false := by
    have : 0 < k := Nat.pos_of_ne_zero hk0
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact fun h => absurd (h ▸ hk) (by omega)
  have h0' : ((ts.extract 0 k).size == 0) = false := by rw [hs]; simpa using hk0
  have ht : tok (ts.extract 0 k) 0 = tok ts 0 := by
    simp only [tok, hpre.2.2 0 (by omega)]
  unfold phaseN at h hj ⊢
  rw [ht]
  simp only [h0, h0', Bool.false_eq_true, ite_false] at h hj ⊢
  split at h
  · rename_i hst
    simp only [hst] at hj ⊢
    rw [checkN_fuel _ _ (8 * ts.size + 8) _ _ (by omega) (by simp only [enough, rank, hs]; omega)
      (by simp only [enough, rank, hs]; omega)]
    have hr := checkN_prefix hpre (8 * ts.size + 8) (.stream .initial) 1
    generalize checkN ts (8 * ts.size + 8) (.stream .initial) 1 = r at h hj hr
    cases r with
    | fail => exact absurd rfl h
    | opn sp => exact hr
    | done j =>
      rcases hr with hr | hr
      · have := stream_done_lt _ _ _ _ _ hr
        have := hj j rfl
        omega
      · exact hr
  · exact absurd rfl h

end L4YAML.Tests.Guards.FramesOfOpen
#print axioms L4YAML.Tests.Guards.FramesOfOpen.frames_of_open
