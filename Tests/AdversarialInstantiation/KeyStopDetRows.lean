import Tests.AdversarialInstantiation.KeyStopDetInputs
import Tests.AdversarialInstantiation.PlainPieceTie
/-! Item 1100: the determinism statement under `KeyStop`, on the grammar's own relations, UNPROVED (`PlainEndDet`
is a `def … : Prop`), and what ties each twin of `KeyStopDetInputs` to its `Prop`, BOTH ways:

* `det_iff`: `P1100.detB` is the statement's instance at two contexts and a position.
* `keyStop_iff`: `P1100.keyStopB` is `KeyStop` at a plain step outside flow from a scan prefix.

The ties are instance by instance; the statement itself is proved nowhere. -/
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.PlainSides L4YAML.Tests.Guards.PlainLoopFacts
open Tests.AdversarialInstantiation.P1021R (at_)
open Tests.AdversarialInstantiation.P1023R (first entry ends colonEndB blankB)
namespace Tests.AdversarialInstantiation.P1100

/-! ## The statement -/

/-- the context is none of the two inside flow: plains inside flow are EXCLUDED from the statement -/
def OutsideFlow (c : YamlContext) : Prop := c ≠ .flowIn ∧ c ≠ .flowKey
/-- no in-line entry of a plain of context `c` leaves `g` -/
def NoEntry (c : YamlContext) (g : SurfPos) : Prop := ∀ z, ¬ SNbNsPlainInLineEntry c g z
/-- the conclusion at two contexts and a position, the contexts unconstrained -/
def EndsAgree (c₁ c₂ : YamlContext) (x : SurfPos) : Prop := ∀ g₁ g₂, SNsPlainOneLine c₁ x g₁ →
  SNsPlainOneLine c₂ x g₂ → NoEntry c₁ g₁ → NoEntry c₂ g₂ → g₁ = g₂
/-- the instance at two contexts and a position -/
def PlainEndDetAt (c₁ c₂ : YamlContext) (x : SurfPos) : Prop := OutsideFlow c₁ → OutsideFlow c₂ → EndsAgree c₁ c₂ x
/-- **THE DETERMINISM STATEMENT, unproved.**  Outside flow, two one-line plains from one position, neither
followed by an in-line entry, end at the same place. -/
def PlainEndDet : Prop := ∀ c₁ c₂ x, PlainEndDetAt c₁ c₂ x

/-! ## The twin of the statement, tied both ways -/

lemma blank_cons {y : Char} {w : List Char} (hy : blankB y = true) (h : ∀ x ∈ w, blankB x = true) :
    ∀ x ∈ y :: w, blankB x = true := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hy
  · exact h x hx

lemma whites_split {a b : SurfPos} (h : GStar SSWhite a b) :
    ∃ w, a.chars = w ++ b.chars ∧ (∀ x ∈ w, blankB x = true) ∧ b.col = a.col + w.length := by
  induction h with
  | nil => exact ⟨[], rfl, (fun _ hx => by cases hx), rfl⟩
  | cons _ _ _ hw _ ih =>
    obtain ⟨w, h1, h2, h3⟩ := ih
    cases hw
    · exact ⟨' ' :: w, congrArg (' ' :: ·) h1, blank_cons rfl h2, by simp only [List.length_cons] at *; omega⟩
    · exact ⟨'\t' :: w, congrArg ('\t' :: ·) h1, blank_cons rfl h2, by simp only [List.length_cons] at *; omega⟩

lemma safe_not_blank {k : YamlContext} {ch : Char} (h : isNsPlainSafe k ch) : blankB ch = false := by
  have h' : isNsChar ch := by cases k <;> first | exact h | exact h.1
  obtain ⟨a, b, -⟩ := h'
  cases hb : blankB ch with
  | false => rfl
  | true =>
    simp only [blankB, Bool.or_eq_true, beq_iff_eq] at hb
    rcases hb with rfl | rfl
    · exact (b (by decide)).elim
    · exact (b (by decide)).elim

lemma first_complete {k : YamlContext} {a b : SurfPos} (h : SNsPlainFirst k a b) :
    first k a.chars = some b.chars ∧ b.col + b.chars.length = a.col + a.chars.length ∧
      b.chars.length ≤ a.chars.length := by
  cases h with
  | nonIndicator _ _ _ hs hn => exact ⟨by simp [first, hs, hn], by simp only [List.length_cons]; omega, by simp⟩
  | dashSafe _ _ _ hs =>
    exact ⟨by simp [first, hs, show isIndicatorProp '-' from by decide], by simp only [List.length_cons]; omega,
      by simp⟩
  | colonSafe _ _ _ hs =>
    exact ⟨by simp [first, hs, show isIndicatorProp ':' from by decide], by simp only [List.length_cons]; omega,
      by simp⟩
  | questionSafe _ _ _ hs =>
    exact ⟨by simp [first, hs, show isIndicatorProp '?' from by decide], by simp only [List.length_cons]; omega,
      by simp⟩

/-- what `entry` reads behind the blanks, where the text does not start at `#` -/
lemma entry_blanks {k : YamlContext} {w t : List Char} {x : Char} (hw : ∀ y ∈ w, blankB y = true)
    (hx : blankB x = false) (hh : x ≠ '#') : entry k (w ++ x :: t) = entry k (x :: t) := by
  have hd : (w ++ x :: t).dropWhile blankB = x :: t := by
    rw [List.dropWhile_append_of_pos hw, List.dropWhile_cons_of_neg (by simp [hx])]
  have hd' : (x :: t).dropWhile blankB = x :: t := List.dropWhile_cons_of_neg (by simp [hx])
  cases w with
  | nil => rfl
  | cons y w' =>
    have hy : y ≠ '#' := by rintro rfl; exact absurd (hw '#' (by simp)) (by decide)
    simp only [List.cons_append] at hd ⊢
    unfold entry
    simp only [hy, hh, ite_false, hd, hd']

lemma entry_complete {k : YamlContext} {a b : SurfPos} (h : SNbNsPlainInLineEntry k a b) :
    entry k a.chars = some b.chars ∧ b.col + b.chars.length = a.col + a.chars.length ∧
      b.chars.length < a.chars.length := by
  cases h with
  | hash _ hl => cases hl; exact ⟨by simp [entry], by simp only [List.length_cons]; omega, by simp⟩
  | mk _ s₁ hw hc =>
    obtain ⟨w, h1, h2, h3⟩ := whites_split hw
    cases hc with
    | safe ch rest col hs hnc hnh =>
      simp only at h1 h3
      refine ⟨?_, by rw [h1]; simp only [List.length_append, List.length_cons]; omega,
        by rw [h1]; simp only [List.length_append, List.length_cons]; omega⟩
      rw [h1, entry_blanks h2 (safe_not_blank hs) hnh]
      simp [entry, hnh, List.dropWhile_cons_of_neg, safe_not_blank hs, hs, hnc]
    | colonSafe prev next rest col hs =>
      simp only at h1 h3
      refine ⟨?_, by rw [h1]; simp only [List.length_append, List.length_cons]; omega,
        by rw [h1]; simp only [List.length_append, List.length_cons]; omega⟩
      rw [h1, entry_blanks h2 (by decide) (by decide)]
      simp [entry, List.dropWhile_cons_of_neg, blankB, hs]

lemma ends_complete {k : YamlContext} {a g : SurfPos} (h : GStar (SNbNsPlainInLineEntry k) a g) :
    (∀ n, a.chars.length ≤ n → g.chars ∈ ends k n a.chars) ∧ g.col + g.chars.length = a.col + a.chars.length := by
  induction h with
  | nil s => exact ⟨fun n _ => by cases n <;> simp [ends], rfl⟩
  | cons s₁ s₂ s₃ he _ ih =>
    obtain ⟨h1, h2, h3⟩ := entry_complete he
    refine ⟨fun n hn => ?_, by omega⟩
    cases n with
    | zero => omega
    | succ n => simp only [ends, h1, Option.map_some, Option.getD_some]; exact List.mem_cons_of_mem _ (ih.1 n (by omega))

/-- **`lineEnds` is the grammar's one-line plain**, both ways, the column counted. -/
lemma oneLine_iff {k : YamlContext} {x g : SurfPos} : SNsPlainOneLine k x g ↔
    g.chars ∈ lineEnds k x.chars ∧ g.col + g.chars.length = x.col + x.chars.length := by
  have fwd : ∀ {x g : SurfPos}, SNsPlainOneLine k x g →
      g.chars ∈ lineEnds k x.chars ∧ g.col + g.chars.length = x.col + x.chars.length := fun h => by
    cases h with
    | mk _ s₁ hf he =>
      obtain ⟨h1, h2, hl⟩ := first_complete hf
      obtain ⟨h3, h4⟩ := ends_complete he
      exact ⟨by simp only [lineEnds, h1, Option.map_some, Option.getD_some]; exact h3 _ hl, by omega⟩
  refine ⟨fwd, fun ⟨hm, hc⟩ => ?_⟩
  cases hf : first k x.chars with
  | none => simp [lineEnds, hf] at hm
  | some t =>
    simp only [lineEnds, hf, Option.map_some, Option.getD_some] at hm
    obtain ⟨c1, h1⟩ := P1023T.ends_sound _ _ _ hm (x.col + 1)
    have h : SNsPlainOneLine k x ⟨g.chars, c1⟩ := .mk _ _ _ _ (P1023T.first_sound hf x.col) h1
    have hc' := (fwd h).2
    simp only at hc'
    obtain ⟨gc, gcol⟩ := g
    simp only at hc hc'
    obtain rfl : c1 = gcol := by omega
    exact h

/-- **`entry` is the grammar's in-line entry**: none leaves `g` exactly where `entry` reads none. -/
lemma noEntry_iff {k : YamlContext} {g : SurfPos} : NoEntry k g ↔ entry k g.chars = none := by
  constructor
  · intro h
    cases he : entry k g.chars with
    | none => rfl
    | some t => obtain ⟨c, hc⟩ := P1023T.entry_sound he g.col; exact (h _ hc).elim
  · intro h z hz
    rw [(entry_complete hz).1] at h; cases h

lemma mem_maxEnds {k : YamlContext} {x g : SurfPos} (h : SNsPlainOneLine k x g) (hn : NoEntry k g) :
    g.chars ∈ maxEnds k x.chars := by
  simp only [maxEnds, List.mem_filter, Option.isNone_iff_eq_none]
  exact ⟨(oneLine_iff.1 h).1, noEntry_iff.1 hn⟩

lemma of_maxEnds {k : YamlContext} {x : SurfPos} {m : List Char} (h : m ∈ maxEnds k x.chars) :
    SNsPlainOneLine k x ⟨m, colAt x m⟩ ∧ NoEntry k ⟨m, colAt x m⟩ := by
  simp only [maxEnds, List.mem_filter, Option.isNone_iff_eq_none] at h
  have hl : ∃ g : SurfPos, SNsPlainOneLine k x g ∧ g.chars = m := by
    cases hf : first k x.chars with
    | none => simp [lineEnds, hf] at h
    | some t =>
      simp only [lineEnds, hf, Option.map_some, Option.getD_some] at h
      obtain ⟨c1, h1⟩ := P1023T.ends_sound _ _ _ h.1 (x.col + 1)
      exact ⟨⟨m, c1⟩, .mk _ _ _ _ (P1023T.first_sound hf x.col) h1, rfl⟩
  obtain ⟨g, hg, rfl⟩ := hl
  have hc := (oneLine_iff.1 hg).2
  have : g = ⟨g.chars, colAt x g.chars⟩ := by
    obtain ⟨gc, gcol⟩ := g
    simp only [colAt] at hc ⊢
    congr 1; omega
  exact ⟨this ▸ hg, noEntry_iff.2 h.2⟩

/-- **THE TIE of the conclusion**, both ways, at any two contexts. -/
lemma core_iff {c₁ c₂ : YamlContext} {x : SurfPos} : coreB c₁ c₂ x.chars = true ↔ EndsAgree c₁ c₂ x := by
  simp only [coreB, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h g₁ g₂ h1 h2 n1 n2
    have he := h _ (mem_maxEnds h1 n1) _ (mem_maxEnds h2 n2)
    have c1 := (oneLine_iff.1 h1).2
    have c2 := (oneLine_iff.1 h2).2
    obtain ⟨a, ca⟩ := g₁
    obtain ⟨b, cb⟩ := g₂
    simp only at he c1 c2
    subst he
    congr 1; omega
  · intro h a ha b hb
    obtain ⟨h1, n1⟩ := of_maxEnds ha
    obtain ⟨h2, n2⟩ := of_maxEnds hb
    exact congrArg SurfPos.chars (h _ _ h1 h2 n1 n2)

lemma out_iff {c : YamlContext} : outB c = true ↔ OutsideFlow c := by
  cases c <;> simp [outB, OutsideFlow] <;> decide

/-- **THE TIE of the statement's instance**, both ways. -/
lemma det_iff {c₁ c₂ : YamlContext} {x : SurfPos} : detB c₁ c₂ x.chars = true ↔ PlainEndDetAt c₁ c₂ x := by
  unfold detB PlainEndDetAt
  rw [← out_iff, ← out_iff, ← core_iff]
  cases outB c₁ <;> cases outB c₂ <;> simp

/-! ## The weaker wordings are false -/

/-- **Without the hypothesis on the contexts the statement is FALSE**: at `a,b` the plain of `flowOut` ends behind
`b`, the plain of `flowIn` behind `a`, and no entry of its own context leaves either. -/
example : ¬ ∀ c₁ c₂ x, EndsAgree c₁ c₂ x := fun h =>
  absurd (core_iff.2 (h .flowOut .flowIn ⟨"a,b".toList, 0⟩)) (by decide)
/-- the same with a flow context on both sides, the two different: `flowIn` against `flowKey` agree; `flowIn`
against any context outside flow do not -/
example : ¬ EndsAgree .blockKey .flowKey ⟨"a]".toList, 0⟩ := fun h => absurd (core_iff.2 h) (by decide)
/-- **Without "no entry leaves" the statement is FALSE** in one context outside flow: `a b` ends behind `a` and
behind `b`.  The grammar's one-line plain is not maximal by itself. -/
example : ¬ ∀ x g₁ g₂, SNsPlainOneLine .blockKey x g₁ → SNsPlainOneLine .blockKey x g₂ → g₁ = g₂ := fun h => by
  have h1 : SNsPlainOneLine .blockKey ⟨"a b".toList, 0⟩ ⟨" b".toList, 1⟩ := oneLine_iff.2 (by decide)
  have h2 : SNsPlainOneLine .blockKey ⟨"a b".toList, 0⟩ ⟨[], 3⟩ := oneLine_iff.2 (by decide)
  exact absurd (congrArg SurfPos.col (h _ _ _ h1 h2)) (by decide)
/-- one hypothesis "no entry leaves" is not enough either -/
example : ¬ ∀ x g₁ g₂, SNsPlainOneLine .blockKey x g₁ → SNsPlainOneLine .blockKey x g₂ → NoEntry .blockKey g₁ →
    g₁ = g₂ := fun h => by
  have h1 : SNsPlainOneLine .blockKey ⟨"a b".toList, 0⟩ ⟨[], 3⟩ := oneLine_iff.2 (by decide)
  have h2 : SNsPlainOneLine .blockKey ⟨"a b".toList, 0⟩ ⟨" b".toList, 1⟩ := oneLine_iff.2 (by decide)
  exact absurd (congrArg SurfPos.col (h _ _ _ h1 h2 (noEntry_iff.2 (by decide)))) (by decide)

/-! ## The twin of `KeyStop`, tied both ways -/

lemma blanks_star : ∀ (w : List Char) (t : List Char) (col : Nat), (∀ x ∈ w, blankB x = true) →
    GStar SSWhite ⟨w ++ t, col⟩ ⟨t, col + w.length⟩
  | [], t, col, _ => .nil _
  | y :: w, t, col, h => by
    have hy := h y (by simp)
    have ht := blanks_star w t (col + 1) fun x hx => h x (by simp [hx])
    rw [show col + (y :: w).length = col + 1 + w.length by simp only [List.length_cons]; omega]
    simp only [blankB, Bool.or_eq_true, beq_iff_eq] at hy
    rcases hy with rfl | rfl
    · exact .cons _ _ _ (.space _ _) ht
    · exact .cons _ _ _ (.tab _ _) ht

/-- an optional in-line separation is some blanks -/
lemma sep_split {a u : SurfPos} : GOpt SSeparateInLine a u ↔
    ∃ w, a.chars = w ++ u.chars ∧ (∀ x ∈ w, blankB x = true) ∧ u.col = a.col + w.length := by
  constructor
  · intro h
    cases h with
    | none => exact ⟨[], rfl, (fun _ hx => by cases hx), rfl⟩
    | some _ hs =>
      cases hs with
      | whites _ _ hp => cases hp with | mk _ _ h1 h2 => exact whites_split (.cons _ _ _ h1 h2)
      | startOfLine => exact ⟨[], rfl, (fun _ hx => by cases hx), rfl⟩
  · rintro ⟨w, h1, h2, h3⟩
    obtain ⟨ac, acol⟩ := a
    obtain ⟨uc, ucol⟩ := u
    simp only at h1 h3
    subst h1 h3
    cases w with
    | nil => exact .none _
    | cons y w' =>
      have ht := blanks_star w' uc (acol + 1) fun x hx => h2 x (by simp [hx])
      have hy := h2 y (by simp)
      have he : acol + (y :: w').length = acol + 1 + w'.length := by simp only [List.length_cons]; omega
      rw [he]
      simp only [blankB, Bool.or_eq_true, beq_iff_eq] at hy
      rcases hy with rfl | rfl
      · exact .some _ _ (.whites _ _ (.mk _ _ _ (.space _ _) ht))
      · exact .some _ _ (.whites _ _ (.mk _ _ _ (.tab _ _) ht))

lemma sep_iff {a u : SurfPos} : sepB a u = true ↔ GOpt SSeparateInLine a u := by
  rw [sep_split]
  simp only [sepB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨hl, hd⟩, hb⟩, hc⟩
    have ht := List.take_append_drop (a.chars.length - u.chars.length) a.chars
    rw [hd] at ht
    exact ⟨a.chars.take (a.chars.length - u.chars.length), ht.symm, hb,
      by rw [hc, List.length_take]; omega⟩
  · rintro ⟨w, h1, h2, h3⟩
    have hn : a.chars.length - u.chars.length = w.length := by rw [h1, List.length_append]; omega
    rw [hn, h1]
    exact ⟨⟨⟨by simp, by simp⟩, by simpa using h2⟩, h3⟩

/-- an implicit key at a character the plain arm dispatches is a one-line `blockKey` plain and an optional
separation (`node_plain`, which `key_mid` applies and does not export) -/
lemma key_plain {ch : Char} {r0 : List Char} {col : Nat} {u : SurfPos} {e : List _} {nx : Option Char}
    (hk : TImplicitKey ⟨ch :: r0, col⟩ u e) (hst : canStartPlainScalarBool ch nx false = true)
    (h7 : ch ≠ '&' ∧ ch ≠ '*' ∧ ch ≠ '!' ∧ ch ≠ '"' ∧ ch ≠ '\'') :
    ∃ m, SNsPlainOneLine .blockKey ⟨ch :: r0, col⟩ m ∧ GOpt SSeparateInLine m u := by
  cases hk with
  | jsonKey _ _ _ _ hn hs => exact ⟨_, node_plain hn hst h7, hs⟩
  | yamlKey _ _ _ hn hs => exact ⟨_, hn, hs⟩

lemma colonEndB_eq (r : List Char) : colonEndB r = colonEnd r := rfl

/-- a text that is blanks then `:` -/
lemma blanks_colon {w r m : List Char} (hm : m = w ++ ':' :: r) (hw : ∀ x ∈ w, blankB x = true) :
    m.dropWhile blankB = ':' :: r ∧ (m.takeWhile blankB).length = w.length := by
  subst hm
  refine ⟨by rw [List.dropWhile_append_of_pos hw]; rfl, ?_⟩
  rw [List.takeWhile_append_of_pos hw]; simp [List.takeWhile, blankB]

lemma takeWhile_blank : ∀ (m : List Char), ∀ x ∈ m.takeWhile blankB, blankB x = true
  | [], _, hx => by cases hx
  | y :: m, x, hx => by
    cases hy : blankB y with
    | false => rw [List.takeWhile_cons_of_neg (by simp [hy])] at hx; cases hx
    | true =>
      rw [List.takeWhile_cons_of_pos hy] at hx
      exact blank_cons hy (takeWhile_blank m) x hx

lemma split_blanks (m : List Char) : ∃ w, m = w ++ m.dropWhile blankB ∧ (∀ x ∈ w, blankB x = true) ∧
    w = m.takeWhile blankB :=
  ⟨m.takeWhile blankB, (List.takeWhile_append_dropWhile).symm, takeWhile_blank m, rfl⟩

/-- **THE TIE of `KeyStop`**, both ways, at a `plain` step outside flow from a scan prefix: the twin can say yes. -/
lemma keyStop_iff {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hat : Arm.plain.At p c s') :
    keyStopB i s s' = true ↔ KeyStop i s s' := by
  simp only [keyStopB, keys, List.all_eq_true, List.mem_filterMap, forall_exists_index, and_imp]
  constructor
  · intro h u e r col hk hu hr
    obtain ⟨r0, hsk, -, -, -, hst, -⟩ := plain_at path hf hpre hat
    have hk' := hk
    rw [hsk] at hk'
    obtain ⟨-, h7, -⟩ := hat
    obtain ⟨m, hm, hs⟩ := key_plain hk' hst ⟨h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.2.2.1, h7.2.2.2.2.2.2⟩
    rw [← hsk] at hm
    obtain ⟨h1, h2⟩ := oneLine_iff.1 hm
    obtain ⟨w, h3, h4, h5⟩ := sep_split.1 hs
    subst hu
    simp only at h3 h5
    obtain ⟨h6, h8⟩ := blanks_colon h3 h4
    have hcol : colAt (skipSep (surf i s)) m.chars + (m.chars.takeWhile blankB).length = col := by
      simp only [colAt]; omega
    refine sep_iff.1 (h _ m.chars h1 ?_)
    simp only [keyAt, h6, colonEndB_eq, hr, ite_true, hcol]
  · intro h u m hm hu
    unfold keyAt at hu
    split at hu
    · rename_i r hd
      split at hu
      · rename_i hce
        cases hu
        obtain ⟨w, h1, h2, h3⟩ := split_blanks m
        have hone : ∃ g : SurfPos, SNsPlainOneLine .blockKey (at_ i s) g ∧ g.chars = m := by
          cases hfi : first .blockKey (at_ i s).chars with
          | none => simp [lineEnds, hfi] at hm
          | some t =>
            simp only [lineEnds, hfi, Option.map_some, Option.getD_some] at hm
            obtain ⟨c1, hc1⟩ := P1023T.ends_sound _ _ _ hm ((at_ i s).col + 1)
            exact ⟨⟨m, c1⟩, .mk _ _ _ _ (P1023T.first_sound hfi _) hc1, rfl⟩
        obtain ⟨g, hg, rfl⟩ := hone
        have hc := (oneLine_iff.1 hg).2
        have hsep : GOpt SSeparateInLine g ⟨':' :: r, colAt (at_ i s) g.chars + (g.chars.takeWhile blankB).length⟩ :=
          sep_split.2 ⟨w, by rw [← hd]; exact h1, h2, by simp only [colAt, ← h3]; omega⟩
        exact sep_iff.2 (h _ [] r _ (.yamlKey _ _ _ hg hsep) rfl (by rw [← colonEndB_eq]; exact hce))
      · cases hu
    · cases hu

run_cmd Lean.Elab.Command.liftCoreM do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let l ← [``oneLine_iff, ``noEntry_iff, ``core_iff, ``det_iff, ``sep_iff, ``key_plain, ``keyStop_iff].mapM fun n => do
    return (n, (← Lean.collectAxioms n).toList)
  Lean.logInfo m!"ITEM-1100-AXIOMS {l.map fun (n, ax) => (n, ax.length, ax.filter (!std.contains ·))}"
end Tests.AdversarialInstantiation.P1100
