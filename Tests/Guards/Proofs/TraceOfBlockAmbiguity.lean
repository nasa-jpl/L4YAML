module

public import L4YAML.Proofs.Serialization.TraceOf.Document
public import L4YAML.Proofs.Serialization.TraceOf.UniqueBlock
public meta import L4YAML.Proofs.Serialization.TraceOf.Document

/-! # `traceOf_unique` on the block/document fragment (Rule 2): the two refutations of items
C4 #119, both CLOSED at the stream layer by `[211]` explicit-only (item 668).  What stays is each
input's one-document reading and the second bare document as a node, so the pieces of the old
second reading still exist and only `TLYamlStream.implicitContinue` refuses to join them. -/

namespace L4YAML.Tests.Guards.TraceOfBlockAmbiguity

open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf

private lemma ns_x : isNsAnchorChar 'x' := by unfold isNsAnchorChar isNsChar; decide
private lemma nsc_a : isNsChar 'a' := by unfold isNsChar; decide
private lemma nsc_amp : isNsChar '&' := by unfold isNsChar; decide
private lemma nsc_x : isNsChar 'x' := by unfold isNsChar; decide
private lemma notInd_a : ¬ isIndicatorProp 'a' := by unfold isIndicatorProp; decide

/-- `[171]`'s line end: no `nb-char` at a break or at the end of input. -/
private lemma stopNb {s : SurfPos}
    (h : s.chars.head?.all (fun c => c = '\n') = true := by decide) : GNot SNbChar s := by
  intro z hz
  cases hz with
  | mk c _ _ hp =>
    simp only [List.head?_cons, Option.all_some, decide_eq_true_eq] at h
    subst h
    exact hp.1 (by decide)

private lemma eofComments (col : Nat) : SSLComments ⟨[], col⟩ ⟨[], col⟩ :=
  .withComment _ _ _ (.noSep _ _ (.eof col)) (.nil _)

/-- A span whose text holds neither `-` nor `.` holds no `[206]` line start. -/
private lemma freeOf {s s' : SurfPos} (h1 : s.chars.count '-' = 0 := by decide)
    (h2 : s.chars.count '.' = 0 := by decide) : SForbiddenFree s s' := by
  intro pre post h _ _ hf
  rw [h] at h1 h2
  cases hf <;> simp [List.count_append, List.count_cons] at h1 h2

/-! ## Refutation 1 (CLOSED by `[211]` explicit-only, item 668): `a⏎&x` -/
section ImplicitContinue

abbrev u0 : SurfPos := ⟨['a', '\n', '&', 'x'], 0⟩
abbrev u1 : SurfPos := ⟨['\n', '&', 'x'], 1⟩
abbrev u2 : SurfPos := ⟨['&', 'x'], 0⟩
abbrev u3 : SurfPos := ⟨['x'], 1⟩
abbrev u4 : SurfPos := ⟨[], 2⟩

/-- Reading A (the parser's): one bare document, plain scalar `a &x` folded over the break. -/
lemma readPlain : TLYamlStream u0 u4 [] :=
  .single u0 u0 u4 u4 [] [] (.comments _ _ (.nil _))
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _
      (.flowInBlock 0 .blockIn u0 u0 u4 u4 []
        (.inline 0 _ _ (.startOfLine _)) (by first | exact .of_same | exact .of_succ | decide)
        (.content 0 .flowOut u0 u4 [] (.plain 0 .flowOut u0 u4
          (SNsPlainMultiLine.mk 0 .flowOut u0 u1 u4
            (SNsPlainOneLine.mk .flowOut u0 u1 u1
              (SNsPlainFirst.nonIndicator .flowOut 'a' _ 0 nsc_a notInd_a) (.nil _))
            (.cons u1 u4 u4
              (SSNsPlainNextLine.mk 0 .flowOut u1 u1 u2 u2 u2 u3 u4
                (.nil _) (SBBreak.lf _ 1) (.nil _)
                (SFlowLinePrefix.mk 0 u2 u2 u2 (.zero _) (.none _))
                (SNsPlainChar.safe .flowOut '&' _ 0 nsc_amp (by decide) (by decide))
                (.cons u3 u4 u4
                  (SNbNsPlainInLineEntry.mk .flowOut u3 u3 u4 (.nil _)
                    (SNsPlainChar.safe .flowOut 'x' _ 1 nsc_x (by decide) (by decide)))
                  (.nil _)))
              (.nil _)))))
        (eofComments 2)) freeOf)))
    (.nil _)

/-- The second bare document `&x` of the old reading B, as a node.  `implicitContinue` takes a
`TLExplicitDocument` since item 668, so it no longer follows `a` without a marker. -/
lemma anchorNode : TBlockNode 0 .blockIn u2 u4 [Event.defineAnchor "x"] :=
  .flowInBlock 0 .blockIn u2 u2 u4 u4 [Event.defineAnchor "x"]
    (.inline 0 _ _ (.startOfLine _)) (by first | exact .of_same | exact .of_succ | decide)
    (.propsEmpty 0 .flowOut u2 u4 _
      (TCNsProperties.anchorFirst u2 u4 u4 [Event.defineAnchor "x"] []
        (And.intro
          (SCNsAnchorProperty.mk _ 0 u4
            (GPlus.mk _ _ _ (GChar.mk 'x' _ 1 ns_x) (.nil _))
            (fun _ hg => by cases hg))
          (by decide))
        (.none _)))
    (eofComments 2)

lemma traceOf_plain : TraceOf "a\n&x" [] := ⟨RootBlockIndent.other (by decide), 2, readPlain⟩

end ImplicitContinue

/-! ## Refutation 2 (CLOSED at the stream layer by `[211]` explicit-only, item 668; the `[173]`
    tail half was CLOSED before, see `literalB`): `a: |⏎   x⏎  &x b: *x` -/
section LiteralTail

private instance : DecidablePred isNbChar := fun c => by unfold isNbChar; infer_instance

private lemma nbRun (cs rest : List Char) (col : Nat) (h : ∀ c ∈ cs, isNbChar c) :
    GStar SNbChar ⟨cs ++ rest, col⟩ ⟨rest, col + cs.length⟩ := by
  induction cs generalizing col with
  | nil => exact GStar.nil _
  | cons c cs ih =>
    refine GStar.cons _ ⟨cs ++ rest, col + 1⟩ _ (GChar.mk c _ col (h c (by simp))) ?_
    have := ih (col + 1) (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have e : col + 1 + cs.length = col + (c :: cs).length := by simp; omega
    rw [e] at this
    exact this

private lemma nbPlus (c : Char) (cs rest : List Char) (col : Nat) (hc : isNbChar c)
    (h : ∀ d ∈ cs, isNbChar d) :
    GPlus SNbChar ⟨c :: cs ++ rest, col⟩ ⟨rest, col + 1 + cs.length⟩ :=
  GPlus.mk _ _ _ (GChar.mk c _ col hc) (nbRun cs rest (col + 1) h)

private lemma gnot_anchor_of_head {c : Char} {rest : List Char} {col : Nat}
    (h : ¬ isNsAnchorChar c) : GNot (GChar isNsAnchorChar) ⟨c :: rest, col⟩ :=
  fun _ hg => by cases hg with | mk _ _ _ hp => exact h hp

private lemma nsc_b : isNsChar 'b' := by unfold isNsChar; decide
private lemma notInd_b : ¬ isIndicatorProp 'b' := by unfold isIndicatorProp; decide
private lemma notAnchor_space : ¬ isNsAnchorChar ' ' := by unfold isNsAnchorChar isNsChar; decide

abbrev tail3 : List Char := ['\n', ' ', ' ', '&', 'x', ' ', 'b', ':', ' ', '*', 'x']
abbrev v0 : SurfPos := ⟨'a' :: ':' :: ' ' :: '|' :: '\n' :: ' ' :: ' ' :: ' ' :: 'x' :: tail3, 0⟩
abbrev v1 : SurfPos := ⟨':' :: ' ' :: '|' :: '\n' :: ' ' :: ' ' :: ' ' :: 'x' :: tail3, 1⟩
abbrev v2 : SurfPos := ⟨' ' :: '|' :: '\n' :: ' ' :: ' ' :: ' ' :: 'x' :: tail3, 2⟩
abbrev v3 : SurfPos := ⟨'|' :: '\n' :: ' ' :: ' ' :: ' ' :: 'x' :: tail3, 3⟩
abbrev v4 : SurfPos := ⟨'\n' :: ' ' :: ' ' :: ' ' :: 'x' :: tail3, 4⟩
abbrev v5 : SurfPos := ⟨' ' :: ' ' :: ' ' :: 'x' :: tail3, 0⟩
abbrev v6 : SurfPos := ⟨' ' :: ' ' :: 'x' :: tail3, 1⟩
abbrev v8 : SurfPos := ⟨'x' :: tail3, 3⟩
abbrev v9 : SurfPos := ⟨tail3, 4⟩
abbrev v10 : SurfPos := ⟨[' ', ' ', '&', 'x', ' ', 'b', ':', ' ', '*', 'x'], 0⟩
abbrev v11 : SurfPos := ⟨[' ', '&', 'x', ' ', 'b', ':', ' ', '*', 'x'], 1⟩
abbrev v12 : SurfPos := ⟨['&', 'x', ' ', 'b', ':', ' ', '*', 'x'], 2⟩
abbrev v14 : SurfPos := ⟨[' ', 'b', ':', ' ', '*', 'x'], 4⟩
abbrev v15 : SurfPos := ⟨['b', ':', ' ', '*', 'x'], 5⟩
abbrev v16 : SurfPos := ⟨[':', ' ', '*', 'x'], 6⟩
abbrev v17 : SurfPos := ⟨[' ', '*', 'x'], 7⟩
abbrev v18 : SurfPos := ⟨['*', 'x'], 8⟩
abbrev vEnd : SurfPos := ⟨[], 10⟩

/-- The shared prefix `a: ` of both readings: key `a`, then `:`. -/
private lemma keyA : TImplicitKey v0 v1 [] :=
  .yamlKey v0 v1 v1
    (SNsPlainOneLine.mk .blockKey v0 v1 v1
      (SNsPlainFirst.nonIndicator .blockKey 'a' _ 0 nsc_a notInd_a) (.nil _))
    (.none _)

/-- `|` + empty header + the comment-less line end; the body starts at `v5`. -/
private lemma header : SCBBlockHeader v4 v5 :=
  .mk v4 v4 v5
    (.left _ _ (.mk _ _ _ (.empty _) (.empty _)))
    (.noSep _ _ (.break _ _ (SBBreak.lf _ 4)))

/-- Reading A: autodetected indent `m = 0`, content indent 1 — BOTH following lines are
literal text (the extra spaces are `nb-char`s).  One entry, trace `[]`. -/
lemma literalA : SCLLiteral 1 v3 vEnd :=
  .mk 1 0 _ 3 v5 vEnd header
    (SLLiteralContent.mk 1 v5 vEnd vEnd vEnd vEnd vEnd
      (.some _ _ (.mk v5 v9 vEnd
        (SLNbLiteralText.mk 1 v5 v5 v9 (.nil _)
          (.mk v5 v6 v9 (.succ 0 _ 0 v6 (.zero _))
            (nbPlus ' ' [' ', 'x'] tail3 1 (by decide) (by decide))) stopNb)
        (.cons v9 vEnd vEnd
          (SBNbLiteralNext.mk 1 v9 v10 vEnd (SBBreak.lf _ 4)
            (SLNbLiteralText.mk 1 v10 v10 vEnd (.nil _)
              (.mk v10 v11 vEnd (.succ 0 _ 0 v11 (.zero _))
                (nbPlus ' ' ['&', 'x', ' ', 'b', ':', ' ', '*', 'x'] [] 1 (by decide) (by decide))) stopNb))
          (.nil _))))
      (.none _) (.nil _) (.none _) (.none _))

lemma readOneEntry : TBlockNode 0 .blockIn v0 vEnd [] :=
  .blockMap 0 .blockIn 0 v0 v0 v0 vEnd [] [] (.none _) (.startOfLine _ _ (.nil _))
    (.single 0 v0 v0 vEnd [] (.zero _)
      (.implicitKeyNode 0 v0 v1 v2 vEnd [] [] keyA (GLit.mk _ 1)
        (.blockLiteral 1 .blockOut v2 v3 v3 vEnd []
          (.inline 1 _ _ (.whites _ _ (.mk _ _ _ (.space _ 2) (.nil _))))
          (.none _) (by first | exact .of_same | exact .of_succ | decide) literalA
          ⟨_, literalA, .withComment _ _ _ (.noSep _ _ (.eof _)) (.nil _), by decide⟩)))

/-- Reading B: autodetected indent `m = 2`, content indent 3 — the second line is text, the
third is not indented enough, so the content ENDS after the break (at `v10`).

`[173]`'s partial-indent tail is now confined to end of input, so the two spaces of line 3
are NOT the scalar's: the enclosing mapping at indent 0 cannot resume at indent 2 either, and
the `TBlockNode`-level half of this refutation (two entries in ONE mapping, formerly its own
refutation lemma) is CLOSED.  The stream-layer half (`  &x b: *x` as a second BARE document
through `TLYamlStream.implicitContinue`, with no `...` suffix) is CLOSED by item 668: that
constructor takes an explicit document.  This lemma and `secondDoc` keep the pieces. -/
lemma literalB : SCLLiteral 1 v3 v10 :=
  .mk 1 2 _ 3 v5 v10 header
    (SLLiteralContent.mk 3 v5 v9 v10 v10 v10 v10
      (.some _ _ (.mk v5 v9 v9
        (SLNbLiteralText.mk 3 v5 v5 v9 (.nil _)
          (.mk v5 v8 v9 (.succ 2 _ 0 v8 (.succ 1 _ 1 v8 (.succ 0 _ 2 v8 (.zero _))))
            (nbPlus 'x' [] tail3 3 (by decide) (by decide))) stopNb)
        (.nil _)))
      (.some _ _ (SBBreak.lf _ 4)) (.nil _) (.none _) (.none _))

/-- First document of reading B: the single entry `a: |⏎   x⏎` with the `m = 2` literal. -/
lemma readOneEntryB : TBlockNode 0 .blockIn v0 v10 [] :=
  .blockMap 0 .blockIn 0 v0 v0 v0 v10 [] [] (.none _) (.startOfLine _ _ (.nil _))
    (.single 0 v0 v0 v10 [] (.zero _)
      (.implicitKeyNode 0 v0 v1 v2 v10 [] [] keyA (GLit.mk _ 1)
        (.blockLiteral 1 .blockOut v2 v3 v3 v10 []
          (.inline 1 _ _ (.whites _ _ (.mk _ _ _ (.space _ 2) (.nil _))))
          (.none _) (by first | exact .of_same | exact .of_succ | decide) literalB
          ⟨_, literalB, .startOfLine _ _ (.nil _), by decide⟩)))

private lemma keyAnchoredB : TImplicitKey v12 v16 [Event.defineAnchor "x"] :=
  .jsonKey v12 v16 v16 _
    (.propsContent 0 .blockKey v12 v14 v15 v16 [Event.defineAnchor "x"] []
      (TCNsProperties.anchorFirst v12 v14 v14 [Event.defineAnchor "x"] []
        (And.intro
          (SCNsAnchorProperty.mk _ 2 v14
            (GPlus.mk _ _ _ (GChar.mk 'x' _ 3 ns_x) (.nil _))
            (gnot_anchor_of_head notAnchor_space))
          (by decide))
        (.none _))
      (.whites _ _ (.mk _ _ _ (.space _ 4) (.nil _))) (by first | exact nofun | exact fun _ => .of_same | exact fun _ => .of_succ | decide)
      (.plain 0 .blockKey v15 v16
        (SNsPlainOneLine.mk .blockKey v15 v16 v16
          (SNsPlainFirst.nonIndicator .blockKey 'b' _ 5 nsc_b notInd_b) (.nil _))))
    (.none _)

private lemma aliasValue (n : Nat) : TBlockNode n .blockOut v17 vEnd [Event.useAlias "x"] :=
  .flowInBlock n .blockOut v17 v18 vEnd vEnd _
    (.inline n _ _ (.whites _ _ (.mk _ _ _ (.space _ 7) (.nil _)))) (fun _ h => absurd h (by decide))
    (.alias n .flowOut v18 vEnd _
      (And.intro
        (SCNsAliasNode.mk _ 8 vEnd
          (GPlus.mk _ _ _ (GChar.mk 'x' _ 9 ns_x) (.nil _))
          (fun _ hg => by cases hg))
        (by decide)))
    (eofComments 10)

/-- Second document of the old reading B: the bare document `  &x b: *x`, a block mapping at
indent 2.  Since item 668 `implicitContinue` does not join it to `readOneEntryB`. -/
lemma secondDoc : TBlockNode 0 .blockIn v10 vEnd [Event.defineAnchor "x", Event.useAlias "x"] :=
  .blockMap 0 .blockIn 2 v10 v10 v10 vEnd [] _ (.none _) (.startOfLine _ _ (.nil _))
    (.single 2 v10 v12 vEnd _ (.succ 1 _ 0 v12 (.succ 0 _ 1 v12 (.zero _)))
      (.implicitKeyNode 2 v12 v16 v17 vEnd [Event.defineAnchor "x"] [Event.useAlias "x"]
        keyAnchoredB (GLit.mk _ 6) (aliasValue 3)))

private lemma streamOf {s' : SurfPos} {ev : List Event} (h : TBlockNode 0 .blockIn v0 s' ev) :
    TLYamlStream v0 s' ev := by
  have := TLYamlStream.single v0 v0 s' s' ev [] (.comments _ _ (.nil _))
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _ h freeOf))) (.nil _)
  simpa using this

lemma traceOf_literalA : TraceOf "a: |\n   x\n  &x b: *x" [] := ⟨RootBlockIndent.other (by decide), 10, streamOf readOneEntry⟩

end LiteralTail

/-! ## Refutation 3 (CLOSED by `[171]`'s line end, item 789): `- |⏎ a- *x`

The scanner and the parser read one sequence entry, the literal `a- *x`.  Before item 789 `[171]`
let the text line stop after `a`, and `TBlockSeqEntries.cons` started a second entry `- *x` there:
a trace `[useAlias "x"]`, ill-formed, at an accepted input (`¬ VerdictAll`, by scratch build). -/
section LiteralLineEnd

/-- A `[171]` text line does not stop before an `nb-char`; `-` is the one of the old reading. -/
lemma text_not_before_dash {n : Nat} {s : SurfPos} {r : List Char} {c : Nat} :
    ¬ SLNbLiteralText n s ⟨'-' :: r, c⟩ := fun h => by
  cases h with
  | mk _ _ _ _ hstop =>
    exact hstop _ (GChar.mk '-' r c (by unfold isNbChar; decide))

end LiteralLineEnd

/-! ## `BlockEnd` instantiated (Rule 2): the canonical end of block content under indent `n` -/
section BlockEndInstances

/-- The end of input stops at once, column kept. -/
example : BlockEnd 1 ⟨[], 3⟩ ⟨[], 3⟩ := .stop _ (by decide)

/-- A text line, a comment-looking line, then a line below the indent. -/
example : BlockEnd 1 ⟨" a\n #c\nb".toList, 0⟩ ⟨['b'], 0⟩ :=
  .line _ _ (by decide) (.stop ⟨" #c\nb".toList, 0⟩ (by decide))

/-- At indent 0 only the end of input stops (no document-marker clause yet). -/
example : BlockEnd 0 ⟨"a\nb".toList, 0⟩ ⟨[], 1⟩ :=
  .line _ _ (by decide) (.line ⟨"b".toList, 0⟩ _ (by decide) (.stop ⟨[], 1⟩ (by decide)))

/-- CRLF: the dropped line leaves the `\n`, which the next skip takes. -/
example : BlockEnd 2 ⟨"  a\r\n b".toList, 0⟩ ⟨['b'], 1⟩ :=
  .line _ _ (by decide) (.stop ⟨"\n b".toList, 0⟩ (by decide))

/-- `literal_det` is not vacuous: reading A of `a: |⏎   x⏎  &x b: *x` ends at the end of input,
which has the block follow. -/
example : BStopAt 1 (skipSep vEnd) := by decide

/-- `blockScalar_det` spent: every literal from `v3` whose end has the follow of `n = 1` ends, up to
separators, where reading A does. -/
lemma literal_end_of_follow {m : SurfPos} (h : SCLLiteral 1 v3 m) (f : BStopAt 1 (skipSep m)) :
    skipSep m = skipSep vEnd :=
  blockScalar_det (.inl h) (.inl literalA) f (by decide)

/-- Reading B (the literal ending before `  &x b: *x`) is outside the follow: its next
character sits at column 2. -/
example : ¬ BStopAt 1 (skipSep v10) := by decide

end BlockEndInstances

/-! ## `plain_det_block` instantiated (Rule 2) -/
section PlainFollowInstances

/-- The plain scalar `ab`, whole. -/
lemma plainAB : SNsPlain 0 .flowOut ⟨"ab".toList, 0⟩ ⟨[], 2⟩ :=
  .mk _ _ _ _ _ (.mk _ _ _ _ (.nonIndicator _ 'a' ['b'] 0 (by unfold isNsPlainSafe isNsChar; decide) (by decide))
    (.cons _ _ _ (.mk _ _ _ _ (.nil _) (.safe _ 'b' [] 1 (by unfold isNsPlainSafe isNsChar; decide) (by decide) (by decide))) (.nil _)))
    (.nil _)

/-- The end of input has the plain follow, at any indent. -/
example : PlainFollow 3 ⟨[], 2⟩ := ⟨_, .withComment _ _ _ (.noSep _ _ (.eof 2)) (.nil _), by decide⟩

/-- A scalar that stops before a character of its own line has no follow: no comment starts
at `b` behind `a`. -/
example : ¬ PlainFollow 0 ⟨['b'], 1⟩ := by
  rintro ⟨t, hc, hb⟩
  rw [← sslComments_skip hc] at hb
  revert hb; decide

/-- `plain_det_block` spent: every plain scalar from the start of `ab` whose end has the follow
is the whole of it. -/
lemma plain_end_of_follow {m : SurfPos} (h : SNsPlain 0 .flowOut ⟨"ab".toList, 0⟩ m)
    (f : PlainFollow 0 m) : m = ⟨[], 2⟩ :=
  plain_det_block (Nat.le_refl 0) h plainAB f
    ⟨_, .withComment _ _ _ (.noSep _ _ (.eof 2)) (.nil _), by decide⟩

end PlainFollowInstances

/-! ## `flowNode_det_block` and `key_flowNode` instantiated (Rule 2) -/
section FlowNodeInstances

/-- `flowNode_det_block` spent: a flow node from the start of `ab` whose end has the follow is
the plain scalar `ab`, with no event. -/
lemma flowNode_end_of_follow {m : SurfPos} {ev : List Event}
    (h : TFlowNode 0 .flowOut ⟨"ab".toList, 0⟩ m ev) (f : PlainFollow 0 m) : m = ⟨[], 2⟩ ∧ ev = [] :=
  flowNode_det_block (Nat.le_refl 0) h (.content _ _ _ _ _ (.plain _ _ _ _ plainAB)) f
    ⟨_, .withComment _ _ _ (.noSep _ _ (.eof 2)) (.nil _), by decide⟩

/-- The key `ab`, read in `block-key`. -/
lemma keyAB : TImplicitKey ⟨"ab".toList, 0⟩ ⟨[], 2⟩ [] :=
  .yamlKey _ _ _
    (.mk _ _ _ _ (.nonIndicator _ 'a' ['b'] 0 (by unfold isNsPlainSafe isNsChar; decide) (by decide))
      (.cons _ _ _ (.mk _ _ _ _ (.nil _) (.safe _ 'b' [] 1 (by unfold isNsPlainSafe isNsChar; decide) (by decide) (by decide))) (.nil _)))
    (.none _)

/-- `key_flowNode` spent: the key `ab` is a `flow-out` node with the same trace, at an
indentation the key context does not carry. -/
lemma keyAB_flowNode : ∃ m, TFlowNode 5 .flowOut ⟨"ab".toList, 0⟩ m [] :=
  (key_flowNode (n := 5) keyAB).imp fun _ h => h.1

/-- `key_embedding` spent: `flow-key` content at indentation 0 is `flow-in` content at 3. -/
lemma flowKey_content {s m : SurfPos} {ev : List Event} (h : TFlowContent 0 .flowKey s m ev) :
    TFlowContent 3 .flowIn s m ev :=
  (key_embedding .flow).1 _ _ _ h

end FlowNodeInstances

/-! ## `implicitKey_det` and `key_not_flowInBlock` instantiated (Rule 2) -/
section KeyFollowInstances

private abbrev k0 : SurfPos := ⟨"a:b".toList, 0⟩
private abbrev k1 : SurfPos := ⟨":b".toList, 1⟩
private abbrev k3 : SurfPos := ⟨[], 3⟩

private lemma safeKey (ch : Char) (h : isNsChar ch := by unfold isNsChar; decide) :
    isNsPlainSafe .blockKey ch := h

/-- `a:b`, the key `a`: it ends at the `:`. -/
lemma keyShort : TImplicitKey k0 k1 [] :=
  .yamlKey _ _ _ (.mk _ _ _ _ (.nonIndicator _ 'a' _ 0 (safeKey 'a') (by decide)) (.nil _)) (.none _)

/-- `a:b`, the key `a:b`: the `:` in front of `b` is a plain character. -/
lemma keyLong : TImplicitKey k0 k3 [] :=
  .yamlKey _ _ _ (.mk _ _ _ _ (.nonIndicator _ 'a' _ 0 (safeKey 'a') (by decide))
    (.cons _ _ _ (.mk _ _ _ _ (.nil _) (.colonSafe _ 'a' 'b' [] 1 (safeKey 'b')))
      (.cons _ _ _ (.mk _ _ _ _ (.nil _) (.safe _ 'b' [] 2 (safeKey 'b') (by decide) (by decide)))
        (.nil _)))) (.none _)

/-- Without the blank behind the `:` a key has two ends, so `implicitKey_det`'s `colonAt` is
needed: at `a:b` the short key's `:` is not one. -/
lemma not_implicitKey_det_free :
    ¬ ∀ {u₁ u₂ : SurfPos}, TImplicitKey k0 u₁ [] → TImplicitKey k0 u₂ [] → u₁ = u₂ := fun h =>
  absurd (congrArg SurfPos.col (h keyShort keyLong)) (by decide)

example : colonAt k1 = false ∧ ¬ KeyFollow k3 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨t, ho, hc⟩
  cases ho with
  | none => exact absurd hc (by decide)
  | some _ h =>
    cases h with
    | whites _ _ hw => cases hw with | mk => cases ‹SSWhite k3 _›

private abbrev c0 : SurfPos := ⟨"a:".toList, 0⟩
private abbrev c1 : SurfPos := ⟨":".toList, 1⟩

/-- `a:`, the key `a` in front of its `:`. -/
lemma keyColon : TImplicitKey c0 c1 [] :=
  .yamlKey _ _ _ (.mk _ _ _ _ (.nonIndicator _ 'a' _ 0 (safeKey 'a') (by decide)) (.nil _)) (.none _)

/-- `implicitKey_det` spent: every key from the start of `a:` in front of a `:` is `a`. -/
lemma key_end_of_colon {u : SurfPos} {ev : List Event} (h : TImplicitKey c0 u ev)
    (hc : colonAt u = true) : u = c1 ∧ ev = [] :=
  implicitKey_det h keyColon hc (by decide)

/-- `key_not_flowInBlock` spent: no `flow-out` node from the start of `a:` ends its line under
the block follow, so the block node there is not `[196]`'s flow node. -/
lemma no_flowInBlock_at_key {m t : SurfPos} {ev : List Event}
    (hn : TFlowNode 0 .flowOut c0 m ev) (hcom : SSLComments m t) (hb : BStopAt 0 (skipSep t)) :
    False :=
  key_not_flowInBlock keyColon (by decide) (Nat.le_refl 0) hn hcom hb

end KeyFollowInstances

/-! ## The block rules' statements instantiated (Rule 2), before any proof -/
section BlockStatementInstances

private abbrev d1 : SurfPos := ⟨"\n-".toList, 1⟩
private abbrev d2 : SurfPos := ⟨"-".toList, 0⟩
private abbrev dEnd : SurfPos := ⟨[], 1⟩

private lemma lfComments (r : List Char) (col : Nat) : SSLComments ⟨'\n' :: r, col⟩ ⟨r, 0⟩ :=
  .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)

/-- `-⏎-` from offset 1, the `block-out` node at `n = 1`, read as empty: it ends before the `-`. -/
lemma emptyAtBreak : TBlockNode 1 .blockOut d1 d2 [] := .emptyNode _ _ _ _ (lfComments _ _)

/-- The same node read as a sequence at column 0 with one empty entry: it ends at the end. -/
lemma seqAtBreak : TBlockNode 1 .blockOut d1 dEnd [] :=
  .blockSeq 1 .blockOut 0 d1 d1 d2 dEnd [] [] (.none _) (lfComments _ _)
    (.single 0 d2 d2 dEnd dEnd dEnd [] (.zero _) (GLit.mk _ 0) (fun _ h => by cases h)
      (.empty 0 .blockIn dEnd dEnd (eofComments 1)))

/-- Item 791's follow is too weak for a `block-out` node: both readings have `BStopAt 1`. -/
lemma not_blockDet_bstop : ¬ BlockDet (TBlockNode 1 .blockOut) (BStopAt 1) d1 := fun h =>
  absurd (h emptyAtBreak seqAtBreak (by decide) (by decide)).1
    (fun e => absurd (congrArg SurfPos.col e) (by decide))

/-- `NodeStop` drops the empty reading: its end is the node's own next entry. -/
example : ¬ NodeStop 1 .blockOut (skipSep d2) := by decide

/-- `BNodeDet` instantiated: under it, a reading of that node with the follow is the sequence. -/
lemma nodeDet_at_dash {m : SurfPos} {ev : List Event} (h : BNodeDet 1 .blockOut d1)
    (hm : TBlockNode 1 .blockOut d1 m ev) (f : NodeStop 1 .blockOut (skipSep m)) :
    skipSep m = dEnd ∧ ev = [] :=
  h (by decide) hm seqAtBreak f (by decide)

/-- `BlockAllDet` instantiated at the same start: its node conjunct at `(1, block-out)`. -/
lemma allDet_at_dash {m : SurfPos} {ev : List Event} (h : BlockAllDet d1)
    (hm : TBlockNode 1 .blockOut d1 m ev) (f : NodeStop 1 .blockOut (skipSep m)) :
    skipSep m = dEnd ∧ ev = [] :=
  nodeDet_at_dash ((h 1).1 .blockOut (.inr rfl)).1 hm f

private abbrev q0 : SurfPos := ⟨"?\n:".toList, 0⟩
private abbrev q1 : SurfPos := ⟨"\n:".toList, 1⟩
private abbrev q2 : SurfPos := ⟨":".toList, 0⟩

/-- `?⏎:` as the key-only entry: it ends before the `:`. -/
lemma keyOnlyEntry : TBlockMapEntry 0 q0 q2 [] :=
  .explicitEmpty 0 q0 q1 q2 [] (GLit.mk _ 0) (by decide) (.empty 0 .blockOut q1 q2 (lfComments _ _))

/-- `?⏎:` as one entry with an empty value. -/
lemma keyValueEntry : TBlockMapEntry 0 q0 dEnd [] :=
  .explicit 0 q0 q1 q2 q2 dEnd dEnd [] [] (GLit.mk _ 0) (by decide)
    (.empty 0 .blockOut q1 q2 (lfComments _ _)) (.zero _) (GLit.mk _ 0) (by decide)
    (.empty 0 .blockOut dEnd dEnd (eofComments 1))

/-- A block node's follow is too weak for one mapping entry: both readings have it. -/
lemma not_blockDet_nodeStop : ¬ BlockDet (TBlockMapEntry 0) (NodeStop 1 .blockOut) q0 := fun h =>
  absurd (h keyOnlyEntry keyValueEntry (by decide) (by decide)).1
    (fun e => absurd (congrArg SurfPos.col e) (by decide))

/-- `EntryStop` drops the key-only reading. -/
example : ¬ EntryStop 0 (skipSep q2) := by decide

/-- `BMapEntryDet` instantiated: under it, an entry at `?⏎:` with the follow has the value. -/
lemma entryDet_at_colon {m : SurfPos} {ev : List Event} (h : BMapEntryDet 0 q0)
    (hm : TBlockMapEntry 0 q0 m ev) (f : EntryStop 0 (skipSep m)) : skipSep m = dEnd ∧ ev = [] :=
  h rfl hm keyValueEntry f (by decide)

/-- The two readings of `?⏎:` are an `EntryPair`: the key alone, then the `:`'s empty value. -/
lemma pair_at_colon : EntryPair 0 q2 [] dEnd [] :=
  ⟨rfl, dEnd, [], GLit.mk _ 0, by decide, .empty 0 .blockOut dEnd dEnd (eofComments 1), rfl⟩

/-- `BMapEntryPairDet` instantiated at `?⏎:`: its first side is false there, the pair is left. -/
lemma entryPairDet_at_colon (h : BMapEntryPairDet 0 q0) :
    EntryPair 0 q2 [] dEnd [] ∨ EntryPair 0 dEnd [] q2 [] :=
  (h rfl keyOnlyEntry keyValueEntry (by decide) (by decide)).resolve_left fun e =>
    absurd (congrArg SurfPos.col e.1) (by decide)

/-- `BlockAllDet`'s entry conjunct gives item 802's statement at `?⏎:` (`bMapEntryDet_of_pair`). -/
lemma allDet_entry_at_colon {m : SurfPos} {ev : List Event} (h : BlockAllDet q0)
    (hm : TBlockMapEntry 0 q0 m ev) (f : EntryStop 0 (skipSep m)) : skipSep m = dEnd ∧ ev = [] :=
  entryDet_at_colon (bMapEntryDet_of_pair (h 0).2.2.2.2.1) hm f

/-- `blockAllDet` at `-⏎-`: a `(1, block-out)` node there with its follow is the sequence. -/
lemma dash_unique {m : SurfPos} {ev : List Event} (hm : TBlockNode 1 .blockOut d1 m ev)
    (f : NodeStop 1 .blockOut (skipSep m)) : skipSep m = dEnd ∧ ev = [] :=
  allDet_at_dash (blockAllDet d1) hm f

/-- `blockAllDet` at `?⏎:`: an entry there with its follow has the value. -/
lemma colon_unique {m : SurfPos} {ev : List Event} (hm : TBlockMapEntry 0 q0 m ev)
    (f : EntryStop 0 (skipSep m)) : skipSep m = dEnd ∧ ev = [] :=
  allDet_entry_at_colon (blockAllDet q0) hm f

/-- `blockAllDet`'s pair conjunct at `?⏎:`: the two readings are the pair, key alone first. -/
example : EntryPair 0 q2 [] dEnd [] ∨ EntryPair 0 dEnd [] q2 [] :=
  entryPairDet_at_colon (blockAllDet q0 0).2.2.2.2.1

/-- `endMapEntry` instantiated: the key-only entry ends at a line's start. -/
example : EndShape q2 := endMapEntry keyOnlyEntry

/-- `a:⏎- b⏎- c`: the second `-` is not behind the value node `(1, block-out)`, but is behind
it for item 791's follow; `?⏎:*a :`: `:*a` is a key, so the `?` entry may end before it. -/
example : ¬ NodeStop 1 .blockOut ⟨"- c".toList, 0⟩ ∧ BStopAt 1 ⟨"- c".toList, 0⟩ ∧
    ¬ SeqStop 0 ⟨"- c".toList, 0⟩ ∧ SeqStop 0 ⟨"c:".toList, 0⟩ ∧ EntryStop 0 ⟨":*a :".toList, 0⟩ := by
  decide

end BlockStatementInstances

end L4YAML.Tests.Guards.TraceOfBlockAmbiguity