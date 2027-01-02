module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockScalarSuccess
public import L4YAML.Proofs.GrammarEquivalence.GrammarNormalizedFold
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockPlainOwnerStop

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScalarProduction L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarFlowCommentNative
open L4YAML.Tests.Guards.GrammarNormalizedFold
open L4YAML.Tests.Guards.GrammarBlockPlainOwnerStop
open L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.ScalarCoupling
namespace L4YAML.Tests.Guards.GrammarBlockPlainSource

def BlockCtx (c : YamlContext) : Prop := inside c=false

lemma safe_block_bool {c : YamlContext} {ch : Char} (hc : BlockCtx c)
    (h : isNsPlainSafe c ch) : isPlainSafeBool ch false = true := by
  apply (isPlainSafe_iff ch false).2
  cases c <;> simp [BlockCtx,inside] at hc <;> exact ⟨h.2.1,h.1,h.2.2.1,h.2.2.2⟩

lemma block_first_ok {c : YamlContext} {s m : SurfPos} (hc : BlockCtx c)
    (h : SNsPlainFirst c s m) : PlainFirstOk false s m := by
  cases h with
  | nonIndicator ch rest col hs hi =>
    exact .nonIndicator ch rest col (safe_block_bool hc hs) (Bool.eq_false_iff.mpr
      (fun h => hi ((isIndicator_iff ch).mp h)))
  | dashSafe ch rest col hs => exact .indicator '-' ch rest col (Or.inl rfl) (safe_block_bool hc hs)
  | colonSafe ch rest col hs => exact .indicator ':' ch rest col (Or.inr (Or.inr rfl)) (safe_block_bool hc hs)
  | questionSafe ch rest col hs => exact .indicator '?' ch rest col (Or.inr (Or.inl rfl)) (safe_block_bool hc hs)

lemma block_char_ok {c : YamlContext} {b : Bool} {s m : SurfPos} (hc : BlockCtx c)
    (h : SNsPlainChar c s m) : PlainCharOk false b s m := by
  cases h with
  | safe ch rest col hs hn hh => exact .safe b ch rest col (safe_block_bool hc hs) hn hh
  | colonSafe p ch rest col hs => exact .colonSafe b ch rest col (safe_block_bool hc hs)

lemma block_entry_ok {c : YamlContext} {s m : SurfPos} (hc : BlockCtx c)
    (h : SNbNsPlainInLineEntry c s m) (hcol : 1 ≤ s.col) : PlainEntryOk false s m := by
  cases h with
  | mk _ _ hw hch =>
    cases hw with
    | nil => exact .noWhite _ _ (block_char_ok hc hch)
    | cons _ _ _ hn hr => exact .white _ _ _ (.mk _ _ _ hn hr) (block_char_ok hc hch)
  | hash _ hl =>
    cases hl
    exact .noWhite _ _ (.hash _ _ (by simp at hcol; omega))

lemma block_entries_ok {c : YamlContext} {s m : SurfPos} (hc : BlockCtx c)
    (h : GStar (SNbNsPlainInLineEntry c) s m) (hcol : 1 ≤ s.col) :
    GStar (PlainEntryOk false) s m := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ h1 _ ih =>
    exact .cons _ _ _ (block_entry_ok hc h1 hcol) (ih (pstep_col (PStep.entry (n := 0) h1)))

lemma block_one_line_ok {c : YamlContext} {s m : SurfPos} (hc : BlockCtx c)
    (h : SNsPlainOneLine c s m) : PlainOneLineOk false s m := by
  cases h with
  | mk _ _ hf hs => exact .mk _ _ _ (block_first_ok hc hf) (block_entries_ok hc hs (first_col hf))

lemma actual_block_plain_one_line_exact {c : YamlContext} {s t : ScannerState}
    {q m p : SurfPos} {b : Bool}
    (hc : BlockCtx c) (hflow : s.inFlow = false) (hcorr : ScannerSurfCorr s q)
    (hg : SNsPlainOneLine c q m) (hw : GStar SSWhite m p)
    (hstop : PlainStopOk false b p.chars) (hhw : b = true → p.chars.length < m.chars.length)
    (hdoc : s.col = 0 → atDocumentBoundary s = false)
    (hscan : scanPlainScalar s = .ok t) :
    ScannerSurfCorr t p := by
  have hder := block_one_line_ok hc hg
  rw [← hflow] at hder hstop
  obtain ⟨t',_,hscan',ht',_⟩ := scanPlainScalar_accepts s hcorr hder hw hstop hhw hdoc
  rw [hscan] at hscan'
  cases hscan'
  exact ht'

lemma block_colon_stop {p : SurfPos} (h : colonAt p=true) :
    PlainStopOk false false p.chars := by
  obtain ⟨r,col,rfl,hb⟩ := colonAt_shape h
  cases r with
  | nil => simp [PlainStopOk]
  | cons x xs =>
    have h := hb x xs rfl
    rcases h with rfl|rfl|rfl|rfl <;> simp [PlainStopOk,isBlankBool,isWhiteSpaceBool,isSpaceBool,isTabBool,isLineBreakBool,isLineFeedBool,isCarriageReturnBool]

/-- An original block implicit plain key followed by its own colon exactly
replays the native successful scalar; the indentation floor is irrelevant
for a one-line key. -/
lemma actual_block_key_plain_exact {n : Nat} {s t : ScannerState} {q m : SurfPos}
    (hf : s.inFlow = false) (hcorr : ScannerSurfCorr s q)
    (hg : SNsPlain n .blockKey q m) (hstop : KeyFollow m)
    (hdoc : s.col = 0 → atDocumentBoundary s = false)
    (hscan : scanPlainScalar s = .ok t) :
    ∃ p, GStar SSWhite m p ∧ ScannerSurfCorr t p := by
  obtain ⟨p,hsep,hl⟩ := hstop
  have hw := GOpt_sepInLine_to_gstar hsep
  exact ⟨p,hw,actual_block_plain_one_line_exact (by rfl) hf hcorr hg hw
    (block_colon_stop hl) (by simp) hdoc hscan⟩



lemma handleBlockLineBreak_accepts_exact (sc : ScannerState) {n : Nat} {sp sp₁ sp₂ sp' : SurfPos}
    (content : String) (contentIndent : Nat)
    (hb : SBBreakOk sp sp₁) (hblank : GStar (SLEmptyOk n) sp₁ sp₂) (hpre : SFlowLinePrefix n sp₂ sp')
    (hcorr : ScannerSurfCorr sc sp) (hfloor : (n : Int) > sc.currentIndent)
    (hsp : sp'.chars.head? ≠ some ' ') (htab : sp'.chars.head? ≠ some '\t')
    (hnb : ∀ c, sp'.chars.head? = some c → isLineBreakBool c = false)
    (hci : contentIndent ≤ n) (hdoc : ExactMarkerFree sp') :
    ∃ k s', collectPlainScalar_handleBlockLineBreak sc content contentIndent sc.inputEnd =
        some (content ++ (if k > 0 then String.ofList (List.replicate k '\n') else " "), s') ∧
      ScannerSurfCorr s' sp' ∧ Keeps sc s' := by
  obtain ⟨h1, k1⟩ := consumeNewline_accepts sc hb hcorr
  have hfuel := fuel_of_corr h1
  obtain ⟨sc₂, k, hloop, h2, k2⟩ := skipBlankLinesLoop_accepts hblank (consumeNewline sc) 0
    (sc.inputEnd - (consumeNewline sc).offset + 1) sc.inputEnd sp' h1
    (by rw [k1.currentIndent]; exact hfloor) (flowLinePrefix_toGStar hpre) hsp htab hnb (by rw [← k1.2.1]; exact hfuel)
  obtain ⟨h3, _, k3⟩ := flowLinePrefix_accepts sc₂ hpre h2 hsp htab
    (by rw [(k1.trans k2).currentIndent]; exact hfloor)
  rcases hpre with ⟨_, _, hind, hopt⟩
  have hfuel₂ := fuel_of_corr h2
  obtain ⟨spa, ha, hw, hasp, hacol⟩ := skipSpacesLoop_prefix_accepts n sc₂ sp₂ _ sp'
    (sc₂.inputEnd - sc₂.offset) hind (GOpt_sepInLine_to_gstar hopt) h2 hsp (by omega)
  have hcol : ¬ ((skipSpaces sc₂).col < contentIndent) := by
    have := ha.col_eq; unfold skipSpaces; omega
  have hdb : atDocumentBoundary (skipSpaces sc₂) = false := by
    have hnd : ExactMarkerFree spa := by
      cases hw with
      | nil => exact hdoc
      | cons _ _ _ h _ =>
        cases h <;> intro _ hh <;> cases hh
    unfold skipSpaces
    exact boundary_false ha hnd
  refine ⟨k, _, ?_, h3, k1.trans (k2.trans k3)⟩
  unfold collectPlainScalar_handleBlockLineBreak
  simp only [hloop, Nat.zero_add, hcol, hdb, ite_false, Bool.false_eq_true]
  by_cases hk : k > 0 <;> simp [hk]

lemma collectPlainScalarLoop_blockFold_step_exact (sc : ScannerState) {n : Nat}
    {sp sp₁ sp₂ sp' : SurfPos} (content spaces : String) (contentIndent fuel : Nat)
    (hb : SBBreakOk sp sp₁) (hblank : GStar (SLEmptyOk n) sp₁ sp₂)
    (hpre : SFlowLinePrefix n sp₂ sp')
    (hcorr : ScannerSurfCorr sc sp) (hfloor : (n : Int) > sc.currentIndent)
    (hsp : sp'.chars.head? ≠ some ' ') (htab : sp'.chars.head? ≠ some '\t')
    (hnb : ∀ c, sp'.chars.head? = some c → isLineBreakBool c = false)
    (hhash : sp'.chars.head? ≠ some '#')
    (hci : contentIndent ≤ n) (hdoc : ExactMarkerFree sp') :
    ∃ k s', ScannerSurfCorr s' sp' ∧ Keeps sc s' ∧
      ∀ result,
        collectPlainScalarLoop s'
          (content ++ (if k > 0 then String.ofList (List.replicate k '\n') else " ")) ""
          fuel false contentIndent sc.inputEnd = .ok result →
        result.content.length >
          (content ++ (if k > 0 then String.ofList (List.replicate k '\n') else " ")).length →
        collectPlainScalarLoop sc content spaces (fuel + 1) false contentIndent sc.inputEnd =
          .ok result := by
  obtain ⟨k, s', hblk, hcorr', hk⟩ :=
    handleBlockLineBreak_accepts_exact sc content contentIndent hb hblank hpre hcorr hfloor hsp htab
      hnb hci hdoc
  refine ⟨k, s', hcorr', hk, fun result hloop hlen => ?_⟩
  obtain ⟨c, rest, hs, hlb⟩ := hb.head
  obtain ⟨cs, col⟩ := sp
  simp only at hs; subst hs
  have hpeek : sc.peek? = some c := (peek_of_corr hcorr).1
  have hterm : collectPlainScalar_terminates? c sc content spaces false = none := by
    have hnd : NotDocMarker ⟨c :: rest, col⟩ := by
      cases hb <;> intro _ <;> exact ⟨fun r h => by simp at h, fun r h => by simp at h⟩
    have hdb : atDocumentBoundary sc = false := by
      simp [atDocumentBoundary, atDocumentStart_false_of_corr hcorr hnd,
        atDocumentEnd_false_of_corr hcorr hnd]
    cases hb <;> simp [collectPlainScalar_terminates?, hdb] <;> (intro _; decide)
  have hnotLe : ¬ (result.content.length ≤
      (content ++ (if k > 0 then String.ofList (List.replicate k '\n') else " ")).length) := by
    omega
  simp only [collectPlainScalarLoop, hpeek, hterm, hlb, ite_true, Bool.false_eq_true, ite_false,
    hblk]
  obtain ⟨chars, col⟩ := sp'
  cases chars with
  | nil => simp only [peek_none_of_corr hcorr', hloop, hnotLe, ite_false]
  | cons d tl =>
    have hpk := (peek_of_corr hcorr').1
    have hd : d ≠ '#' := by intro h; subst h; exact hhash rfl
    simp only [hpk]
    split
    · rename_i heq; exact absurd (Option.some.inj heq) hd
    · simp only [hloop, hnotLe, ite_false]

inductive ExactBlockNextLine (n : Nat) : SurfPos → SurfPos → Prop where
  | mk (s s_ws s₁ s₂ s₃ s₄ s' : SurfPos) :
      GStar SSWhite s s_ws → SBBreakOk s_ws s₁ →
      GStar (SLEmptyOk n) s₁ s₂ → SFlowLinePrefix n s₂ s₃ →
      s₃.chars.head? ≠ some '#' → ExactMarkerFree s₃ →
      PlainCharOk false false s₃ s₄ → GStar (PlainEntryOk false) s₄ s' →
      ExactBlockNextLine n s s'

lemma block_nextLine_exact {n : Nat} {c : YamlContext} {q r : SurfPos}
    (hc : BlockCtx c) (h : SSNsPlainNextLine n c q r) (hfree : SForbiddenFree q r) :
    ExactBlockNextLine n q r := by
  cases h with
  | mk _ ws b e a first hw hb he hpre hch hrest =>
    obtain ⟨ch,tail,col,hpos,hpos',h1,h2,h3⟩ := plainChar_pos hch
    have hstop : SepStop e := by rw [hpos]; exact ⟨h1,h2,h3⟩
    have hne : e.chars≠[] := by rw [hpos]; simp
    obtain ⟨_,hnlf⟩ := prefix_nonempty_nonlf hpre hne hstop
    obtain ⟨b',hb',he'⟩ := normalized_fold_break hb he hnlf
    have hhash : e.chars.head? ≠ some '#' := by rw [hpos]; simp [h3]
    have hwS := gstar_suffix (fun _ _ h => sswhite_suffix h) hw
    have hbS := sbBreak_suffix hb
    have heS := gstar_suffix (fun _ _ h => sLEmpty_suffix h) he
    have hpreS := sFlowLinePrefix_suffix hpre
    have hqS := hbS.trans hwS
    have hqB := heS.trans hqS
    have hqE := hpreS.trans hqB
    have hwslen := hwS.length_le
    have hblen : ws.chars.length < q.chars.length := by cases hb <;> simp_all <;> omega
    have helen := heS.length_le
    have hprelen := hpreS.length_le
    have hrestlen := (gstar_suffix (fun _ _ h => snbNsPlainInLineEntry_suffix h) hrest).length_le
    have hcharlen : a.chars.length < e.chars.length := by rw [hpos,hpos']; simp
    have hline : Good q.chars e := by
      have hgood := (sbBreak_ls hb) q.chars hwS (by
        apply (gstar_ls sswhite_ls (fun _ _ h => sswhite_suffix h)) hw q.chars (List.suffix_refl _)
        intro _ hlt; omega)
      have hgood' := (gstar_ls sLEmpty_ls (fun _ _ h => sLEmpty_suffix h)) he q.chars hqS hgood
      exact sFlowLinePrefix_ls hpre q.chars hqB hgood'
    have hdoc := marker_free_inside hfree hqE hline (by omega) (by omega)
    exact .mk _ _ _ _ _ _ _ hw hb' he' hpre hhash hdoc (block_char_ok hc hch)
      (block_entries_ok hc hrest (by cases hch <;> simp_all <;> omega))

lemma block_nextLines_exact {n : Nat} {c : YamlContext} {q r : SurfPos}
    (hc : BlockCtx c) (h : GStar (SSNsPlainNextLine n c) q r) (hcol : 1≤q.col)
    (hfree : SForbiddenFree q r) : GStar (ExactBlockNextLine n) q r := by
  induction h with
  | nil => exact .nil _
  | cons a b d hh ht ih =>
    have hbcol := steps_col (nextLine_steps hh) hcol
    have htail := gstar_suffix (fun _ _ h => ssNsPlainNextLine_suffix h) ht
    have hshort := L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree.shorten hfree htail.length_le
    obtain ⟨pre,hpre⟩ := ssNsPlainNextLine_suffix hh
    have hf : SForbiddenFree b d := hfree.restrict hpre.symm (by intro hz; omega)
    exact .cons _ _ _ (block_nextLine_exact hc hh hshort) (ih hbcol hf)

/-- The old terminal receipt plus the native tab-before-floor blank. -/
abbrev ExtendedPlainEnd (n ci : Nat) (b : Bool) (w : SurfPos) :=
  (PlainStopOk false b w.chars ∨ PlainBreakStopOk n ci w) ∨ (ci=n ∧ TabBlankStop n w)

lemma collectPlainScalarLoop_blockNextLines_extended {n : Nat} {sp sp' : SurfPos}
    (hnext : GStar (ExactBlockNextLine n) sp sp') :
    ∀ (sc : ScannerState) (content : String) (contentIndent fuel ie : Nat) (sp'' : SurfPos)
      (hadWhite : Bool),
      ScannerSurfCorr sc sp → sc.inputEnd = ie → (n : Int) > sc.currentIndent →
      (contentIndent ≤ n) → contentIndent=(max 0 (sc.currentIndent+1)).toNat → sp.col > 0 →
      GStar SSWhite sp' sp'' →
      ExtendedPlainEnd n contentIndent hadWhite sp'' →
      (hadWhite = true → sp''.chars.length < sp'.chars.length) →
      sp.chars.length < fuel →
      ∃ result,
        collectPlainScalarLoop sc content "" fuel false contentIndent ie = .ok result ∧
        ScannerSurfCorr result.state sp'' ∧ Keeps sc result.state ∧
        content.length ≤ result.content.length := by
  induction hnext with
  | nil s =>
    intro sc content ci fuel ie sp'' hw hcorr hie hfloor hci hmin hcol hwhite hstop hhw hfuel
    obtain ⟨sc₃, spaces₃, k₃, heq₃, hc₃, hk₃, hl₃, hs₃⟩ :=
      collectPlainScalarLoop_whites hwhite sc content "" false ci ie hcorr hcol
    obtain ⟨f, hF⟩ : ∃ f, fuel = (f + 1) + k₃ := ⟨fuel - k₃ - 1, by omega⟩
    refine ⟨{ content, spaces := spaces₃, state := sc₃, terminated := true }, ?_, hc₃, hk₃,
      Nat.le_refl _⟩
    rw [hF, heq₃]
    have hfloor₃ : (n : Int) > sc₃.currentIndent := by rw [hk₃.currentIndent]; exact hfloor
    rcases hstop with (hstop | hbrk) | ⟨hcn,htab⟩
    · have hsp : hw = true → spaces₃.length > 0 := fun h => by
        have := hhw h; simp at hs₃; omega
      exact collectPlainScalarLoop_stops sc₃ content spaces₃ f false ci ie hc₃ hstop hsp
    · have hie' : ie = sc₃.inputEnd := by rw [← hie, hk₃.2.1]
      subst hie'
      exact collectPlainScalarLoop_breakStop sc₃ hc₃ hbrk hfloor₃ hci f content spaces₃
    · have hie' : ie = sc₃.inputEnd := by rw [← hie, hk₃.2.1]
      subst hie'
      have hmin' : n=(max 0 (sc₃.currentIndent+1)).toNat := by rw [hk₃.currentIndent,←hmin,hcn]
      rw [hcn]
      exact collect_block_tab_stop hc₃ htab hmin' f content spaces₃
  | cons s₁ s₂ s₃ hstep _ ih =>
    intro sc content ci fuel ie sp'' hw hcorr hie hfloor hci hmin hcol hwhite hstop hhw hfuel
    obtain ⟨_, s_ws, t₁, t₂, t₃, t₄, hws, hb, hblank, hpre, hhash, hdoc, hch, hent⟩ := hstep
    obtain ⟨scw, spaces', kw, heqw, hcw, hkw, hlw, _⟩ :=
      collectPlainScalarLoop_whites hws sc content "" false ci ie hcorr hcol
    obtain ⟨hsp, htab, hnb⟩ := hch.landing_ok hhash
    have hl₁ := hb.length_lt
    have hl₂ := GStar_SLEmptyOk_length hblank
    have hl₃ := flowLinePrefix_length hpre
    obtain ⟨hl₄, hcol₄⟩ := hch.len_col
    have hfold : ∃ folded s', ScannerSurfCorr s' t₂ ∧ Keeps scw s' ∧
        ∀ result,
          collectPlainScalarLoop s' (content ++ folded) "" (fuel - kw - 1) false ci ie =
            .ok result →
          result.content.length > (content ++ folded).length →
          collectPlainScalarLoop scw content spaces' (fuel - kw - 1 + 1) false ci ie =
            .ok result := by
      obtain ⟨k, s', hc', hk', hstepF⟩ :=
        collectPlainScalarLoop_blockFold_step_exact scw content spaces' ci (fuel - kw - 1) hb hblank
          hpre hcw (by rw [hkw.currentIndent]; exact hfloor) hsp htab hnb hhash hci hdoc
      rw [hkw.2.1, hie] at hstepF
      exact ⟨_, s', hc', hk', hstepF⟩
    obtain ⟨folded, s', hc', hk', hstepF⟩ := hfold
    obtain ⟨c, heqc, hcc, hkc⟩ :=
      collectPlainScalarLoop_char_step s' _ "" ci ie hch hc'
        (fun _ => boundary_false hc' hdoc) (fun _ => rfl)
    obtain ⟨sc₂, content₂, k₂, heq₂, hc₂, hk₂, hl₅, hcl₂, hlen₂⟩ :=
      collectPlainScalarLoop_entries hent s'.advance _ ci ie hcc (by omega)
    obtain ⟨result, hloop, hcr, hkr, hlr⟩ :=
      ih sc₂ content₂ ci (fuel - kw - 2 - k₂) ie sp'' hw hc₂
        (by rw [hk₂.2.1, hkc.2.1, hk'.2.1, hkw.2.1, hie])
        (by rw [((hkw.trans hk').trans (hkc.trans hk₂)).currentIndent]; exact hfloor)
        hci (by rw [((hkw.trans hk').trans (hkc.trans hk₂)).currentIndent]; exact hmin) (by omega) hwhite hstop hhw (by omega)
    have hX : (content ++ folded ++ "" ++ String.singleton c).length =
        (content ++ folded).length + 1 := by
      simp [String.length_append]
    have hcf : content.length ≤ (content ++ folded).length := by simp [String.length_append]
    rw [hX] at hlen₂
    refine ⟨result, ?_, hcr, (((hkw.trans hk').trans hkc).trans hk₂).trans hkr, by omega⟩
    rw [show fuel = (fuel - kw - 1 + 1) + kw by omega, heqw]
    apply hstepF result
    · rw [show fuel - kw - 1 = (fuel - kw - 2 - k₂ + k₂) + 1 by omega, heqc, heq₂]; exact hloop
    · omega

lemma scan_block_plain_extended (sc : ScannerState) {n : Nat} {sp sp₁ sp' sp'' : SurfPos}
    {hadWhite : Bool}
    (hflow : sc.inFlow=false)
    (hcorr : ScannerSurfCorr sc sp)
    (hder : PlainOneLineOk false sp sp₁)
    (hnext : GStar (ExactBlockNextLine n) sp₁ sp')
    (hwhite : GStar SSWhite sp' sp'')
    (hstop : ExtendedPlainEnd n (max 0 (sc.currentIndent + 1)).toNat hadWhite sp'')
    (hhw : hadWhite = true → sp''.chars.length < sp'.chars.length)
    (hdoc : sc.col = 0 → atDocumentBoundary sc = false)
    (hfloor : (n : Int) > sc.currentIndent)
    (hci : (max 0 (sc.currentIndent + 1)).toNat ≤ n) :
    ∃ s' content, scanPlainScalar sc = .ok s' ∧ ScannerSurfCorr s' sp'' ∧
      s'.tokens = sc.tokens.push { pos := sc.currentPos, val := .scalar content .plain } := by
  have ⟨s₁, hf, hstar⟩ : ∃ s₁, PlainFirstOk false sp s₁ ∧
      GStar (PlainEntryOk false) s₁ sp₁ :=
    match sp, sp₁, hder with
    | _, _, .mk _ s₁ _ hf hstar => ⟨s₁, hf, hstar⟩
  have hfuel := fuel_of_corr hcorr
  obtain ⟨hl₁, hcol₁⟩ := hf.len_col
  obtain ⟨c, heq₁, hc₁, hk₁⟩ :=
    collectPlainScalarLoop_first_step sc (inFlow := false) (sp := sp) (sp' := s₁)
      (max 0 (sc.currentIndent + 1)).toNat sc.inputEnd hf hcorr hdoc
  obtain ⟨sc₂, content₂, k₂, heq₂, hc₂, hk₂, hl₂, hcl₂, _⟩ :=
    collectPlainScalarLoop_entries hstar sc.advance (String.singleton c)
      (max 0 (sc.currentIndent + 1)).toNat sc.inputEnd hc₁
      (by omega)
  obtain ⟨⟨rc, rs, rst, rt⟩, hloop₃, hcr, hkr, _⟩ :=
    collectPlainScalarLoop_blockNextLines_extended hnext sc₂ content₂
      (max 0 (sc.currentIndent + 1)).toNat
      ((sc.inputEnd - sc.offset + 1) * 2 - (k₂ + 1)) sc.inputEnd sp'' hadWhite hc₂
      (hk₁.trans hk₂).2.1 (by rw [(hk₁.trans hk₂).currentIndent]; exact hfloor)
      hci (by rw [(hk₁.trans hk₂).currentIndent]) (by omega) hwhite hstop hhw (by omega)
  simp only at hcr hkr
  have hk := hk₁.trans (hk₂.trans hkr)
  have hloop : collectPlainScalarLoop sc "" "" ((sc.inputEnd - sc.offset + 1) * 2)
      false (max 0 (sc.currentIndent + 1)).toNat sc.inputEnd =
      .ok { content := rc, spaces := rs, state := rst, terminated := rt } := by
    rw [show (sc.inputEnd - sc.offset + 1) * 2 =
      (((sc.inputEnd - sc.offset + 1) * 2 - (k₂ + 1)) + k₂) + 1 by omega, heq₁, heq₂]
    exact hloop₃
  refine ⟨{ rst.emitAt sc.currentPos (.scalar (trimTrailingWS rc) .plain) with
      simpleKeyAllowed := false, needIndentCheck := false }, trimTrailingWS rc, ?_,
    corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ hcr), ?_⟩
  · unfold scanPlainScalar
    simp only [hflow, Bool.false_eq_true, ite_false, hloop, bind, Except.bind]
  · simp [ScannerState.emitAt, hk.1]

lemma scan_block_plain_exact (sc : ScannerState) {n : Nat} {sp sp₁ sp' sp'' : SurfPos}
    {hadWhite : Bool}
    (hflow : sc.inFlow=false) (hcorr : ScannerSurfCorr sc sp)
    (hder : PlainOneLineOk false sp sp₁) (hnext : GStar (ExactBlockNextLine n) sp₁ sp')
    (hwhite : GStar SSWhite sp' sp'')
    (hstop : PlainStopOk false hadWhite sp''.chars ∨ PlainBreakStopOk n (max 0 (sc.currentIndent + 1)).toNat sp'')
    (hhw : hadWhite = true → sp''.chars.length < sp'.chars.length)
    (hdoc : sc.col = 0 → atDocumentBoundary sc = false)
    (hfloor : (n : Int) > sc.currentIndent) (hci : (max 0 (sc.currentIndent + 1)).toNat ≤ n) :
    ∃ s' content, scanPlainScalar sc = .ok s' ∧ ScannerSurfCorr s' sp'' ∧
      s'.tokens = sc.tokens.push { pos := sc.currentPos, val := .scalar content .plain } :=
  scan_block_plain_extended sc hflow hcorr hder hnext hwhite (.inl hstop) hhw hdoc hfloor hci

end L4YAML.Tests.Guards.GrammarBlockPlainSource
