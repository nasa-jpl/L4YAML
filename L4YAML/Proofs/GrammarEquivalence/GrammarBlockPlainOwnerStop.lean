module
public import L4YAML.Proofs.Production.Acceptance.Plain
public import L4YAML.Proofs.Serialization.TraceOf.UniqueStream
public import L4YAML.Proofs.GrammarEquivalence.SkipLineSound

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Acceptance L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.ScalarProduction
open L4YAML.Tests.Guards.SkipLineSound (split_white whites_at_colzero)
namespace L4YAML.Tests.Guards.GrammarBlockPlainOwnerStop

/-- The scanner has one additional stopping case outside the old
PlainBreakStopOk vocabulary: an all-white line with a TAB before the floor. -/
inductive TabBlankStop (n : Nat) : SurfPos → Prop where
  | mk {s b l a w e : SurfPos} {m : Nat} :
      SBBreakOk s b → GStar (SLEmptyOk n) b l → SIndent m l a →
      a.chars.head?=some '\t' → GStar SSWhite a w → SBBreakOk w e →
      m<n → TabBlankStop n s

abbrev SourceBreakStop (n : Nat) (s : SurfPos) :=
  PlainBreakStopOk n n s ∨ TabBlankStop n s

lemma split_spaces (cs : List Char) (col : Nat) :
    ∃ (m : Nat) (a : SurfPos), SIndent m ⟨cs,col⟩ a ∧ a.chars.head?≠some ' ' ∧
      a.col=col+m ∧ a.chars.length+m=cs.length := by
  induction cs generalizing col with
  | nil => exact ⟨0,⟨[],col⟩,.zero _,by simp,by simp,by simp⟩
  | cons c rest ih =>
    by_cases h : c=' '
    · subst c
      obtain ⟨m,a,h1,h2,h3,h4⟩ := ih (col+1)
      exact ⟨m+1,a,.succ m rest col a h1,h2,by omega,by simp;omega⟩
    · exact ⟨0,⟨c::rest,col⟩,.zero _,by simpa using h,by simp,by simp⟩

lemma white_end {s : SurfPos} :
    ∃ w, GStar SSWhite s w ∧ w.chars.head?≠some ' ' ∧ w.chars.head?≠some '\t' := by
  obtain ⟨cs,col⟩ := s
  obtain ⟨w,hw,_,hn,_,_⟩ := split_white cs col
  exact ⟨w,hw,fun h => (hn ' ' (by rw [h];simp)).1 rfl,
    fun h => (hn '\t' (by rw [h];simp)).2 rfl⟩

lemma opt_whites {a b : SurfPos} (h : GStar SSWhite a b) : GOpt SSeparateInLine a b := by
  cases h with
  | nil => exact .none _
  | cons a m b h1 h2 => exact .some _ _ (.whites _ _ (.mk _ _ _ h1 h2))

lemma white_line_prefix {l a w : SurfPos} {m n : Nat}
    (hs : SIndent m l a) (hw : GStar SSWhite a w) (hm : n≤m) :
    SFlowLinePrefix n l w := by
  have hs' : SIndent (n+(m-n)) l a := by rw [show n+(m-n)=m by omega]; exact hs
  obtain ⟨p,hp,hr⟩ := sindent_split hs'
  exact .mk _ _ _ _ hp (opt_whites (L4YAML.Proofs.Serialization.TraceOf.gstar_append (sindent_to_gstar_sswhite hr) hw))

lemma break_canonical {s : SurfPos} {c : Char} (h : s.chars.head?=some c)
    (hb : isLineBreakBool c=true) : ∃ t, SBBreakOk s t := by
  obtain ⟨cs,col⟩ := s
  cases cs with
  | nil => simp at h
  | cons d rest =>
    simp at h; subst d
    have he : c='\n' ∨ c='\r' := by simpa [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] using hb
    rcases he with rfl|rfl
    · exact ⟨_,.lf _ _⟩
    · cases rest with
      | nil => exact ⟨_,.cr _ _ (by simp)⟩
      | cons a r =>
        by_cases h : a='\n'
        · subst a; exact ⟨_,.crLf _ _⟩
        · exact ⟨_,.cr _ _ (by simpa using h)⟩

lemma break_skip {s t : SurfPos} (h : SBBreakOk s t) : skipSep s=skipSep t :=
  sbbreak_skip h.toSBBreak

lemma marker_from_follow {w : SurfPos} (h : DocFollow w) (hne : w.chars≠[]) :
    w.col=0 ∧ DocMarkerAt w := by
  rcases h with h | ⟨hc,hf⟩
  · contradiction
  · obtain ⟨cs,col⟩ := w
    simp at hc; subst col
    cases hf with
    | directivesEnd r hr =>
      refine ⟨rfl,'-',r,Or.inl rfl,rfl,?_⟩
      cases r with
      | nil => simp
      | cons a r =>
        intro c he; simp at he; subst c
        exact (isBlank_iff _).2 hr
    | documentEnd r hr =>
      refine ⟨rfl,'.',r,Or.inr rfl,rfl,?_⟩
      cases r with
      | nil => simp
      | cons a r =>
        intro c he; simp at he; subst c
        exact (isBlank_iff _).2 hr

/-- At the first physical line that cannot be blank-folded, either the
owner floor is not cleared, a comment/EOF stops the scalar, or a document
marker stops it. The TAB-before-floor blank is kept as a separate result. -/
inductive LandingStop (n : Nat) : SurfPos → Prop where
  | under {l a w : SurfPos} {m : Nat} : SIndent m l a → a.chars.head?≠some ' ' →
      GStar SSWhite a w → w.chars.head?≠some ' ' → w.chars.head?≠some '\t' →
      (∀ c, w.chars.head?=some c → isLineBreakBool c=false) → m<n → LandingStop n l
  | noContent {l w : SurfPos} : SFlowLinePrefix n l w →
      w.chars.head?≠some ' ' → w.chars.head?≠some '\t' →
      (∀ c, w.chars.head?=some c → isLineBreakBool c=false) → NotDocMarker w →
      (w.chars.head?=some '#' ∨ PlainStopOk false false w.chars) → LandingStop n l
  | marker {l : SurfPos} : DocMarkerAt l → LandingStop n l
  | tab {l a w e : SurfPos} {m : Nat} : SIndent m l a → a.chars.head?=some '\t' →
      GStar SSWhite a w → SBBreakOk w e → m<n → LandingStop n l

lemma landing_classify {n : Nat} {l : SurfPos} (hz : l.col=0)
    (hf : DocFollow (skipSep l) ∨ (skipSep l).col<n) :
    LandingStop n l ∨ ∃ next, SLEmptyOk n l next ∧ skipSep l=skipSep next := by
  obtain ⟨cs,col⟩ := l
  simp at hz; subst col
  obtain ⟨m,a,ha,hamax,hacol,halen⟩ := split_spaces cs 0
  obtain ⟨w,hw,hwsp,hwtb⟩ := white_end (s:=a)
  have hwa : skipSep ⟨cs,0⟩=skipSep w :=
    (gstar_sswhite_skip (sindent_to_gstar_sswhite ha)).trans (gstar_sswhite_skip hw)
  by_cases hb : ∃ c, w.chars.head?=some c ∧ isLineBreakBool c=true
  · obtain ⟨c,hhead,hbr⟩ := hb
    obtain ⟨e,he⟩ := break_canonical hhead hbr
    by_cases hm : m<n
    · cases hw with
      | nil =>
        exact .inr ⟨e,.flowLt _ _ _ ⟨m,hm,ha⟩ he,hwa.trans (break_skip he)⟩
      | cons a u w h1 h2 =>
        cases h1 with
        | space => exact (hamax rfl).elim
        | tab => exact .inl (.tab ha rfl (.cons _ _ _ (.tab _ _) h2) he hm)
    · exact .inr ⟨e,.flow _ _ _ (.some _ _ (white_line_prefix ha hw (by omega))) he,
        hwa.trans (break_skip he)⟩
  · have hnb : ∀ c, w.chars.head?=some c → isLineBreakBool c=false := by
      intro c h
      cases he : isLineBreakBool c
      · rfl
      · exact (hb ⟨c,h,he⟩).elim
    by_cases hm : m<n
    · exact .inl (.under ha hamax hw hwsp hwtb hnb hm)
    · have hpre := white_line_prefix ha hw (by omega : n≤m)
      have hwcol := GStar_SSWhite_col hw
      have hW : n≤w.col := by omega
      obtain ⟨wcs,wcol⟩ := w
      cases wcs with
      | nil =>
        exact .inl (.noContent hpre hwsp hwtb hnb (by simp [NotDocMarker]) (.inr (by simp [PlainStopOk])))
      | cons d rest =>
        by_cases hh : d='#'
        · subst d
          exact .inl (.noContent hpre hwsp hwtb hnb (by simp [NotDocMarker]) (.inl rfl))
        · have hs : SepStop ⟨d::rest,wcol⟩ := by
            have hbr := hnb d rfl
            simp [SepStop,isLineBreakBool,isLineFeedBool,isCarriageReturnBool] at hbr ⊢
            exact ⟨⟨by simpa using hwsp,by simpa using hwtb⟩,hbr,hh⟩
          rw [hwa,skipSep_stop hs] at hf
          rcases hf with hf|hf
          · obtain ⟨hz,hmark⟩ := marker_from_follow hf (by simp)
            have hw0 : m=0 := by simp at hz hwcol; omega
            have hany : GStar SSWhite ⟨cs,0⟩ ⟨d::rest,wcol⟩ :=
              L4YAML.Proofs.Serialization.TraceOf.gstar_append (sindent_to_gstar_sswhite ha) hw
            have heq : (⟨cs,0⟩ : SurfPos)=⟨d::rest,wcol⟩ := by
              cases hany with
              | nil => rfl
              | cons _ mid _ h1 ht =>
                have hg := GStar_SSWhite_col ht
                cases h1 <;> simp at hz hg <;> omega
            exact .inl (.marker (heq.symm ▸ hmark))
          · exact (by omega : False).elim

lemma first_stop {n : Nat} (l : SurfPos) (hz : l.col=0)
    (hf : DocFollow (skipSep l) ∨ (skipSep l).col<n) :
    ∃ f, GStar (SLEmptyOk n) l f ∧ LandingStop n f := by
  generalize hh : l.chars.length = k
  induction k using Nat.strongRecOn generalizing l with
  | ind k ih =>
    rcases landing_classify hz hf with h|⟨next,h,he⟩
    · exact ⟨l,.nil _,h⟩
    · have hlen := h.length_lt
      have hcol : next.col=0 := by cases h <;> exact SBBreakOk.col_zero (by assumption)
      have hf' : DocFollow (skipSep next) ∨ (skipSep next).col<n := by rwa [←he]
      obtain ⟨f,hp,hend⟩ := ih next.chars.length (by omega) next hcol hf' rfl
      exact ⟨f,.cons _ _ _ h hp,hend⟩

lemma break_stop_from_follow {n : Nat} {s l : SurfPos}
    (hb : SBBreakOk s l) (hf : DocFollow (skipSep s) ∨ (skipSep s).col<n) :
    SourceBreakStop n s := by
  have hf' : DocFollow (skipSep l) ∨ (skipSep l).col<n := by rwa [←break_skip hb]
  obtain ⟨f,he,hs⟩ := first_stop l hb.col_zero hf'
  cases hs with
  | under hi hm hw hsp htab hnb hlt => exact .inl (.underIndent _ _ _ _ _ _ hb he hi hm hw hsp htab hnb hlt)
  | noContent hp hsp htab hnb hdoc hstop => exact .inl (.noContent _ _ _ _ hb he hp hsp htab hnb hdoc hstop)
  | marker hm => exact .inl (.docMarker _ _ _ hb he hm)
  | tab hi ht hw hbreak hlt => exact .inr (.mk hb he hi ht hw hbreak hlt)

abbrev SourcePlainEnd (n : Nat) (b : Bool) (w : SurfPos) :=
  PlainStopOk false b w.chars ∨ SourceBreakStop n w

lemma bcomment_plain_end {n : Nat} {w e : SurfPos} {b : Bool}
    (h : SBComment w e) (hf : DocFollow (skipSep w) ∨ (skipSep w).col<n) :
    SourcePlainEnd n b w := by
  cases h with
  | eof => exact .inl (by simp [PlainStopOk])
  | «break» _ _ hb =>
    have h : ∃ c, w.chars.head?=some c ∧ isLineBreakBool c=true := by
      cases hb <;> exact ⟨_,rfl,rfl⟩
    obtain ⟨c,hc,hb⟩ := h
    obtain ⟨l,hl⟩ := break_canonical hc hb
    exact .inr (break_stop_from_follow hl hf)

/-- The original node's actual trailing comments and owner follow are
sufficient to construct its decisive plain-scalar terminal observation. -/
lemma comments_plain_end {n : Nat} {r e : SurfPos}
    (hc : SSLComments r e) (hcol : 1≤r.col)
    (hf : DocFollow (skipSep e) ∨ (skipSep e).col<n) :
    ∃ (w : SurfPos) (b : Bool), GStar SSWhite r w ∧ SourcePlainEnd n b w ∧
      (b=true → w.chars.length<r.chars.length) := by
  have hfr : DocFollow (skipSep r) ∨ (skipSep r).col<n := by rwa [sslComments_skip hc]
  cases hc with
  | startOfLine => simp at hcol
  | withComment _ _ _ h _ =>
    cases h with
    | noSep _ hb => exact ⟨r,false,.nil _,bcomment_plain_end hb hfr,by simp⟩
    | withSep w _ _ hs hopt hb =>
      cases hs with
      | startOfLine => simp at hcol
      | whites _ _ hg =>
        cases hg with
        | mk mid _ h1 ht =>
          have hw : GStar SSWhite r w := .cons _ _ _ h1 ht
          have hfw : DocFollow (skipSep w) ∨ (skipSep w).col<n := by
            rwa [←gstar_sswhite_skip hw]
          have hlen : w.chars.length<r.chars.length := by
            have htail := GStar_SSWhite_length ht
            cases h1 <;> simp at htail ⊢ <;> omega
          cases hopt with
          | none => exact ⟨w,true,hw,bcomment_plain_end hb hfw,fun _ => hlen⟩
          | some _ hm =>
            cases hm
            exact ⟨_,true,hw,.inl (by simp [PlainStopOk]),fun _ => hlen⟩

/-- The native blank-line walk stops exactly at an original tab-under-floor
white line, even though skipping its whites would expose a line break. -/
lemma skip_blank_tab_stop {n : Nat} {b l a w e : SurfPos} {m : Nat}
    (hblank : GStar (SLEmptyOk n) b l) (hind : SIndent m l a)
    (htab : a.chars.head?=some '\t') (hw : GStar SSWhite a w) (hb : SBBreakOk w e)
    (hlt : m<n) (hl : l.col=0) :
    ∀ (sc : ScannerState) (cnt fuel ie : Nat),
      ScannerSurfCorr sc b → n=(max 0 (sc.currentIndent+1)).toNat →
      b.chars.length<fuel →
      ∃ sc₂ k, skipBlankLinesLoop sc cnt fuel ie=(cnt+k,sc₂) ∧
        ScannerSurfCorr sc₂ l ∧ Keeps sc sc₂ := by
  induction hblank with
  | nil l =>
    intro sc cnt fuel ie hc hf hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      have hma : a.chars.head?≠some ' ' := by rw [htab]; decide
      have hcs := (skipSpaces_accepts sc hind hc hma).1
      have hpk : (skipSpaces sc).peek?=some '\t' := by rw [peek_eq_head_of_corr hcs,htab]
      have hcf := sindent_col hind
      have hks : Keeps sc (skipSpaces sc) := keeps_skipSpacesLoop _ _
      have hcol : ((skipSpaces sc).col:Int)≤(skipSpaces sc).currentIndent := by
        rw [hks.currentIndent,←hcs.col_eq]
        omega
      have hgate : blankLineTabUnderFloor sc=true := by simp [blankLineTabUnderFloor,hpk,hcol]
      obtain ⟨c,rest,he,hbr⟩ := hb.head
      have hws := L4YAML.Proofs.Serialization.TraceOf.gstar_append (sindent_to_gstar_sswhite hind) hw
      have hsp : w.chars.head?≠some ' ' := by rw [he]; simp [lineBreak_ne_space hbr]
      have ht : w.chars.head?≠some '\t' := by rw [he]; simp [lineBreak_ne_tab hbr]
      obtain ⟨h1,_⟩ := skipWhitespace_accepts sc hws hc hsp ht
      have hpw : (skipWhitespace sc).peek?=some c := by rw [peek_eq_head_of_corr h1,he]; rfl
      exact ⟨sc,0,by simp [skipBlankLinesLoop,hpw,hbr,hgate],hc,Keeps.refl _⟩
  | cons b u l hstep _ ih =>
    intro sc cnt fuel ie hc hf hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      have hfloor : (n:Int)>sc.currentIndent := by omega
      obtain ⟨c,hpeek,hbr,hgate,hcorr,hkeep⟩ := blankLine_accepts sc hstep hc hfloor
      have hlen := hstep.length_lt
      obtain ⟨sc₂,k,hloop,hc₂,hk₂⟩ := ih hind hl _ (cnt+1) f ie hcorr
        (by rw [hkeep.currentIndent]; exact hf) (by omega)
      exact ⟨sc₂,k+1,by simp only [skipBlankLinesLoop,hpeek,hbr,hgate,Bool.false_eq_true,ite_false,ite_true,hloop]; congr 1; omega,hc₂,hkeep.trans hk₂⟩

lemma collect_block_tab_stop {n : Nat} {s : SurfPos} {sc : ScannerState}
    (hcorr : ScannerSurfCorr sc s) (ht : TabBlankStop n s)
    (hf : n=(max 0 (sc.currentIndent+1)).toNat) :
    ∀ fuel content spaces,
      collectPlainScalarLoop sc content spaces (fuel+1) false n sc.inputEnd=
        .ok {content,spaces,state:=sc,terminated:=true} := by
  intro fuel content spaces
  cases ht with
  | mk hb hblank hind htab hw hbr hlt =>
    have hz := GStar_SLEmptyOk_col hblank hb.col_zero
    obtain ⟨hc,hk⟩ := consumeNewline_accepts sc hb hcorr
    have hlen := fuel_of_corr hc
    obtain ⟨sc₂,k,hloop,hc₂,hk₂⟩ := skip_blank_tab_stop hblank hind htab hw hbr hlt hz
      (consumeNewline sc) 0 (sc.inputEnd-(consumeNewline sc).offset+1) sc.inputEnd hc
      (by rw [hk.currentIndent]; exact hf) (by rw [←hk.2.1]; omega)
    have hcs := (skipSpaces_accepts sc₂ hind hc₂ (by rw [htab]; decide)).1
    have hcol := sindent_col hind
    have hsmall : (skipSpaces sc₂).col<n := by rw [←hcs.col_eq]; omega
    have hstop : collectPlainScalar_handleBlockLineBreak sc content n sc.inputEnd=none := by
      simp [collectPlainScalar_handleBlockLineBreak,hloop,hsmall]
    obtain ⟨c,hpeek,hlb,hterm⟩ := break_peek_term hb hcorr false
    simp only [collectPlainScalarLoop,hpeek,hterm,hlb,ite_true,Bool.false_eq_true,ite_false,hstop]

end L4YAML.Tests.Guards.GrammarBlockPlainOwnerStop
