module
public import L4YAML.Proofs.GrammarEquivalence.StreamAdjacent

@[expose] public section
open L4YAML.Tests.Guards.StreamAdjacent (Before before_trivia)
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant add)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedKeyProgram L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarBlockKeySource L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarFloorInterior L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor L4YAML.Tests.Guards.GrammarEntryMeasure
open L4YAML.Tests.Guards.GrammarBlockCustody (Segment)
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Tests.Guards.StreamMarker
namespace L4YAML.Tests.Guards.GrammarRoute

def KeyLine (s : ScannerState) (q : SurfPos) :=
  ∀ p, scanNextToken_preprocess s=.ok (some (p,':')) → ScannerSurfCorr p q → p.simpleKey.pos.line=p.line

lemma key_line {s : ScannerState} {key q : SurfPos} (hm : KeyMode s key q) (hz : s.flowLevel=0)
    (hl : LineSpan key q) : KeyLine s q := by
  intro p hp hc
  exact reservation_line_of_oneLine (mode_prepare hm hz hp hc hl).line hc hl.suffix.length_le hl.keyLine

def Place (s : ScannerState) (b q r : SurfPos) := (Within b q ∧ KeyLine s q ∧ Before s q) ∨ Ordinary q r ∨ ((∃ n, SNsPlainMultiLine n .flowOut q r) ∧ Before s q) ∨ q.chars.head?≠some ':'

lemma transport {b q r : SurfPos} (h : Within b q) (he : q.col+q.chars.length=r.col+r.chars.length) : Within b r := by
  unfold Within at *; rwa [←he]

lemma lit_place {b q r : SurfPos} {c : Char} (h : Within b q) (hl : GLit c q r) : Within b r := by
  apply transport h
  cases hl; simp; omega



/-- Every native prefix has an original producer, even if the next step fails. -/
inductive Outside (i : String) (s : ScannerState) : Prop where
  | done : (skipSep (surf i s)).chars=[] → Outside i s
  | directive {q r} : skipSep q=skipSep (surf i s) → SLDirective q r → s.allowDirectives=true → q.col=0 → Outside i s
  | start {q r} : skipSep q=skipSep (surf i s) → SCDirectivesEnd q r → Outside i s
  | finish {q r} : skipSep q=skipSep (surf i s) → SCDocumentEnd q r → Outside i s
  | source {A B q r b e} : DocumentWindow i b e → InBody i s b → e.chars.length≤r.chars.length →
      AtBoundary i s A q → Productive A B q r → Place s b q r → Outside i s

def Inside (i : String) (s : ScannerState) :=
  ∃ b e r, DocumentWindow i b e ∧ (skipSep (surf i s)).chars.length<b.chars.length ∧
    e.chars.length≤r.chars.length ∧ CollectionCut i s r

open L4YAML.Proofs.ScannerCoupling (CommentOk)
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe
open L4YAML.Tests.Guards.GrammarAcceptancePlan

def Gate (s : ScannerState) := s.peek?=some '#' → CommentOk s
def Clean (s : ScannerState) (q : SurfPos) :=
  s.peek?=some '#' → ¬CommentOk s → q.chars.head?=some '#' ∧ q.col≠0

lemma Gate.clean {s : ScannerState} (h : Gate s) (q : SurfPos) : Clean s q :=
  fun hp hn => (hn (h hp)).elim

lemma clean_corr {s : ScannerState} {q : SurfPos} (hc : ScannerSurfCorr s q) : Clean s q := by
  intro hp hn
  exact ⟨(peek_eq_head_of_corr hc).symm.trans hp,fun h => hn (.inl (hc.col_eq.symm.trans h))⟩

lemma Clean.step {s : ScannerState} {q r : SurfPos} (h : Clean s q) (hs : q=r ∨ SepHead q) : Clean s r := by
  rcases hs with rfl|hs
  · exact h
  intro hp hn
  obtain ⟨he,hc⟩ := h hp hn
  unfold SepHead at hs
  cases ht : q.chars <;> rw [ht] at hs he <;> simp_all

lemma Clean.gate {s : ScannerState} {q : SurfPos} (h : Clean s q) (hs : SepStop q) : Gate s := by
  intro hp
  apply Classical.byContradiction
  intro hn
  obtain ⟨he,_⟩ := h hp hn
  unfold SepStop at hs
  cases ht : q.chars <;> rw [ht] at hs he <;> simp_all

lemma indShape {q r : SurfPos} {n : Nat} (h : SIndent n q r) : q=r ∨ SepHead q := by
  cases h <;> simp [SepHead]

lemma key_gate {s : ScannerState} {q r f : SurfPos} (h : Clean s q) (hk : KeyProgram q r)
    (hl : GLit ':' r f) : Gate s := by
  induction hk with
  | nil => exact h.gate (lit_sepStop hl (by decide))
  | cons _ _ _ hh _ ih =>
    cases hh with
    | trivia _ hs _ => exact ih (h.step hs) hl
    | ordinary ho _ _ => exact h.gate (ordinary_sepStop ho)
    | plain hg _ => exact h.gate (plain_one_sepStop hg)

lemma clean_colon {p t : ScannerState} {q r : SurfPos} (hc : ScannerSurfCorr p q)
    (hl : GLit ':' q r) (hd : scanValue (adOf p)=.ok t) : Clean t r := by
  have hc' := ad_corr hc
  have hpk : (adOf p).peek?=some ':' := by rw [peek_eq_head_of_corr hc']; cases hl; rfl
  obtain ⟨_,hl',hr⟩ := L4YAML.Proofs.StructureProduction.scanValue_prod _ _ hc' hpk _ hd
  rw [←glit_det hl' hl]; exact clean_corr hr

lemma clean_white {i : String} {s p t : ScannerState} {c : Char} {q r a : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q) (hg : r.chars <:+ q.chars)
    (ht : ScannerSurfCorr t a) (hw : GStar SSWhite r a) : Clean t r := by
  by_cases he : r=a
  · subst a; exact clean_corr ht
  obtain ⟨pre,hpre,_⟩ := hc.input_prefix
  have hi := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
  rw [hi] at hpre
  intro _ hn
  apply False.elim; apply hn
  apply GrammarBorrowedWhite.borrowed_comment_ok ht _ hw he
  rw [prefix_input (.step path hs)]
  exact hg.trans ⟨pre,hpre.symm⟩

/-- Walk the actual finite segment toward a putative unclassified state. -/
structure Route (i : String) (s z : ScannerState) : Prop where
  path : ScanPrefix i s
  rest : Segment s z
  stop : ¬Inside i z
  bad : z.flowLevel=0 → Outside i z → Gate z → False

lemma Route.next {i : String} {s z : ScannerState} (h : Route i s z) (hz : s.flowLevel=0) (ho : Outside i s) (gate : Gate s) :
    ∃ t, scanNextToken s=.ok (some t) ∧ Route i t z := by
  obtain ⟨path,rest,stop,bad⟩ := h
  cases rest with
  | nil => exact (bad hz ho gate).elim
  | cons hs hr => exact ⟨_,hs,.step path hs,hr,stop,bad⟩

inductive Mode where
  | ready | entry | armed | start

def Needs (m : Mode) (b : SurfPos) (i : String) (s : ScannerState) (q : SurfPos) := match m with
  | .start => Ready i s q ∧ Before s q
  | .ready => Ready i s q
  | .entry => Entry i s q ∧ Within b q
  | .armed => s.simpleKeyAllowed=true ∧ Within b q

def Arrive (i : String) (z : ScannerState) (b : SurfPos) (A : Warrant) (r : SurfPos) (m : Mode) :=
  ∃ u, Route i u z ∧ InBody i u b ∧ AtBoundary i u A r ∧ Clean u r ∧ Needs m b i u r

structure Run (A B : Warrant) (q r : SurfPos) (x y : Mode) : Prop where
  sub : r.chars <:+ q.chars
  go : ∀ {i s z b e}, Route i s z → DocumentWindow i b e → InBody i s b →
    AtBoundary i s A q → Clean s q → Base b → q.chars.length≤b.chars.length → Needs x b i s q → e.chars.length≤r.chars.length → Arrive i z b B r y

abbrev LocalPlan (A : Warrant) (q r : SurfPos) := Run A A q r .ready .ready

lemma join {A B C : Warrant} {q r f : SurfPos} {x y w : Mode}
    (h : Run A B q r x y) (h' : Run B C r f y w) : Run A C q f x w := by
  refine ⟨h'.sub.trans h.sub,?_⟩
  intro i s z b e route doc pos hb gate base sub hm hend
  obtain ⟨_,rt,pt,ht,gt,mt⟩ := h.go route doc pos hb gate base sub hm (Nat.le_trans hend h'.sub.length_le)
  exact h'.go rt doc pt ht gt base (Nat.le_trans h.sub.length_le sub) mt hend

lemma use_producer {A : Warrant} {o : Owner} {q r f : SurfPos} {x : Mode}
    (hp : Run A (add A o) q r x .armed) (hk : Run (add A o) (add A o) r f .armed .ready) :
    Run A A q f x .ready := by
  have h := join hp hk
  refine ⟨h.sub,?_⟩
  intro i s z b e route doc pos hb gate base sub hm hend
  obtain ⟨_,rt,pt,ht,gt,mt⟩ := h.go route doc pos hb gate base sub hm hend
  exact ⟨_,rt,pt,ht.release (fun _ h => .inl h),gt,mt⟩

lemma armed {A : Warrant} {q r : SurfPos} (h : LocalPlan A q r) : Run A A q r .armed .ready :=
  ⟨h.sub,fun route doc pos hb gate base sub hm => h.go route doc pos hb gate base sub (.inl hm.1)⟩


lemma Run.nil {A : Warrant} {q : SurfPos} : LocalPlan A q q :=
  ⟨List.suffix_refl _,fun route _ pos hb gate _ _ hm _ => ⟨_,route,pos,hb,gate,hm⟩⟩

lemma Run.trivia {A : Warrant} {q r : SurfPos} (hs : r.chars <:+ q.chars)
    (he : skipSep q=skipSep r) (shape : q=r ∨ SepHead q) : LocalPlan A q r :=
  ⟨hs,fun route _ pos hb gate _ _ hm _ => ⟨_,route,pos,hb.trivia he,gate.step shape,Ready.suffix hm hs⟩⟩

lemma lineIndent {A : Warrant} {n : Nat} {q r : SurfPos} (hi : SIndent n q r)
    (hl : AtLine q) : Run A A q r .ready .entry := by
  refine ⟨sIndent_suffix hi,?_⟩
  intro i s z b e route doc pos hb gate base sub hm hend
  by_cases hn : r.chars=[]
  · obtain ⟨_,hs,_⟩ := route.next hb.depth (.done (by rw [←hb.aligned,sindent_skip hi]; simp [skipSep,skip,hn])) ((gate.step (indShape hi)).gate (by simp [SepStop,hn]))
    exact (exhausted_no_success route.path (by rw [←hb.aligned,sindent_skip hi]; simp [skipSep,skip,hn]) hs).elim
  refine ⟨_,route,pos,hb.trivia (sindent_skip hi),gate.step (indShape hi),line_entry hm hl hi hn,?_⟩
  rcases hl with h|h
  · unfold Within
    rw [sindent_col hi,h,Nat.zero_add,←sindent_length hi]
    exact (Nat.lt_or_eq_of_le sub).imp_right (fun hh => ⟨hh,base⟩)
  · have := (sIndent_suffix hi).length_le; simp [h] at this; contradiction

lemma compactIndent {A : Warrant} {n : Nat} {q r : SurfPos} (hi : SIndent n q r) :
    Run A A q r .armed .entry :=
  ⟨sIndent_suffix hi,fun route _ pos hb gate _ _ hm _ => ⟨_,route,pos,hb.trivia (sindent_skip hi),gate.step (indShape hi),.inl hm.1,transport hm.2 (by rw [sindent_col hi,sindent_length hi]; omega)⟩⟩

inductive PairCut (i : String) (s : ScannerState) (A : Warrant) (key colon : SurfPos) : Prop where
  | keyAt {q} : AtBoundary i s A q → Gate s → Before s q → KeyMode s key q → LineSpan key q → KeyProgram q colon → PairCut i s A key colon
  | flowAt {r} : CollectionCut i s r → NativeEnv i s A → Parked s 0 key → LineSpan key r →
      KeyFollow r → KeyProgram r colon → PairCut i s A key colon

lemma step_pair {i : String} {s t : ScannerState} {b e : SurfPos} {A : Warrant}
    {key q colon after : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (hk : TImplicitKey key colon ev) (hc : colonAt colon=true) (hl : GLit ':' colon after)
    (hb : AtBoundary i s A q) (hm : KeyMode s key q) (hline : LineSpan key q)
    (hprog : KeyProgram q colon) (htaille : e.chars.length≤after.chars.length)
    (hs : scanNextToken s=.ok (some t)) : (AtBoundary i t (add A (.implicitValue key colon)) after ∧ Clean t after ∧ t.simpleKeyAllowed=true) ∨ PairCut i t A key colon := by
  have hkey := key_start_stop hk
  have hcolstop := skipSep_stop (lit_sepStop hl (by decide))
  have hclen := (glit_suffix hl).length_le
  rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
  · have hmode := mode_trivia hm (boundary_same_skip hb hbc) hkey hcolstop
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hbc hl hc hs
    have hact := mode_prepare hmode hbc.depth hp hcorr hlin
    exact .inl ⟨run_original_implicit_colon path hbc hp hs hcorr hl hd hact hk,clean_colon hcorr hl hd,scanValue_simpleKeyAllowed hd⟩
  · have haStop := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
    have hmode := mode_trivia hm (boundary_same_skip hb hba) hkey haStop
    have hrl := Nat.le_trans (Nat.le_trans htaille hclen) (key_suffix hrest).length_le
    cases hprod with
    | ordinary ho hsp last =>
      rcases ordinary_cases ho with ho|ho
      · obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp ho hs
        obtain ⟨_,_,_,_,_,ht,_,_⟩ := simple_ordinary_receipt path hba ho hs
        have pre : Before t r := last.elim (StreamAdjacent.property_step path hba ho.source hs) (fun h => StreamAdjacent.follow h ha.depth)
        exact .inr (.keyAt ha (key_gate (clean_corr ht) hrest hl) pre (.held hh) (hlin.trans hsp) hrest)
      · obtain ⟨hcut,henv,hpark⟩ := enter_key_collection path hba hmode hlin ho hs
        have hf : KeyFollow r := by
          rcases last with h|h
          · have he := ho.head_strict.1
            unfold Property at h; rcases he with he|he <;> simp [he] at h
          · exact h
        exact .inr (.flowAt hcut henv hpark (hlin.trans hsp) hf hrest)
    | plain hg hf =>
      obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hba (.keyPlain hg hf) hs
      have hqa : a=skipSep (surf i s) := haStop.symm.trans hba.aligned
      have hfree := body_free path hdoc hpos hp hcorr hqa (plain_one_strict hg) hrl
      obtain ⟨ha,hh⟩ := run_key_plain_held path hba hmode hlin hg hf hfree hs
      have hscan := actual_plain_scan hba.depth hp hs hcorr (n:=0) (ctx:=.blockKey) hg hfree
      have hflow := ad_noflow (native_outside hba.depth hp)
      obtain ⟨land,hw,hct⟩ := GrammarBlockPlainReplay.exact_plain_endpoint hflow (ad_corr hcorr) hfree (plain_one_strict hg) hscan (.key hg hf)
      have hg' := clean_white path hp hs hcorr (snsPlainOneLine_suffix hg) hct hw
      exact .inr (.keyAt ha (key_gate hg' hrest hl) (StreamAdjacent.follow hf ha.depth) (.held hh) (hlin.trans (plain_one hg)) hrest)

lemma finish_pair {i : String} {s z : ScannerState} {A : Warrant} {key colon after b e : SurfPos} {ev : List Event}
    (route : Route i s z) (doc : DocumentWindow i b e) (pos : InBody i s b)
    (hk : TImplicitKey key colon ev) (hc : colonAt colon=true) (hl : GLit ':' colon after)
    (hw : Within b key) (hend : e.chars.length≤after.chars.length) (h : PairCut i s A key colon)
    (hi : s.inFlow=true → (skipSep (surf i s)).chars.length<b.chars.length) :
    Arrive i z b (add A (.implicitValue key colon)) after .armed := by
  obtain ⟨path,rest,stop,bad⟩ := route
  induction rest with
  | nil =>
    cases h with
    | keyAt hb gate pre mode hl' hp =>
      apply False.elim
      refine bad hb.depth ?_ gate
      rcases key_next hp hb hl' with ⟨hbc,hline⟩|⟨_,_,ha,hspan,hp,ht⟩
      · have hmode := mode_trivia mode (boundary_same_skip hb hbc) (key_start_stop hk) (skipSep_stop (lit_sepStop hl (by decide)))
        exact .source doc pos hend hbc (.explicitColon hl hc) (.inl ⟨transport hw (span_total hline),key_line hmode hb.depth hline,before_trivia pre (boundary_same_skip hb hbc)⟩)
      · have hmode := mode_trivia mode (boundary_same_skip hb ha) (key_start_stop hk) (skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hp)))
        exact .source doc pos (Nat.le_trans (Nat.le_trans hend (glit_suffix hl).length_le)
          (key_suffix ht).length_le) ha (KeyProductive.source hp) (.inl ⟨transport hw (span_total hspan),key_line hmode hb.depth hspan,before_trivia pre (boundary_same_skip hb ha)⟩)
    | flowAt h _ _ _ _ hp =>
      have hf : _ := collection_depth path h
      exact (stop ⟨_,_,_,doc,hi (by simp [ScannerState.inFlow]; omega),
        Nat.le_trans (Nat.le_trans hend (glit_suffix hl).length_le) (key_suffix hp).length_le,h⟩).elim
  | @cons s u z hs hr ih =>
    have ht := advance_body_inside path pos hs
    refine Or.elim (a:=AtBoundary i u (add A (.implicitValue key colon)) after ∧ Clean u after ∧ u.simpleKeyAllowed=true) (b:=PairCut i u A key colon) ?_ ?_ ?_
    · cases h with
      | keyAt hb _ _ hm hline hp => exact step_pair path doc pos hk hc hl hb hm hline hp hend hs
      | flowAt h he hpark hline hfoll hp =>
        have hf : s.inFlow=true := by have := collection_depth path h; simp [ScannerState.inFlow]; omega
        have hlen := Nat.le_trans (Nat.le_trans hend (glit_suffix hl).length_le) (key_suffix hp).length_le
        right
        rcases step_key_collection path h he hpark hline doc (hi hf) hlen hs with ⟨hb,hh⟩|⟨h',he',hp'⟩
        · have hcorr := collection_close_corr path h doc (hi hf) hlen hs hb.depth
          exact .keyAt hb (key_gate (clean_corr hcorr) hp hl) (StreamAdjacent.follow hfoll hb.depth) (.held hh) hline hp
        · exact .flowAt h' he' hp' hline hfoll hp
    · exact fun ⟨hb,hg,ha⟩ => ⟨_,⟨.step path hs,hr,stop,bad⟩,.inr ht,hb,hg,ha,lit_place (transport hw (span_total (implicit_key_line hk))) hl⟩
    · exact fun h' => ih (.inr ht) h' (fun _ => ht) (.step path hs) stop bad

lemma Run.implicitPair {A : Warrant} {key colon after : SurfPos} {ev : List Event}
    (hk : TImplicitKey key colon ev) (hc : colonAt colon=true) (hl : GLit ':' colon after) :
    Run A (add A (.implicitValue key colon)) key after .entry .armed := by
  refine ⟨(glit_suffix hl).trans (tImplicitKey_suffix hk),?_⟩
  intro i s z b e route doc pos hb gate base sub hm hend
  have hh : key.chars.head?≠some '#' := by
    obtain ⟨c,cs,col,rfl,_,hh⟩ := (key_head hk).mono (fun _ _ => flowP_ns)
    simpa using hh
  have hf := Entry.fresh hm.1 route.path ((key_start_stop hk).symm.trans hb.aligned) hh
  exact finish_pair route doc pos hk hc hl hm.2 hend
    (.keyAt hb (fun hp => Classical.byContradiction (fun hn => hh (gate hp hn).1)) (StreamAdjacent.fresh hf hb.depth (key_start_stop hk)) (.fresh rfl hf) (.refl _) (original_key_program hk hc))
    (by simp [ScannerState.inFlow,hb.depth])

end L4YAML.Tests.Guards.GrammarRoute
