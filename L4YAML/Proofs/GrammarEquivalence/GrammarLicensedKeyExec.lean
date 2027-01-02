module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFloorInterior

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockKeyOrigin L4YAML.Tests.Guards.GrammarBlockKeyParkedStep
open L4YAML.Tests.Guards.GrammarLicensedKeyProgram
open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarFloorInterior L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.GrammarBlockPlainReplay
open L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
namespace L4YAML.Tests.Guards.GrammarLicensedKeyExec

/-- The initial key can save on a raised flag or actual crossed newline.
    Once saved its exact native origin lives through content and flow. -/
def FreshAt (s : ScannerState) (key : SurfPos) : Prop :=
  ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → ScannerSurfCorr p key →
    s.simpleKeyAllowed=true ∨ p.line≠s.line

inductive KeyMode (s : ScannerState) (key q : SurfPos) : Prop where
  | fresh : q=key → FreshAt s key → KeyMode s key q
  | held : HeldLine s key → KeyMode s key q

lemma mode_prepare {s p : ScannerState} {key q : SurfPos} {c : Char}
    (h : KeyMode s key q) (hdepth : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hl : LineSpan key q) : Active p key := by
  cases h with
  | fresh he hready =>
    subst q
    rcases hready p c hp hc with hflag|hline
    · exact fresh_block_origin hp hc (native_outside hdepth hp) hflag
    · exact new_line_origin hp hc (native_outside hdepth hp) hline
  | held hh => exact prepare_held_line hh hp hc hl

lemma mode_trivia {s : ScannerState} {key q r : SurfPos}
    (h : KeyMode s key q) (he : skipSep q=skipSep r)
    (hkey : skipSep key=key) (hr : skipSep r=r) : KeyMode s key r := by
  cases h with
  | fresh hq hready =>
    have h : r=key := by rw [←hr,←he,hq,hkey]
    exact .fresh h hready
  | held h => exact .held h

lemma ad_active {p : ScannerState} {key : SurfPos} (h : Active p key) : Active (adOf p) key :=
  origin_transport h (ad_input p) (congrArg SimpleKeyState.possible (ad_key p))
    (congrArg SimpleKeyState.pos (ad_key p))

lemma held_at_line {s : ScannerState} {key r : SurfPos} (h : Held s key)
    (hc : ScannerSurfCorr s r) (hl : LineSpan key r) : HeldLine s key :=
  ⟨h,reservation_line_of_oneLine h.1.line hc hl.suffix.length_le hl.keyLine⟩

/-- An actual source key property/alias/quote completes its current atom
    with the entire source-origin reservation retained. -/
lemma run_key_simple {i : String} {s t : ScannerState} {A : Warrant} {key q r : SurfPos}
    (path : ScanPrefix i s) (h : AtBoundary i s A q) (hm : KeyMode s key q)
    (hline : LineSpan key q) (hl : LineSpan q r) (ho : SimpleOrdinary q r)
    (hs : scanNextToken s=.ok (some t)) : AtBoundary i t A r ∧ HeldLine t key := by
  obtain ⟨p,c,hp,hcorr,hd,hct,hpipe,hfold⟩ := simple_ordinary_receipt path h ho hs
  have hactive := mode_prepare hm h.depth hp hcorr hline
  have hh := key_content (ad_active hactive) (ad_corr hcorr) hd hpipe hfold
  exact ⟨run_content_boundary path h hp hs hd hct,held_at_line hh hct (hline.trans hl)⟩

lemma run_key_plain_held {i : String} {s t : ScannerState} {A : Warrant} {key q r : SurfPos}
    (path : ScanPrefix i s) (h : AtBoundary i s A q) (hm : KeyMode s key q)
    (hline : LineSpan key q) (hg : SNsPlainOneLine .blockKey q r) (hk : KeyFollow r)
    (hfree : SForbiddenFree q r) (hs : scanNextToken s=.ok (some t)) :
    AtBoundary i t A r ∧ HeldLine t key := by
  obtain ⟨p,c,hp,hc,hh⟩ := productive_native_landing path h (.keyPlain hg hk) hs
  have hactive := mode_prepare hm h.depth hp hc hline
  obtain ⟨d,he,hd,hscan,hpipe,hfold⟩ := actual_plain_receipt h.depth hp hs hc (n:=0) (ctx:=.blockKey) hg hfree
  subst d
  have hh' := key_content (ad_active hactive) (ad_corr hc) hd hpipe hfold
  have hz : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp,h.depth]
  have hadz : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,hz]
  have hflow : (adOf p).inFlow=false := by simp [ScannerState.inFlow,hadz]
  obtain ⟨land,hw,hct⟩ := exact_plain_endpoint hflow (ad_corr hc) hfree (plain_one_strict hg) hscan (.key hg hk)
  have hl := (hline.trans (plain_one hg)).trans (star hw (fun _ _ => white))
  exact ⟨run_key_plain_atom path h hp hs hc hg hk hfree hscan,held_at_line hh' hct hl⟩

/-- A genuine original flow key parks the established block origin in
    slot zero of the actual native scanner's flow-key stack. -/
lemma enter_key_collection {i : String} {s t : ScannerState} {A : Warrant} {key q r : SurfPos}
    (path : ScanPrefix i s) (h : AtBoundary i s A q) (hm : KeyMode s key q)
    (hline : LineSpan key q) (ho : FlowOrdinary q r)
    (hs : scanNextToken s=.ok (some t)) :
    CollectionCut i t r ∧ NativeEnv i t A ∧ Parked t 0 key := by
  obtain ⟨p,c,hp,hc,hh⟩ := productive_native_landing path h (.ordinary ho.source) hs
  have hactive := ad_active (mode_prepare hm h.depth hp hc hline)
  have hchar : c='[' ∨ c='{' := ho.head_strict.1.imp
    (fun he => Option.some.inj (hh.symm.trans he)) (fun he => Option.some.inj (hh.symm.trans he))
  obtain ⟨_,_,_,hcase⟩ := actual_outer_open hp hs h.depth hchar
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hsize : (adOf p).simpleKeyStack.size=0 := by
    rw [ad_stack,preprocess_preserves_simpleKeyStack _ _ _ hp,hsync.2,←hsync.1,h.depth]
  obtain ⟨hcut,henv⟩ := enter_collection path h ho hs
  refine ⟨hcut,henv,?_⟩
  rcases hcase with ⟨_,rfl⟩|⟨_,rfl⟩
  · have hh := park_new_seq hactive; rwa [hsize] at hh
  · have hh := park_new_map hactive; rwa [hsize] at hh

/-- The same protected flow replay transports the complete parked key
    origin until the actual reserved outer close restores it. -/
lemma step_key_collection {i : String} {s t : ScannerState} {A : Warrant} {key b e r : SurfPos}
    (path : ScanPrefix i s) (h : CollectionCut i s r) (he : NativeEnv i s A) (hpark : Parked s 0 key)
    (hline : LineSpan key r) (hdoc : DocumentWindow i b e)
    (hinside : (skipSep (surf i s)).chars.length<b.chars.length)
    (hend : e.chars.length≤r.chars.length) (hs : scanNextToken s=.ok (some t)) :
    (AtBoundary i t A r ∧ HeldLine t key) ∨
      (CollectionCut i t r ∧ NativeEnv i t A ∧ Parked t 0 key) := by
  rcases step_collection path h he hdoc hinside hend hs with hb|⟨ht,ha⟩
  · have hheld := park_restore_outer path hs hpark (collection_depth path h) hb.depth
    have hcor := collection_close_corr path h hdoc hinside hend hs hb.depth
    exact .inl ⟨hb,held_at_line hheld hcor hline⟩
  · have hdepth := collection_depth (.step path hs) ht
    have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys (.step path hs)).1
    have hsize : 0<t.simpleKeyStack.size := by rw [hsync.2,←hsync.1]; exact hdepth
    exact .inr ⟨ht,ha,park_step path hpark hs hsize⟩

end L4YAML.Tests.Guards.GrammarLicensedKeyExec
