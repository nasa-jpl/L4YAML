module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockOwnerPlan
public import L4YAML.Proofs.Scanner.ColFloor
public import L4YAML.Proofs.Scanner.IndentStackCover

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Proofs.CloseStaleExplicitKey
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.IndentStackCover L4YAML.Proofs.ColFloor
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarBlockOwnerNative

def NativeFloor (s : ScannerState) : Nat := (max 0 (s.currentIndent+1)).toNat

lemma native_floor_eq {s : ScannerState} {k : Nat} (h : s.currentIndent=(k:Int)) :
    NativeFloor s=k+1 := by
  unfold NativeFloor
  rw [h]
  omega

lemma adOf_preserves_indent (s : ScannerState) :
    (adOf s).currentIndent=s.currentIndent := by unfold adOf; split <;> rfl
lemma adOf_preserves_col (s : ScannerState) : (adOf s).col=s.col := by
  unfold adOf; split <;> rfl
lemma adOf_preserves_key (s : ScannerState) : (adOf s).simpleKey=s.simpleKey := by
  unfold adOf; split <;> rfl

lemma prepared_floor {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hf : p.inFlow=false) : (adOf p).currentIndent≤((adOf p).col:Int) := by
  have b := bundle_of_prefix path
  have hnf : s.inFlow=false := by
    unfold ScannerState.inFlow at *
    rwa [preprocess_preserves_flowLevel _ _ _ hp] at hf
  have hn := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false hnf hp
  have hcf := preprocess_colfloor hp b.cf b.base
  rw [adOf_preserves_indent,adOf_preserves_col]
  exact hcf.floor hn

/-- At a successful native sequence entry, the actual scanner floor is the
source dash's column plus one, including an indentless sequence whose
mapping top is retained. -/
lemma sequence_native_floor {i : String} {s p t : ScannerState} {q : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'-')))
    (hc : ScannerSurfCorr p q) (hf : p.inFlow=false)
    (hd : scanBlockEntry (adOf p)=.ok t) :
    NativeFloor t=(Owner.sequence q).floor := by
  have hf' : (adOf p).inFlow=false := by unfold adOf; split <;> exact hf
  have hlo := scanBlockEntry_col_le_currentIndent hf' hd
  have hhi := scanBlockEntry_top_le hf' hd (prepared_floor path hp hf)
  have he : t.currentIndent=((adOf p).col:Int) := by omega
  rw [adOf_preserves_col,←hc.col_eq] at he
  exact native_floor_eq he

/-- Native explicit-key producer pays the same exact source floor. -/
lemma question_native_floor {i : String} {s p t : ScannerState} {q : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'?')))
    (hc : ScannerSurfCorr p q) (hf : p.inFlow=false)
    (hd : scanKey (adOf p)=.ok t) :
    NativeFloor t=(Owner.explicitKey q).floor := by
  have hf' : (adOf p).inFlow=false := by unfold adOf; split <;> exact hf
  have hlo := scanKey_col_le_currentIndent hf' hd
  have hhi := scanKey_top_le hf' hd (prepared_floor path hp hf)
  have he : t.currentIndent=((adOf p).col:Int) := by omega
  rw [adOf_preserves_col,←hc.col_eq] at he
  exact native_floor_eq he


/-- After resolving an implicit key the indentation is the source KEY
column, not the colon's column. The proof consumes the live original key
position, which is the sole remaining historical native receipt here. -/
lemma implicit_colon_native_floor {i : String} {s p t : ScannerState} {key q : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hf : p.inFlow=false)
    (hpos : p.simpleKey.possible=true) (hline : p.simpleKey.pos.line=p.line)
    (hbehind : p.simpleKey.pos.offset≠p.offset) (hkey : p.simpleKey.pos.col=key.col)
    (hd : scanValue (adOf p)=.ok t) :
    NativeFloor t=(Owner.implicitValue key q).floor := by
  have b := bundle_of_prefix path
  have hk := (preprocess_LiveKeyTop hp b.lkt b.cf).1 hpos hline
  have hlo : p.currentIndent≤(p.simpleKey.pos.col:Int) := by
    rcases hk with h | h
    · exact (hbehind (by rw [h]; rfl)).elim
    · exact h.1
  have hf' : (adOf p).inFlow=false := by unfold adOf; split <;> exact hf
  have hpos' : (adOf p).simpleKey.possible=true := by rwa [adOf_preserves_key]
  have hline' : (adOf p).simpleKey.pos.line=(adOf p).line := by
    unfold adOf; split <;> exact hline
  have hbehind' : (adOf p).simpleKey.pos.offset≠(adOf p).offset := by
    unfold adOf; split <;> exact hbehind
  have hlo' : (adOf p).currentIndent≤((adOf p).simpleKey.pos.col:Int) := by
    rwa [adOf_preserves_indent,adOf_preserves_key]
  have hhi := scanValue_top_le_key hd hpos' hf' hlo'
  have hh := scanValue_key_col_le (k:=(adOf p).simpleKey.pos.col) hf' hpos' hline' hbehind' (by omega) hd
  have he : t.currentIndent=((adOf p).simpleKey.pos.col:Int) := by omega
  rw [adOf_preserves_key,hkey] at he
  exact native_floor_eq he

/-- Preprocessing cannot pop the owner if the next real source landing is
at or to the right of its column. Save/clear bookkeeping does not alter it. -/
lemma preprocess_keeps_owner {s p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hcol : s.currentIndent≤(p.col:Int)) : p.currentIndent=s.currentIndent := by
  obtain ⟨u,k,hskip,hp',hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
  have hind := skipToContent_preserves_indents s k hskip
  have hc : k.currentIndent=s.currentIndent := by unfold ScannerState.currentIndent; rw [hind]
  have hpcol : p.col=u.col := by rw [hp',closeStaleExplicitKey_col,saveSimpleKey_col]
  have hpi : p.indents=u.indents := by
    rw [hp',closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents]
  rcases hu with rfl | rfl
  · unfold ScannerState.currentIndent; rw [hpi,hind]
  · have hku : k.col=p.col := by rw [hpcol]; exact (L4YAML.Proofs.PreprocessIndentStable.unwindIndents_col k k.col).symm
    have hle : k.currentIndent≤(k.col:Int) := by rw [hc,hku]; exact hcol
    have hid := unwindIndents_id_of_le hle
    apply currentIndent_of_indents_eq
    rw [hpi]
    change (unwindIndents k k.col).indents = s.indents
    rw [hid,hind]

lemma property_keeps_owner {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hcol : s.currentIndent≤(p.col:Int)) (hc : c='&' ∨ c='!')
    (hd : scanNextToken_dispatchContent (adOf p) c=.ok t) :
    NativeFloor t=NativeFloor s := by
  have hi := dispatchContent_props_indents hc hd
  have hc' : t.currentIndent=(adOf p).currentIndent :=
    currentIndent_of_indents_eq hi
  unfold NativeFloor
  rw [hc',adOf_preserves_indent,preprocess_keeps_owner hp hcol]

end L4YAML.Tests.Guards.GrammarBlockOwnerNative
