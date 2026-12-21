import Tests.AdversarialInstantiation

/- This guard needs the bodies of the scanner definitions for kernel reduction.
   Keep it beside the other body-reading guards. -/
namespace Tests.AdversarialInstantiation.P287
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.IndentStackCover L4YAML.Proofs.Serialization.TraceOf

/-- All 49 self-saves in the accepted corpus, on 48 distinct inputs.
Check the selection separately so a changed corpus cannot silently lose a case. -/
def inputs : List String :=
  [": a", "? a\n: b", "...\n: a", "...\n:"] ++
  ["a\n...\n: b\n...\nc", "---\n: a", "a: b\n: c", "a\n...\n:"] ++
  ["--- a\n---\n: b", ": ", ":", "- ? a\n  : b"] ++
  ["- : a", "\uFEFF: a", "# c\n: a", "\n\n: a"] ++
  ["   : a", "? [a]\n: b", "\uFEFF...\n: a", "# c\n...\n: a"] ++
  ["...\n\n\n: a", "...\n...\n: a", "... # c\n: a", "?\n: "] ++
  ["...\n: ", "a: b\n...\n: d", "? a\n...\n: b", "? - a\n: b"] ++
  ["? !t a\n: !t b", "? a # c\n: b # d", ": b", "? \n: "] ++
  ["? a\n: b\n: c", "- :", "- a\n- : b", "a:\n  b: c\n: d"] ++
  ["a:\n  ? b\n: c", "a:\n  b\n: c", "[a]: b\n: c", "a:\n  - b\n: c"] ++
  ["? - a\n  - b\n: c", "? a: b\n: c", "? |\n  *x\n: b", "? &x a\n: *x"] ++
  ["? &a\n: *a", "? [a]\n: {b: c}", "? \"a\"\n: 'b'", "? a\n b\n: c"]

#guard ((P113.allRows ++ P118.extraRows ++ P135.extraRows).filter fun r =>
  (P259.selfs [r]).1 != 0) == inputs
#guard inputs.length == 48 && (P259.selfs inputs).1 == 49

/- Check the whole scan, including steps before and after each self-save.
Reduce one scan per kernel proof to bound reduction work. -/
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 32000 in
lemma self_saved_walks : inputs.all clearB = true := by
  simp only [inputs, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

lemma gap_of_mem {input : String} (mem : input ∈ inputs) :
    FramesColonGap (ScanPrefix input) (KeyOpenPath input) input :=
  gap_of_walk (n := (input.utf8ByteSize + 1) * 4) (List.all_eq_true.mp self_saved_walks input mem)

lemma trace_of_mem {input : String} (mem : input ∈ inputs)
    (tokens : Array (Positioned YamlToken)) (hs : scan input = .ok tokens) :
    TraceOf input (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents tokens) :=
  trace_of_walk (n := (input.utf8ByteSize + 1) * 4) (List.all_eq_true.mp self_saved_walks input mem) tokens hs

end Tests.AdversarialInstantiation.P287
