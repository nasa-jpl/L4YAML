module

public import L4YAML.Output.EventsIx
public meta import L4YAML.Output.EventsIx

@[expose] public section Blanket

/-! Regression pins for the C1 document-suffix event boundary (README,
    “Close the event-axis verification gap”). HWV9 and QT73 emit no
    document from a bare suffix. M7A3 emits two documents, not three.
    Pin both native public event entrypoints. -/
namespace DocumentSuffixEvents

open L4YAML L4YAML.Events

def eventAgrees (r : Except ScanError String) (expected : String) : Bool :=
  match r with
  | .ok actual => actual == expected
  | .error _ => false

def inM7A3 : String :=
  "Bare\ndocument\n...\n# No document\n...\n|\n%!PS-Adobe-2.0 # Not the first line\n"

def outM7A3 : String :=
  "+STR\n+DOC\n=VAL :Bare document\n-DOC ...\n+DOC\n=VAL |%!PS-Adobe-2.0 # Not the first line\\n\n-DOC\n-STR\n"

lemma hwv9_legacy : eventAgrees (streamToEvents "...\n") "+STR\n-STR\n" := by native_decide
lemma hwv9_indexed : eventAgrees (streamToEventsIx "...\n") "+STR\n-STR\n" := by native_decide
lemma qt73_legacy : eventAgrees (streamToEvents "# comment\n...\n") "+STR\n-STR\n" := by native_decide
lemma qt73_indexed : eventAgrees (streamToEventsIx "# comment\n...\n") "+STR\n-STR\n" := by native_decide
lemma m7a3_legacy : eventAgrees (streamToEvents inM7A3) outM7A3 := by native_decide
lemma m7a3_indexed : eventAgrees (streamToEventsIx inM7A3) outM7A3 := by native_decide

end DocumentSuffixEvents

end Blanket
