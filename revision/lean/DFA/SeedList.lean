import DFA.Signatures

/-!
# A bounded list of generators

The model comparison tries an image for each of eleven labels.
The bound is proved for the models on which it is used.
-/
namespace DFA.Revision

def Seeds (T : Type) [Group T] := ∃ z : Fin 11 → T, Stream.Full z

end DFA.Revision
