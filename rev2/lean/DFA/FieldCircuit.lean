import DFA.FirstTrial

/-!
# Field operations and balanced summation

A field operation is a fixed binary table. The balanced sum
accounts explicitly for the logarithm of the number of summands.
-/
namespace DFA.Revision.Circuit
noncomputable section
open Classical Function Selector Finset MatrixGroup

def bits (X : Type) [Fintype X] := gain (Fintype.card X)
lemma bits_pos (X : Type) [Fintype X] : 1≤bits X := gain_pos _
lemma bits_cap (X : Type) [Fintype X] : Fintype.card X≤2^bits X := field_size _

def pace (I F : Type) [Fintype I] [Fintype F] := (bits I+1)*(bits F+3)

lemma cost_field (I F : Type) [Fintype I] [Fintype F] : bits F+3≤pace I F :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

lemma cost_index (I F : Type) [Fintype I] [Fintype F] : bits I+1≤pace I F :=
  Nat.le_mul_of_pos_right _ (by omega : 0<bits F+3)

lemma pace_pos (I F : Type) [Fintype I] [Fintype F] : 4≤pace I F :=
  le_trans (by have := bits_pos F; omega) (cost_field I F)

variable {F I Y Z : Type} [Field F] [Fintype F] {A : Input Y} {d e n : ℕ}
    {f g : Y → F} {v w : Y → I → F}

omit [Field F] in
lemma Seen.binary (I : Type) [Fintype I] (h : Seen A d f) (k : Seen A d g) (a : F → F → Z) :
    Seen A (d+pace I F) (fun y => a (f y) (g y)) :=
  (h.two k (bits_cap F) a).more (by have := cost_field I F; omega)

lemma Seen.sum_on {u : I → Y → F} (pos : 1≤d) (s : Finset I) (size : s.card≤2^n)
    (h : ∀ i∈s, Seen A d (u i)) :
    Seen A (d+n*(bits F+3)) (fun y => ∑ i∈s, u i y) := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero] at size
    rw [zero_mul,Nat.add_zero]
    by_cases live : s.Nonempty
    · obtain ⟨i,hi⟩ := live
      apply (h i hi).transport
      intro y
      exact sum_eq_single_of_mem i hi fun j hj ne => (ne (card_le_one_iff.mp size hj hi)).elim
    rw [not_nonempty_iff_eq_empty.mp live]
    simp only [sum_empty]
    exact Seen.const 0 pos
  | succ n ih =>
    obtain ⟨r,le,a,b⟩ := Sampling.halve s size
    have l := ih r a (fun i hi => h i (le hi))
    have t := ih (s \ r) b (fun i hi => h i (sdiff_subset hi))
    have p := t.two l (bits_cap F) (·+·)
    rw [Nat.succ_mul]
    exact (p.more (by omega)).transport (fun _ => (sum_sdiff le).symm)

def Vector (A : Input Y) (d : ℕ) (v : Y → I → F) :=
  ∀ i, Seen A d (fun y => v y i)

omit [Field F] [Fintype F] in
lemma Vector.more (h : Vector A d v) (le : d≤e) : Vector A e v := fun i => (h i).more le
omit [Field F] [Fintype F] in
lemma Vector.const (x : I → F) (pos : 1≤d) : Vector A d (fun _ => x) :=
  fun i => Seen.const (x i) pos

omit [Field F] [Fintype F] in
lemma Vector.transport (h : Vector A d v) (eq : ∀ y, w y=v y) : Vector A d w :=
  (funext eq).symm ▸ h

variable [Fintype I]

lemma Seen.sum {u : I → Y → F} (pos : 1≤d) (h : ∀ i, Seen A d (u i)) :
    Seen A (d+bits I*(bits F+3)) (fun y => ∑ i, u i y) :=
  Seen.sum_on pos univ (card_univ.trans_le (bits_cap I)) (fun i _ => h i)

lemma Vector.add (h : Vector A d v) (k : Vector A d w) :
    Vector A (d+pace I F) (fun y => v y+w y) :=
  fun i => (h i).binary I (k i) (·+·)

lemma Vector.sub (h : Vector A d v) (k : Vector A d w) :
    Vector A (d+pace I F) (fun y => v y-w y) :=
  fun i => (h i).binary I (k i) (·-·)

lemma Vector.smul (h : Seen A d f) (k : Vector A d v) :
    Vector A (d+pace I F) (fun y => f y • v y) :=
  fun i => h.binary I (k i) (·*·)

lemma Vector.dot (h : Vector A d v) (k : Vector A d w) :
    Seen A (d+pace I F) (fun y => dotProduct (v y) (w y)) := by
  have each (i : I) := (h i).two (k i) (bits_cap F) (·*·)
  exact (Seen.sum (by omega) each).more (by unfold pace; rw [add_mul,one_mul]; omega)

end
end DFA.Revision.Circuit
