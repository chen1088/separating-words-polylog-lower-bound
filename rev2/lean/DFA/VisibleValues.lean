import DFA.MatrixSize

/-!
# Finite values in a Boolean circuit

A visible value permits every Boolean question about it at the
same depth. A table on two such values adds the binary logarithm
of the cardinality of just one of the input alphabets, plus three.
This convention is useful for field operations and prefix products.
-/
namespace DFA.Revision.Circuit
noncomputable section
open Classical Function Selector

abbrev Input (Y : Type) := (Y → Prop) → Prop

def Seen {X Y : Type} (A : Input Y) (d : ℕ) (v : Y → X) :=
  ∀ P : X → Prop, Depth A d (fun y => P (v y))

variable {X Y Z W I : Type} {A : Input Y} {d e n : ℕ} {x : Y → X} {z : Y → Z}
  {p : Y → Prop}

lemma Seen.more (h : Seen A d x) (le : d≤e) : Seen A e x :=
  fun P => (h P).weaken le

lemma Seen.map (h : Seen A d x) (f : X → Z) : Seen A d (fun y => f (x y)) :=
  fun P => h (P ∘ f)

lemma Seen.transport {v : Y → X} (h : Seen A d x) (eq : ∀ y, v y=x y) : Seen A d v :=
  (funext eq).symm ▸ h

lemma Seen.const (a : X) (le : 1≤d) : Seen A d (fun _ => a) :=
  fun P => (Depth.constant (P a)).weaken le

lemma Seen.test (h : Seen A d x) (a : X) : Depth A d (fun y => x y=a) :=
  h (·=a)

lemma Seen.two [Fintype X] (h : Seen A d x) (k : Seen A d z)
    (small : Fintype.card X≤2^n) (f : X → Z → W) :
    Seen A (d+n+3) (fun y => f (x y) (z y)) := by
  intro P
  have q := Depth.some_of small (fun t => (h.test t).both (k (fun b => P (f t b))))
  rw [show d+n+3=d+1+n+2 by omega]
  exact q.iff_at (by intro y; simp)

lemma Seen.same [Fintype X] {v : Y → X} (h : Seen A d x) (k : Seen A d v)
    (small : Fintype.card X≤2^n) : Depth A (d+n+3) (fun y => x y=v y) :=
  (h.two k small (·=·)) id

lemma Seen.cond (q : Depth A d p) {v : Y → X}
    (h : Seen A d x) (k : Seen A d v) :
    Seen A (d+5) (fun y => if p y then x y else v y) := by
  intro P
  have t := ((q.later.both (h P).later).either (q.neg.both (k P).later))
  exact t.iff_at (by intro y; by_cases hp : p y <;> simp [hp])

lemma Seen.of_labels [Fintype X] (size : Fintype.card X≤2^n) (pos : 0<d)
    (h : ∀ a, Depth A d (fun y => x y=a)) : Seen A (d+n+3) x := by
  intro P
  have e := Depth.some_of size (fun a => (h a).both ((Depth.constant (P a)).weaken pos))
  exact (e.iff_at (Q:=fun y => P (x y)) (by intro y; simp)).weaken (by omega)

lemma Seen.of_range {f : I → X} [Fintype I] (size : Fintype.card I≤2^n)
    (pos : 0<d) (range : ∀ y, ∃ i, x y=f i)
    (h : ∀ i, Depth A d (fun y => x y=f i)) : Seen A (d+n+3) x := by
  intro P
  have e := Depth.some_of size (fun i => (h i).both ((Depth.constant (P (f i))).weaken pos))
  apply e.weaken (show d+1+n+2≤d+n+3 by omega) |>.iff_at
  intro y
  obtain ⟨i,hi⟩ := range y
  exact ⟨fun v => ⟨i,hi,hi ▸ v⟩,by rintro ⟨j,hj,hp⟩; rwa [hj]⟩

lemma Seen.select [Fintype I] (size : Fintype.card I≤2^n) {f : Y → I} (sel : Seen A d f)
    {g : I → Y → X} (h : ∀ i, Seen A d (g i)) :
    Seen A (d+n+3) (fun y => g (f y) y) := by
  intro P
  have e := Depth.some_of size (fun i => (sel.test i).both (h i P))
  exact e.weaken (show d+1+n+2≤d+n+3 by omega) |>.iff_at (by intro y; simp)

end
end DFA.Revision.Circuit
