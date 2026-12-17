import DFA.FieldCircuit

/-!
# Balanced arithmetic on matrices

An entry of a product is a dot product. All the entries can
be formed at the same depth. We also keep track of tests of a
whole matrix against a fixed label.
-/
namespace DFA.Revision.Circuit
noncomputable section
open Classical Function Selector MatrixGroup Finset Matrix

variable {F I Y X : Type} {A : Input Y} {d e n : ℕ} {M N : Y → Square I F}

def Entries (A : Input Y) (d : ℕ) (M : Y → Square I F) :=
  ∀ i j, Seen A d (fun y => M y i j)

lemma Entries.more (h : Entries A d M) (le : d≤e) : Entries A e M :=
  fun i j => (h i j).more le

lemma Entries.const (x : Square I F) (pos : 1≤d) : Entries A d (fun _ => x) :=
  fun i j => Seen.const (x i j) pos

lemma Entries.transport (h : Entries A d M) (eq : ∀ y, N y=M y) : Entries A d N :=
  (funext eq).symm ▸ h

lemma Entries.row (h : Entries A d M) (i : I) : Vector A d (fun y => M y i) := h i
lemma Entries.col (h : Entries A d M) (j : I) : Vector A d (fun y => (M y)ᵀ j) :=
  fun i => h i j

lemma Entries.select [Fintype X] (size : Fintype.card X≤2^n) {f : Y → X} (sel : Seen A d f)
    {g : X → Y → Square I F} (h : ∀ i, Entries A d (g i)) :
    Entries A (d+n+3) (fun y => g (f y) y) :=
  fun i j => Seen.select size sel (g:=fun a y => g a y i j) (fun a => h a i j)

lemma Entries.cond {P : Y → Prop} (q : Depth A d P)
    (h : Entries A d M) (k : Entries A d N) :
    Entries A (d+5) (fun y => if P y then M y else N y) := by
  intro i j
  apply (Seen.cond q (h i j) (k i j)).transport
  intro y
  by_cases p : P y <;> simp only [p,↓reduceIte]

variable [Fintype I]

lemma Entries.test (h : Entries A d M) (x : Square I F) :
    Depth A (d+2*bits I) (fun y => M y=x) := by
  have all := Depth.every (bits_cap I) (fun i =>
    Depth.every (bits_cap I) (fun j => (h i j).test (x i j)))
  apply (all.weaken (show d+bits I+bits I≤d+2*bits I by omega)).iff_at
  exact fun _ => ⟨by rintro e; simp [e],Matrix.ext⟩

variable [Field F] [Fintype F]

lemma Entries.mul (h : Entries A d M) (k : Entries A d N) :
    Entries A (d+pace I F) (fun y => M y*N y) :=
  fun i j => Vector.dot (h.row i) (k.col j)

lemma Entries.apply {v : Y → I → F} (h : Entries A d M) (k : Vector A d v) :
    Vector A (d+pace I F) (fun y => M y *ᵥ v y) :=
  fun i => Vector.dot (h.row i) k

lemma Entries.smul {f : Y → F} (h : Seen A d f) (k : Entries A d M) :
    Entries A (d+pace I F) (fun y => f y • M y) :=
  fun i j => h.binary I (k i j) (·*·)

omit [Fintype I] in
lemma Entries.add_on {u : X → Y → Square I F} (pos : 1≤d) (s : Finset X) (size : s.card≤2^n)
    (h : ∀ i∈s, Entries A d (u i)) :
    Entries A (d+n*(bits F+3)) (fun y => ∑ i∈s, u i y) := by
  intro i j
  apply (Seen.sum_on (u:=fun a y => u a y i j) pos s size (fun a ha => h _ ha i j)).transport
  intro y
  simp only [Matrix.sum_apply]

variable [DecidableEq I]

lemma Entries.product {u : X → Y → Square I F} (pos : 1≤d) (s : List X)
    (size : s.length≤2^n) (h : ∀ i∈s, Entries A d (u i)) :
    Entries A (d+n*pace I F) (fun y => (s.map (fun i => u i y)).prod) := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero] at size
    rw [zero_mul,Nat.add_zero]
    match s with
    | [] => exact Entries.const 1 pos
    | [i] => simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
        using h i List.mem_cons_self
    | _::_::_ => simp at size
  | succ n ih =>
    rw [pow_succ] at size
    have a := ih (s.take (2^n)) (by simp) (fun i hi => h i (List.mem_of_mem_take hi))
    have b := ih (s.drop (2^n)) (by rw [List.length_drop]; omega)
      (fun i hi => h i (List.mem_of_mem_drop hi))
    rw [Nat.succ_mul,← Nat.add_assoc]
    apply (a.mul b).transport
    intro y
    simp only [← List.prod_append,← List.map_append,List.take_append_drop]

end
end DFA.Revision.Circuit
