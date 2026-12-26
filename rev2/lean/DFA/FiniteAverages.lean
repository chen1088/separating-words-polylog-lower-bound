import DFA.Products
import DFA.Mixing

/-!
# Products and inversion for finite probability laws
-/
namespace DFA.Averaging
noncomputable section
open Classical Function Sampling Finset
variable {H K X Y : Type} [Group H] [Group K]


lemma swap [Fintype X] (L : Law X) (M : Law Y) (f : X → Y → ℚ) :
    L.avg (fun x => M.avg (f x))=M.avg (fun y => L.avg (fun x => f x y)) := by
  rw [← Entropy.by_atoms]
  conv_rhs =>
    arg 2
    ext y
    rw [← Entropy.by_atoms]
  simp only [mul_comm _ (Entropy.atom L _),Law.sum,Law.scale]

lemma modulus (L : Law X) {f : X → ℚ} {b : ℚ} (h : ∀ x, |f x|≤b) : |L.avg f|≤b :=
  abs_le.mpr ⟨L.lower (fun x _ => (abs_le.mp (h x)).1),L.upper (fun x _ => (abs_le.mp (h x)).2)⟩

def times (L M : Law H) : Law H := L.bind fun x => M.map (x * ·)

lemma times_avg (L M : Law H) (f : H → ℚ) :
    (times L M).avg f=L.avg (fun x => M.avg fun y => f (x*y)) := rfl

def Sym (L : Law H) := ∀ f, L.avg (fun x => f x⁻¹)=L.avg f

def repeated (L : Law H) : ℕ → Law H
  | 0 => Law.point 1
  | n+1 => times L (repeated L n)

def push (π : H →* K) (L : Law H) := L.map π

def Agrees (L M : Law X) := ∀ f, L.avg f=M.avg f

variable {L M : Law H}

lemma sym_square [Fintype H] (h : Sym L) : Sym (times L L) := by
  intro f
  simp only [times_avg,mul_inv_rev]
  rw [swap L L]
  have e (y : H) : L.avg (fun x => f (y⁻¹*x⁻¹))=L.avg (fun x => f (y⁻¹*x)) :=
    h (fun z => f (y⁻¹*z))
  simp only [e]
  exact h (fun x => L.avg fun y => f (x*y))

lemma repeated_add (L : Law H) (n m : ℕ) :
    Agrees (repeated L (n+m)) (times (repeated L n) (repeated L m)) := by
  induction n with
  | zero =>
    intro f
    simp only [zero_add,times_avg,repeated,Law.point,one_mul]
  | succ n ih =>
    intro f
    rw [Nat.succ_add,repeated,times_avg]
    conv_rhs => rw [times_avg,repeated,times_avg]
    apply L.congr
    intro x _
    rw [ih]
    simp only [times_avg,mul_assoc]

lemma push_repeat (π : H →* K) (L : Law H) (n : ℕ) :
    Agrees (push π (repeated L n)) (repeated (push π L) n) := by
  induction n with
  | zero =>
    intro f
    exact congrArg f (map_one π)
  | succ n ih =>
    intro f
    change L.avg (fun x => (repeated L n).avg (fun y => f (π (x*y))))=
      L.avg (fun x => (repeated (push π L) n).avg (fun y => f (π x*y)))
    apply L.congr
    intro x _
    simp only [map_mul]
    exact ih (fun y => f (π x*y))

lemma repeat_cost (L : Law H) (n : ℕ) {x : H} (h : (repeated L n).ok x) :
    Cost {v | L.ok v} n x := by
  induction n generalizing x with
  | zero => rw [show x=1 from h]; exact .one _ _
  | succ n ih =>
    obtain ⟨y,hy,z,hz,rfl⟩ := h
    rw [Nat.add_comm]
    exact (Cost.letter hy).mul (ih hz)

end
end DFA.Averaging
