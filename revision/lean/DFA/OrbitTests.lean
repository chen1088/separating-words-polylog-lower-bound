import DFA.ShortSpan

/-!
# A finite record for each matrix entry

An entry test consists of the input group element and a row
and column index. Include that row and column among the fixed
rows and columns witnessing the rank changes. For each pair we
record only the first twice-dimension many pairings in both
directions. The short-span lemma recovers all later pairings.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix

variable {F I J K C : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype J] [Group K] [Group C]
  {a : C →* K} {ρ : K →* Square I F}

def run (ρ : K →* Square I F) (x : K) := (ρ x).mulVecLin

lemma run_one (ρ : K →* Square I F) (v : I → F) : run ρ 1 v=v := by
  rw [run,map_one,mulVecLin_apply,one_mulVec]

lemma run_mul (ρ : K →* Square I F) (x y : K) (v : I → F) :
    run ρ (x*y) v=run ρ x (run ρ y v) := by
  simp only [run,map_mul,mulVecLin_apply,mulVec_mulVec]

lemma run_succ (ρ : K →* Square I F) (x : K) (v : I → F) (n : ℕ) :
    run ρ (x^(n+1)) v=run ρ x (run ρ (x^n) v) := by rw [pow_succ',run_mul]

lemma run_entry (ρ : K →* Square I F) (x : K) (i j : I) :
    run ρ x (Pi.single j 1) i=ρ x i j := by
  rw [run,mulVecLin_apply,mulVec_single_one,transpose_apply]

structure Factors (a : C →* K) (ρ : K →* Square I F) (J : Type) [Fintype J] where
  U : C → Matrix I J F
  V : C → Matrix J I F
  eq : ∀ c, ρ (a c)-1=U c*V c

abbrev Port (C J : Type) := Option (C × J)
abbrev Point (K I : Type) := K × I × I

def direction (x : K) (b : Bool) := if b then x else x⁻¹

namespace Factors
variable (D : Factors a ρ J) {p t : Point K I}

def output (p : Point K I) : Port C J → ((I → F) →ₗ[F] F)
  | none => LinearMap.proj p.2.1
  | some (c,j) => (LinearMap.proj j).comp (D.V c).mulVecLin

def input (p : Point K I) : Port C J → (I → F)
  | none => Pi.single p.2.2 1
  | some (c,j) => (D.U c).mulVecLin ((Pi.basisFun F J) j)

abbrev Record (C J I F : Type) [Fintype I] :=
  Port C J → Port C J → Bool → Fin (2*Fintype.card I) → F

def record (p : Point K I) : Record C J I F := fun u v b n =>
  D.output p u (run ρ ((direction p.1 b)^n.val) (D.input p v))

lemma recover (eq : D.record p=D.record t) (u v : Port C J) (b : Bool) (n : ℕ) :
    D.output p u (run ρ ((direction p.1 b)^n) (D.input p v))=
    D.output t u (run ρ ((direction t.1 b)^n) (D.input t v)) := by
  refine LinearOrbit.compare _ _
    (fun i => run ρ ((direction p.1 b)^i) (D.input p v))
    (fun i => run ρ ((direction t.1 b)^i) (D.input t v))
    (run_succ ρ _ _) (run_succ ρ _ _) _ _ ?_ n
  intro i hi
  rw [Module.finrank_fintype_fun_eq_card] at hi
  exact congrArg (fun r : Record C J I F => r u v b ⟨i,hi⟩) eq

lemma diff (x : K) (n m : ℕ) :
    x⁻¹^n*x^m=direction x (decide (n≤m)) ^ (if n≤m then m-n else n-m) := by
  by_cases e : n≤m
  · simp only [direction,decide_eq_true e,if_pos e,↓reduceIte]
    rw [← Nat.add_sub_of_le e]
    rw [pow_add,inv_pow,inv_mul_cancel_left,Nat.add_sub_cancel_left]
  simp only [direction,decide_eq_false e,Bool.false_eq_true,if_neg e,↓reduceIte]
  rw [pow_sub x⁻¹ (by omega),inv_pow x m,inv_inv]

lemma cross (eq : D.record p=D.record t) (u v : Port C J) (n m : ℕ) :
    D.output p u (run ρ (p.1⁻¹^n) (run ρ (p.1^m) (D.input p v))) =
    D.output t u (run ρ (t.1⁻¹^n) (run ρ (t.1^m) (D.input t v))) := by
  rw [← run_mul,← run_mul,diff,diff]
  exact D.recover eq _ _ _ _

def Match (p t : Point K I) (v w : I → F) :=
  ∀ (u : Port C J) (n : ℕ), D.output p u (run ρ (p.1⁻¹^n) v) =
    D.output t u (run ρ (t.1⁻¹^n) w)

lemma start (eq : D.record p=D.record t) :
    D.Match p t (Pi.single p.2.2 1) (Pi.single t.2.2 1) :=
  fun u n => D.recover eq u none false n

lemma finish {v w : I → F} (h : D.Match p t v w) : v p.2.1=w t.2.1 := by
  have s := h none 0
  rw [pow_zero,pow_zero,run_one,run_one] at s
  exact s

lemma columns (eq : D.record p=D.record t) (m : ℕ) (c : C) (v : J → F) :
    D.Match p t (run ρ (p.1^m) ((D.U c).mulVecLin v))
      (run ρ (t.1^m) ((D.U c).mulVecLin v)) := by
  intro u n
  let L (x : Point K I) := (D.output x u).comp ((run ρ (x.1⁻¹^n)).comp
    ((run ρ (x.1^m)).comp (D.U c).mulVecLin))
  have e : L p=L t := by
    apply (Pi.basisFun F J).ext
    exact fun j => D.cross eq u (some (c,j)) n m
  exact LinearMap.congr_fun e v

end Factors
end
end DFA.Revision.MatrixGroup
