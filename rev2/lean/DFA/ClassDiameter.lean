import DFA.ClassGap
import DFA.Tests

/-!
# Bounding every class diameter from one small class

A class of size D supplies a class of size at most D squared
inside the signed square of each nontrivial class. The walk
estimate therefore gives a simultaneous diameter bound that is
polynomial in D and logarithmic in the group order.
-/
namespace DFA.ClassWalk
noncomputable section
open Classical Function Module Finset CommWidth Sampling
variable {H : Type} [Group H] [Fintype H] {a x c : H} {v : Space H} {n r D : ℕ}

lemma support (h : (walk a^n) v x≠0) :
    ∃ y, v y≠0 ∧ Sampling.Cost (conjugates a) n (x*y⁻¹) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,End.one_apply] at h
    exact ⟨x,h,by rw [mul_inv_cancel]; exact .one _ _⟩
  | succ n ih =>
    rw [pow_succ',End.mul_apply,walk,LinearMap.smul_apply,LinearMap.sum_apply,
      Pi.smul_apply,smul_eq_mul,Finset.sum_apply] at h
    obtain ⟨g,_,hg⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    rw [coin_apply] at hg
    change ((walk a^n) v x+(walk a^n) v (g.val⁻¹*x))/2≠0 at hg
    by_cases e : (walk a^n) v x=0
    · rw [e,zero_add] at hg
      have nz : (walk a^n) v (g.val⁻¹*x)≠0 := fun h => hg (by rw [h,zero_div])
      obtain ⟨y,hy,cost⟩ := ih nz
      have u := (Sampling.Cost.letter g.property).mul cost
      rw [← mul_assoc,mul_inv_cancel_left,Nat.add_comm] at u
      exact ⟨y,hy,u⟩
    obtain ⟨y,hy,cost⟩ := ih e
    exact ⟨y,hy,cost.weaken (Nat.le_succ _)⟩

lemma small (hc : c∈conjugates a) (x : H) :
    Fintype.card (conjugates ⁅x,c⁆) ≤ Fintype.card (conjugates a)^2 := by
  let f (b : conjugates a × conjugates a) := b.1.val*b.2.val⁻¹
  have onto (t : conjugates ⁅x,c⁆) : ∃ b, f b=t.val := by
    obtain ⟨g,hg⟩ := t.property
    refine ⟨(⟨_,conj g (conj x hc)⟩,⟨_,conj g hc⟩),?_⟩
    dsimp only [f]
    rw [← hg,commutatorElement_def]
    simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
  choose l eq using onto
  have i : Injective l :=
    fun t u e => Subtype.ext ((eq t).symm.trans ((congrArg f e).trans (eq u)))
  simpa only [Fintype.card_prod,sq] using Fintype.card_le_of_injective _ i

omit [Fintype H] in
lemma double {y : H} (h : y∈conjugates ⁅x,c⁆) : Sampling.Cost (conjugates x) 2 y := by
  obtain ⟨g,rfl⟩ := h
  have w := (Sampling.Cost.letter (conj g (base x))).mul
    (Sampling.Cost.letter (conj g (conj c (base x)))).inv
  have e : g*x*g⁻¹*(g*(c*x*c⁻¹)*g⁻¹)⁻¹=g* ⁅x,c⁆ *g⁻¹ := by
    simp only [commutatorElement_def,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
  rwa [e] at w

variable [IsSimpleGroup H]

theorem diameter (na : Nonabelian H) (ne : a≠1) (size : Fintype.card H≤2^r) :
    Sampling.Diameter (conjugates a) (interval a*(r+1)) := by
  intro t
  obtain ⟨x,h⟩ := hit na ne size t⁻¹
  rw [End.mul_apply,left_apply,inv_inv] at h
  obtain ⟨y,hy,k⟩ := support h
  have same : y=x := by
    by_contra e
    exact hy (Pi.single_eq_of_ne e _)
  rwa [same,mul_inv_cancel_right] at k

def bound (D r : ℕ) := 128*D^2*(r+1)*2

theorem all_classes (na : Nonabelian H) (ne : a≠1) (size : Fintype.card H≤2^r)
    (few : Fintype.card (conjugates a)≤D) : ClassDiameter H (bound D r) := by
  intro x nx t
  obtain ⟨c,hc,nc⟩ := partner na ne nx
  have card := (small hc x).trans (Nat.pow_le_pow_left few 2)
  have d : Sampling.Cost (conjugates ⁅x,c⁆) (interval ⁅x,c⁆*(r+1)) t := diameter na nc size t
  exact (d.bind (fun _ h => double h)).weaken (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ card)))

end
end DFA.ClassWalk
