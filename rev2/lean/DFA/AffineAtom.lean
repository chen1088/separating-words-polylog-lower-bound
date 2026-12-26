import DFA.PrimitiveCheck

/-!
# The abelian minimal normal subgroup in a primitive action
-/
namespace DFA.DiameterProof.Cubic.Affine
noncomputable section
open Classical Function Equiv Subgroup Socle Verification

variable {G : Type} [Group G] [Fintype G] {N : Subgroup G}

theorem prime_exponent (h : Atom ⊤ N) (ab : N ≤ centralizer (N : Set G)) :
    ∃ q : ℕ, q.Prime ∧ ∀ y : N, y^q=1 := by
  haveI : Nontrivial N := (nontrivial_iff_ne_bot _).mpr h.ne
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt (Fintype.one_lt_card (α:=N)))
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card q d
  let B : Subgroup G := {
    carrier := {y | y ∈ N ∧ y^q=1}
    one_mem' := ⟨N.one_mem,one_pow q⟩
    mul_mem' := by
      rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
      have com : Commute a b := mem_centralizer_iff.mp (ab hb) a ha
      exact ⟨N.mul_mem ha hb,by rw [com.mul_pow,ea,eb,one_mul]⟩
    inv_mem' := by
      rintro a ⟨ha,ea⟩
      exact ⟨N.inv_mem ha,by rw [inv_pow,ea,inv_one]⟩ }
  have norm : B.Normal := by
    constructor
    rintro a ⟨ha,ea⟩ g
    refine ⟨h.normal.conj_mem a ha g,?_⟩
    change (MulAut.conj g a)^q=1
    rw [← map_pow,ea,map_one]
  have xmem : x.val ∈ B := by
    refine ⟨x.property,?_⟩
    have eq : x^q=1 := hx ▸ pow_orderOf_eq_one x
    exact congrArg Subtype.val eq
  have ne : B ≠ ⊥ := by
    intro e
    have one : x=1 := Subtype.ext (mem_bot.mp (e ▸ xmem))
    rw [one,orderOf_one] at hx
    exact hq.ne_one hx.symm
  have eq := h.least B (fun _ hy => hy.1) (normalizer_eq_top_iff.mpr norm).ge ne
  refine ⟨q,hq,fun y => ?_⟩
  exact Subtype.ext (show y.val ∈ B from eq.ge y.property).2

variable {n : ℕ} {U : Subgroup (Perm (Fin n))} {M : Subgroup U}

lemma affine_atom (prim : MulAction.IsPreprimitive U (Fin n)) (red : ¬Reduced U) :
    ∃ M : Subgroup U, Atom ⊤ M ∧ transitive M ∧ M ≤ centralizer (M : Set U) := by
  unfold Reduced at red
  push_neg at red
  obtain ⟨A,norm,sol,ne⟩ := red
  obtain ⟨B,le,h⟩ := has_atom le_top (normalizer_eq_top_iff.mpr norm).ge ne
  haveI : IsSolvable A := sol
  haveI : IsSolvable B := solvable_of_solvable_injective (Subgroup.inclusion_injective le)
  exact ⟨B,h,normal_transitive prim h.normal h.ne,solvable_atom h⟩

def onNormal (h : M.Normal) : U →* MulAut M :=
  M.normalizerMonoidHom.comp
    ((MonoidHom.id U).codRestrict M.normalizer (fun g => (normalizer_eq_top_iff.mpr h).ge (mem_top g)))

lemma faithful_at (h : M.Normal) (tr : transitive M) (x : Fin n) :
    Injective ((onNormal h).comp (MulAction.stabilizer U x).subtype) := by
  intro g k same
  have agree : g.val.val x=k.val.val x :=
    (show g.val.val x=x from g.property).trans (show k.val.val x=x from k.property).symm
  apply Subtype.ext
  apply Subtype.ext
  apply Perm.ext
  intro y
  obtain ⟨z,hz,rfl⟩ := tr x y
  have eq : g.val*z*g.val⁻¹=k.val*z*k.val⁻¹ :=
    congrArg (fun a : MulAut M => (a ⟨z,hz⟩).val) same
  have e : (g.val*z*g.val⁻¹).val (g.val.val x) = (k.val*z*k.val⁻¹).val (k.val.val x) := by
    rw [eq,agree]
  change (g.val*z*g.val⁻¹*g.val).val x=(k.val*z*k.val⁻¹*k.val).val x at e
  rw [inv_mul_cancel_right,inv_mul_cancel_right] at e
  exact e

lemma onto_at {A : Type} [Group A] {p : U →* A}
    (surj : Surjective p) (tr : transitive p.ker) (x : Fin n) :
    Surjective (p.comp (MulAction.stabilizer U x).subtype) := by
  intro a
  obtain ⟨g,rfl⟩ := surj a
  obtain ⟨k,hk,fix⟩ := tr (g.val x) x
  refine ⟨⟨k*g,fix⟩,?_⟩
  change p (k*g) = _
  rw [map_mul,MonoidHom.mem_ker.mp hk,one_mul]

end
end DFA.DiameterProof.Cubic.Affine
