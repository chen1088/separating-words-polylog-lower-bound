import DFA.TransitiveDiameter

/-!
# Composition length and simultaneous diameters

Bound the price of a simple section by the sum of a term depending
on the number of coordinates and a term depending on its order.
-/
namespace DFA.Descent
noncomputable section
open Classical Function

/-- The estimate of Glasby, Praeger, Rosa and Verret, arXiv:1712.05520v2,
Theorem 1.3, weakened to an integer bound on the composition length. -/
def PrimitiveLength :=
  ∀ (n : ℕ) (U : Subgroup (Sym n)), 2 ≤ n → Primitive U.subtype →
    ∃ c ≤ 4*(Nat.log 2 n+1), Factors U c

variable {G H T : Type} [Group G] [Group H] [Group T] {c : ℕ}

lemma Factors.image (series : Factors G c) (f : G →* H) (onto : Surjective f) :
    ∃ j ≤ c, Factors H j := by
  induction series generalizing H with
  | trivial G =>
    letI : Subsingleton H := ⟨by
      intro x y
      obtain ⟨a,rfl⟩ := onto x
      obtain ⟨b,rfl⟩ := onto y
      exact congrArg f (Subsingleton.elim _ _)⟩
    exact ⟨0,le_rfl,.trivial H⟩
  | @next G S _ _ _ _ π surj n _ ih =>
    rcases (f.normal_ker.map π surj).eq_bot_or_eq_top with bot | top
    · have le : f.ker ≤ π.ker := by
        intro g hg
        have h : π g ∈ f.ker.map π := ⟨g,hg,rfl⟩
        rw [bot,Subgroup.mem_bot] at h
        exact h
      let p := f.liftOfRightInverseAux (surjInv onto) (rightInverse_surjInv onto) π le
      have eq (g) : p (f g) = π g := MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _
      have s : Surjective p := by
        intro y
        obtain ⟨g,rfl⟩ := surj y
        exact ⟨f g,eq g⟩
      let q := (f.comp π.ker.subtype).codRestrict p.ker
        (fun g => (show p (f g.val)=1 from (eq _).trans g.property))
      have a : Surjective q := by
        intro x
        obtain ⟨g,hg⟩ := onto x.val
        have k : g ∈ π.ker := by rw [MonoidHom.mem_ker,←eq,hg]; exact x.property
        exact ⟨⟨g,k⟩,Subtype.ext hg⟩
      obtain ⟨j,hj,t⟩ := ih _ a
      exact ⟨_,Nat.succ_le_succ hj,.next p s t⟩
    have s : Surjective (f.comp π.ker.subtype) := by
      intro y
      obtain ⟨g,rfl⟩ := onto y
      obtain ⟨a,fa,pa⟩ := show π g ∈ f.ker.map π from top.symm ▸ Subgroup.mem_top _
      have k : a⁻¹*g ∈ π.ker := by
        rw [MonoidHom.mem_ker,map_mul,map_inv,pa,inv_mul_cancel]
      refine ⟨⟨_,k⟩,?_⟩
      change f (a⁻¹*g)=f g
      rw [map_mul,map_inv,MonoidHom.mem_ker.mp fa,inv_one,one_mul]
    obtain ⟨j,hj,t⟩ := ih _ s
    exact ⟨j,hj.trans (Nat.le_succ _),t⟩

end
end DFA.Descent

namespace DFA.DiameterProof.Cubic
noncomputable section
open Classical Equiv Perm Sampling Descent
variable {G : Type} [Group G] {m r c : ℕ}

lemma one_charge (m r : ℕ) :
    64*(r+1)^3*m*m ≤ 2^(16*bits r+2*Nat.log 2 m) := by
  have v := bits_pos r
  calc
    _ ≤ 2^6*(2^bits r)^3*2^bits m*2^bits m :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
        (Nat.pow_le_pow_left (bits_up r) _)) (bits_up m).le) (bits_up m).le
    _ ≤ _ := by
      rw [←pow_mul,←pow_add,←pow_add,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold bits at *
      omega

theorem simple_charge (G : Type) [Group G] [Fintype G] [IsSimpleGroup G] (r : ℕ) :
    CoordinateBound G r (2^(16*bits r+2*Nat.log 2 (Fintype.card G))) := by
  apply CoordinateBound.weaken _ (one_charge _ r)
  by_cases h : Nonabelian G
  · exact nonabelian_power h simple_diameter Fintype.card_pos le_rfl
      (fun _ gen => finite_diameter gen) r
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := commutative h }
  exact (comm_power G r).weaken (comm_price Fintype.card_pos r)

theorem series_charge [fin : Fintype G] (series : Factors G c) (r : ℕ) :
    CoordinateBound G r (2^(16*bits r*c+2*Nat.log 2 (Fintype.card G))) := by
  revert fin
  induction series with
  | trivial G =>
    intro fin K _ _ S gen I _ size p _
    apply ((Covers.top S).weaken (Nat.two_pow_pos _)).enlarge
    exact fun _ _ => ker_coords.mpr fun _ => Subsingleton.elim _ _
  | @next G T _ _ _ _ π surj n _ ih =>
    intro fin
    have sub : Below ⊤ π.range := by rw [MonoidHom.range_eq_top.mpr surj]; exact .same
    apply (CoordinateBound.extension π sub (simple_charge T r) ih).weaken
    rw [←pow_add,factor_size π surj,Nat.mul_succ (16*bits r) n]
    apply Nat.pow_le_pow_right (by decide)
    have a := log_product (Fintype.card_pos (α:=T)) (Fintype.card_pos (α:=π.ker))
    omega


variable {N n : ℕ}

lemma small_charge [Finite G] (rn : r ≤ N) (lo : 2 ≤ n) (le : n ≤ N)
    (size : Nat.card G ≤ 2^(10000*(Nat.log 2 n)^2))
    (short : ∃ c ≤ 128*Nat.log 2 n, Factors G c) :
    CoordinateBound G r (2^(22200*bits N*Nat.log 2 n)) := by
  letI := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at size
  have lg := log_cap size
  have p := log_pos lo
  obtain ⟨c,cost,s⟩ := short
  apply (series_charge s r).weaken
  apply Nat.pow_le_pow_right (by decide)
  have a := Nat.mul_le_mul (Nat.mul_le_mul_left 16 (bits_mono rn))
    cost
  have b : Nat.log 2 n ≤ bits N := (Nat.le_succ _).trans (bits_mono le)
  have u : (Nat.log 2 n)^2 ≤ bits N * Nat.log 2 n := by
    rw [sq]
    exact Nat.mul_le_mul_right _ b
  linarith [Nat.zero_le (bits N * Nat.log 2 n)]

end
end DFA.DiameterProof.Cubic

namespace DFA.Descent

/-- A weaker estimate established in LengthPrimitive from the outer index
bound. The stronger estimate above is retained for the earlier API. -/
def CoarseLength :=
  ∀ (n : ℕ) (U : Subgroup (Sym n)), 2 ≤ n → Primitive U.subtype →
    ∃ c ≤ 128*Nat.log 2 n, Factors U c

lemma PrimitiveLength.weaken (p : PrimitiveLength) : CoarseLength := by
  intro n U lo prim
  obtain ⟨c,le,s⟩ := p n U lo prim
  have pos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) lo
  exact ⟨c,by omega,s⟩

end DFA.Descent
