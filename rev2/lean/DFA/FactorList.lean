import DFA.PackEight
import DFA.CubicGrowth

/-!
# Short representatives on the list

At loss parameter b, up to bm/L extra points may be prescribed.
-/
namespace DFA.DiameterProof.Packing
noncomputable section
open Classical Function Equiv Perm Finset Cubic
variable {E : Type} [Fintype E] [DecidableEq E] {S R : Set (Perm E)}
  {l m b n s v w : ℕ} {A X : Finset E}

lemma ratio (hn : 0 < n) (lo : n^m ≤ (2^b)^m*v) (hi : v ≤ (n.choose m*n^s)*w)
    (limit : s*bits n ≤ b*m) : m.factorial ≤ (2^(2*b))^m * w := by
  have k : m.factorial * n.choose m ≤ n^m := by
    rw [←Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have top : n^s ≤ (2^b)^m := by
    apply (pay_power n s).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) limit
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn : 0 < n^m)
  calc
    _ ≤ ((2^b)^m * ((n.choose m*n^s)*w))*m.factorial :=
      Nat.mul_le_mul_right _ (lo.trans (Nat.mul_le_mul_left _ hi))
    _ = m.factorial*n.choose m*((2^b)^m*n^s*w) := by ring
    _ ≤ n^m * ((2^b)^m*(2^b)^m*w) :=
      Nat.mul_le_mul k (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ top))
    _ = _ := by rw [two_mul,pow_add,mul_pow]

lemma dense (h : Cubic.Chain S b l A) (pos : 0 < Fintype.card E)
    (limit : X.card*bits (Fintype.card E) ≤ b*A.card) :
    (Fintype.card (↥A)).factorial ≤ (2^(2*b))^Fintype.card (↥A) *
      Fintype.card (induced (letters S (2*(A.card*l)) X) 1 A) := by
  obtain ⟨V,c,d,num⟩ := h.restrictions
  rw [Fintype.card_coe]
  exact ratio pos num (by_extra c d X) limit

variable {T : Type} [Group T] {α : T →* Perm (↥A)}

omit [Fintype E] [DecidableEq E] in
lemma closed (h : ∀ g∈R, ∃ v, actsOn A g (α v)) {g : Perm E} (hg : g ∈ Subgroup.closure R) :
    ∃ v, actsOn A g (α v) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h _ hg
  | one => exact ⟨1,by simp [actsOn]⟩
  | mul a b _ _ i j =>
    obtain ⟨u,e⟩ := i
    obtain ⟨v,f⟩ := j
    refine ⟨u*v,?_⟩
    intro x
    rw [Perm.mul_apply,f,e,map_mul]
    rfl
  | inv a _ i =>
    obtain ⟨u,e⟩ := i
    refine ⟨u⁻¹,?_⟩
    intro x
    apply a.injective
    rw [Perm.apply_inv_self,e,map_inv,Perm.apply_inv_self]

omit [Fintype E] [DecidableEq E] in
lemma unique {g : Perm E} {u v : T} (inj : Injective α)
    (a : actsOn A g (α u)) (c : actsOn A g (α v)) : u = v :=
  inj (Perm.ext fun z => Subtype.ext ((a z).symm.trans (c z)))

variable {I : Type}

omit [Fintype E] in
theorem multi_of_actions {α : (I → Eight) →* Perm (↥A)} (inj : Injective α)
    (short : ∀ g∈R, Sampling.Cost S l g)
    (act : ∀ g∈R, ∃ v, actsOn A g (α v))
    (lift : ∀ v, ∃ g∈R, actsOn A g (α v))
    (fix : ∀ g∈R, Fixed X g) :
    ∃ (H : Subgroup (Perm E)) (Y : Set H) (p : H →* (I → Eight)),
      Multi S l Y p ∧ ∀ g ∈ p.ker, Fixed (A ∪ X) g.val := by
  let H := Subgroup.closure R
  let Y := H.subtype ⁻¹' R
  have im : H.subtype '' Y=R := by
    apply Set.Subset.antisymm (Set.image_preimage_subset _ _)
    intro g hg
    exact ⟨⟨g,Subgroup.subset_closure hg⟩,hg,rfl⟩
  have gen : Subgroup.closure Y=⊤ := by
    apply Subgroup.map_injective H.subtype_injective
    rw [MonoidHom.map_closure,im,←MonoidHom.range_eq_map,Subgroup.range_subtype]
  choose a ha using fun g : H => closed act g.property
  let p : H →* (I → Eight) :=
    { toFun := a
      map_one' := unique inj (ha 1) (by simp [actsOn])
      map_mul' := by
        intro g h
        apply unique inj (ha (g*h))
        intro z
        rw [Subgroup.coe_mul,Perm.mul_apply,ha h,ha g,map_mul]
        rfl }
  refine ⟨H,Y,p,⟨gen,fun _ hg => short _ hg,?_⟩,?_⟩
  · intro v
    obtain ⟨g,hg,eq⟩ := lift v
    let h : H := ⟨g,Subgroup.subset_closure hg⟩
    exact ⟨h,hg,unique inj (ha h) eq⟩
  intro g hg z hz
  rcases mem_union.mp hz with hx | hx
  · have eq : a g=1 := hg
    have val := ha g ⟨z,hx⟩
    simpa only [eq,map_one,Perm.one_apply] using val
  exact fixed_closure fix g.property _ hx

def Wide (n b m : ℕ) := 16000*bits n ≤ m ∧ 2^(256*b) ≤ m

theorem chosen_chart (len : Descent.CoarseLength) (h : Cubic.Chain S b l A)
    (pos : 1 ≤ b) (w : Wide (Fintype.card E) b A.card)
    (limit : X.card*bits (Fintype.card E) ≤ b*A.card) :
    ∃ (U : Subgroup (Perm E)) (Z : Set U) (q : U →* Eight),
      Chart S (3*layerCost (Fintype.card E) l) U Z q ∧
      (∀ g ∈ q.ker, Fixed (A ∪ X) g.val) ∧
      ∃ V : Finset E, 50*Vᶜ.card ≤ 8*Fintype.card E ∧
        ∀ x ∈ V, Correctable q univ x := by
  obtain ⟨bMany,u⟩ := w
  have up := card_le_univ A
  have := bits_pos (Fintype.card E)
  let k := 1000*bits (Fintype.card E)
  obtain ⟨a,inj,c⟩ := many_small_factors (k:=k) pos (by rwa [Fintype.card_coe])
    (dense h (by omega) limit) (by rw [Fintype.card_coe]; unfold k; omega)
  let R := {g : Perm E | Sampling.Cost S (layerCost (Fintype.card E) l) g ∧
    Fixed X g ∧ ∃ v, actsOn A g (a v)}
  have lift (v) : ∃ g ∈ R, actsOn A g (a v) := by
    have w := c v
    rw [Fintype.card_coe] at w
    obtain ⟨g,cost,e⟩ := lift_induced w
    rw [mul_one] at cost
    obtain ⟨q,r⟩ := letters_lift cost
    exact ⟨g,⟨q.weaken (layer_price (by omega) up le_rfl l),r,v,e⟩,e⟩
  obtain ⟨H,Y,p,r,t⟩ := multi_of_actions (S:=S) (l:=layerCost (Fintype.card E) l)
    (R:=R) (X:=X) inj (fun _ w => w.1) (fun _ w => w.2.2) lift (fun _ w => w.2.1)
  exact r.choose len (by omega) (by rw [Fintype.card_fin]) t

end
end DFA.DiameterProof.Packing
