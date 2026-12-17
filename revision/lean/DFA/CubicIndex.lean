import DFA.CubicList

/-!
# An alternating subgroup inside each point stabilizer image

The constant 99/100 will allow us to average over a single set of eight
letters. All costs in this module concern index, without word lengths.
-/
namespace DFA.DiameterProof.Cubic
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {F : Type} [Fintype F] [DecidableEq F] {P : Set (Perm F)}
     {B : Finset F} {n d j : ℕ}

lemma density_scale (h : 10*j ≤ d) : 9^d * 2^j ≤ 10^d := by
  let r := d-10*j
  have e : d = 10*j + r := by unfold r; omega
  rw [e,pow_add,pow_add,mul_right_comm, pow_mul,pow_mul,←mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
    (Nat.pow_le_pow_left (by decide) _)

lemma twice_small (n : ℕ) : 2*n < 2^(bits n+1) := by
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_left (bits_up n) (by decide)

lemma large_index_component (width : 1000*bits n ≤ Fintype.card F)
    (card : (Fintype.card F).factorial ≤ 2*n*Fintype.card P) (p : 2≤bits n) :
    ∃ x, 9*Fintype.card F ≤ 10*(blockOf (Subgroup.closure P) x).card := by
  have dense : Dense P := by
    apply (Nat.mul_le_mul_left _ card).trans
    rw [←mul_assoc]
    apply Nat.mul_le_mul_right
    apply (Nat.mul_le_mul_left _ (twice_small n).le).trans
    exact density_scale (by omega)
  obtain ⟨D,big,all⟩ := giant (by omega) dense
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
  exact ⟨x,big.trans (Nat.mul_le_mul_left _ (card_le_card
    (show D ⊆ blockOf (Subgroup.closure P) x from fun y hy => block_mem.mpr (all _ hx _ hy))))⟩

lemma large_stable {x : F} {G : Subgroup (Perm F)}
    (large : Fintype.card F < 2*(blockOf G x).card)
    {u : Perm F} (hu : u ∈ G) {a : F} (ha : a ∈ blockOf G x) : u a ∈ blockOf G x := by
  obtain ⟨y,hy,huy⟩ := common_point large u
  have e := ((block_mem.mp hy).symm.trans (block_mem.mp ha)).transport hu
  exact block_mem.mpr ((block_mem.mp huy).trans e)

lemma invariant_index (card : (Fintype.card F).factorial ≤ 2*n*Fintype.card P)
    {x : F} (large : Fintype.card F < 2*(blockOf (Subgroup.closure P) x).card) :
    (Fintype.card F).choose (blockOf (Subgroup.closure P) x).card ≤ 2*n := by
  let B := blockOf (Subgroup.closure P) x
  have h := subset_count B (fun _ : P => ()) (by
    intro r s _ y
    have k := (Subgroup.closure P).mul_mem
      ((Subgroup.closure P).inv_mem (Subgroup.subset_closure s.property))
      (Subgroup.subset_closure r.property)
    exact ⟨large_stable large k, fun hy => by
      simpa only [inv_apply_self] using large_stable large ((Subgroup.closure P).inv_mem k) hy⟩)
  rw [Fintype.card_unit,one_mul] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.factorial_pos B.card)
    (Nat.factorial_pos (Fintype.card F-B.card)))
  rw [←mul_assoc,Nat.choose_mul_factorial_mul_factorial (card_le_univ _)]
  exact card.trans (Nat.mul_le_mul_left _ h)

lemma at_least_99 (width : 1000*bits n ≤ d) (up : j ≤ d)
    (half : d < 2*j) (idx : d.choose j ≤ 2*n) : 99*d ≤ 100*j := by
  by_contra! e
  have p := bits_pos n
  have s := spread_choose (m:=d) (j:=bits n+1) (by omega)
  have u := s.trans (monotone_choose (k:=d-j) (by omega) (by omega))
  rw [Nat.choose_symm up] at u
  have lt : 2*n < 8^(bits n+1) :=
    (twice_small n).trans_le (Nat.pow_le_pow_left (by decide) _)
  exact (not_le_of_gt lt) (u.trans idx)

lemma index_section (width : 1000*bits n ≤ Fintype.card F)
    (card : (Fintype.card F).factorial ≤ 2*n*Fintype.card P) (p : 2≤bits n) :
    ∃ D : Finset F, 99*Fintype.card F ≤ 100*D.card ∧
      alternatingGroup (↥D) ≤ (Subgroup.closure P).comap ofSubtype := by
  obtain ⟨x,h⟩ := large_index_component width card p
  let D := blockOf (Subgroup.closure P) x
  have large : Fintype.card F < 2*D.card := by unfold D; omega
  refine ⟨D,at_least_99 width (card_le_univ D) large (invariant_index card large),?_⟩
  exact inside_component (fun _ a _ b => (block_mem.mp a).symm.trans (block_mem.mp b))


/-- Extension by the identity, including its parity and injectivity. -/
def incl (D : Finset F) : alternatingGroup (↥D) →* alternatingGroup F where
  toFun a := ⟨ofSubtype a.val, mem_alternatingGroup.mpr (by
    apply (sign_ofSubtype a.val).trans
    convert mem_alternatingGroup.mp a.property using 3)⟩
  map_one' := Subtype.ext (map_one ofSubtype)
  map_mul' _ _ := Subtype.ext (map_mul ofSubtype _ _)

lemma incl_injective (D : Finset F) : Function.Injective (incl D) :=
  fun _ _ h => Subtype.ext (ofSubtype_injective (congrArg Subtype.val h))

lemma incl_mono {D : Finset F} (sub : D ⊆ B) (v : alternatingGroup (↥D)) :
    ∃ u : alternatingGroup (↥B), incl B u = incl D v := by
  have s : (incl D v).val.support ⊆ B := by
    change (ofSubtype v.val).support ⊆ B
    rw [support_ofSubtype]
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact sub y.property
  obtain ⟨u,e⟩ := restrict_inside s
  have ev := mem_alternatingGroup.mp (incl D v).property
  rw [←e,sign_ofSubtype] at ev
  exact ⟨⟨u,mem_alternatingGroup.mpr (by convert ev using 3)⟩,Subtype.ext e⟩

variable {E : Type} [Fintype E] [DecidableEq E] {H : Subgroup (Perm E)}
  {π : H →* alternatingGroup F}

/-- The image of the point stabilizer, regarded as a subgroup of permutations. -/
def station (π : H →* alternatingGroup F) (x : E) : Subgroup (Perm F) where
  carrier := {p | ∃ g : H, g.val x=x ∧ (π g).val=p}
  one_mem' := ⟨1,rfl,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a*b,by rw [Subgroup.coe_mul,Perm.mul_apply,hb,ha],by simp⟩
  inv_mem' := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a⁻¹,a.val.injective (by rw [Subgroup.coe_inv,apply_inv_self,ha]),by simp⟩

omit [DecidableEq E] in
lemma station_card (surj : Function.Surjective π) [Nontrivial F] (x : E) :
    (Fintype.card F).factorial ≤
      2*Fintype.card E*Fintype.card ((station π x : Subgroup (Perm F)) : Set (Perm F)) := by
  choose g proj using surj
  let f (p : alternatingGroup F) := (g p).val x
  rw [←Fintype.card_perm,←two_mul_card_alternatingGroup,mul_assoc]
  apply Nat.mul_le_mul_left
  apply fiber_count f
  intro i q
  let X := {v // f v=i}
  have mem (a : X) : (q.val⁻¹*a.val).val ∈ station π x := by
    refine ⟨(g q.val)⁻¹*(g a.val),?_,by simp only [map_mul,map_inv,proj]⟩
    have e : (g a.val).val x = (g q.val).val x := a.property.trans q.property.symm
    rw [Subgroup.coe_mul,Subgroup.coe_inv,Perm.mul_apply,e,inv_apply_self]
  let z (a : X) : (station π x : Set (Perm F)) := ⟨_,mem a⟩
  apply le_trans (b:=Fintype.card X)
  · exact le_of_eq (congrArg (@Fintype.card X) (Subsingleton.elim _ _))
  apply Fintype.card_le_of_injective z
  intro a b h
  have e := congrArg Subtype.val h
  have k : q.val⁻¹*a.val = q.val⁻¹*b.val := Subtype.ext e
  exact Subtype.ext (mul_left_cancel k)

omit [DecidableEq E] in
lemma station_large (width : 1000*bits (Fintype.card E) ≤ Fintype.card F)
    (p : 2 ≤ bits (Fintype.card E)) (surj : Function.Surjective π) (x : E) :
    ∃ D : Finset F, 99*Fintype.card F ≤ 100*D.card ∧
      ∀ u : alternatingGroup (↥D), ∃ g : H, π g = incl D u ∧ g.val x=x := by
  letI : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨D,h,c⟩ := index_section width (station_card surj x) p
  rw [Subgroup.closure_eq] at c
  refine ⟨D,h,fun u => ?_⟩
  have m : ofSubtype u.val ∈ station π x := c u.property
  obtain ⟨g,a,b⟩ := m
  exact ⟨g,Subtype.ext b,a⟩

end
end DFA.DiameterProof.Cubic
