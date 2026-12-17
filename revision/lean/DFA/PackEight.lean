import DFA.SingleChart

/-!
# Packing eight-point sets at a fixed radius

A maximal set containing no short triple has fewer than m/16 points.
In every remaining set of at least m/2 points there is a component
with a short triple and at least eight available points.
-/
namespace DFA.DiameterProof.Packing
noncomputable section
open Classical Equiv Perm Sampling Cubic Finset
variable {m u b k : ℕ}

lemma factorial_sparsity (p : 1 ≤ b) (large : 2^(256*b) ≤ m)
    (small : u.factorial ≤ (4*(2^(2*b))^2)^m) : 16*u < m := by
  by_contra! le
  let t := (u+1)/2
  have s : m ≤ 32*t := by unfold t; omega
  have tp : 0 < t := by have := Nat.two_pow_pos (256*b); omega
  have tu : t ≤ u := by unfold t; omega
  have h : (2^(200*b)) ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<32)
    rw [show 32=2^5 by decide,←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 5+200*b≤256*b)).trans (large.trans s)
  have q : t^t ≤ u.factorial := by
    apply (Nat.pow_le_pow_left (by unfold t; omega : t ≤ u+1-t) t).trans
    apply (Nat.pow_sub_le_descFactorial _ _).trans
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos (u-t))).trans_eq
      (Nat.factorial_mul_descFactorial tu)
  have bound := (Nat.pow_le_pow_left h t).trans (q.trans small)
  rw [show 4=2^2 by decide,←pow_mul,←pow_mul,←pow_add,←pow_mul,
    Nat.pow_le_pow_iff_right (by decide : 1<2)] at bound
  have first : (2+2*b*2)*m ≤ 6*b*(32*t) := Nat.mul_le_mul (by omega) s
  nlinarith only [bound,first,Nat.mul_pos p tp]

variable {E : Type} [Fintype E] [DecidableEq E] {P : Set (Perm E)} {V U : Finset E}

def Enough (P : Set (Perm E)) :=
  ∀ U : Finset E, ¬HasTriple P U → 16*U.card < Fintype.card E

lemma enough_of_dense (p : 1 ≤ b) (large : 2^(256*b) ≤ Fintype.card E)
    (d : (Fintype.card E).factorial ≤ (2^(2*b))^Fintype.card E * Fintype.card P) :
    Enough P := fun _ free => factorial_sparsity p large (free_small d free)

lemma maximal_in (P : Set (Perm E)) (V : Finset E) :
    ∃ U ⊆ V, ¬HasTriple P U ∧ ∀ x ∈ V, x ∉ U → HasTriple P (insert x U) := by
  let A := V.powerset.filter fun U => ¬HasTriple P U
  have empty : ∅ ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩
    rintro ⟨g,_,t,s⟩
    have := card_le_card s
    rw [t.card_support,card_empty] at this
    omega
  obtain ⟨U,h,maximal⟩ := exists_max_image A card ⟨_,empty⟩
  obtain ⟨e,free⟩ := mem_filter.mp h
  have sub := mem_powerset.mp e
  refine ⟨_,sub,free,?_⟩
  intro x xv hx
  by_contra bad
  have a := maximal (insert x U) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset xv sub),bad⟩)
  rw [card_insert_of_not_mem hx] at a
  omega

def Tile (P : Set (Perm E)) (D : Finset E) :=
  D.card=8 ∧ ∀ v : alternatingGroup (↥D),
    Sampling.Cost P (8*(2*Fintype.card E^3+8)) (ofSubtype v.val)

lemma tile_of_neighbors {x : E} (hv : x ∈ V) (hx : x ∉ U) (sub : U ⊆ V)
    (free : ¬HasTriple P U) (hit : HasTriple P (insert x U)) :
    ∃ y ∈ U, Linked (Subgroup.closure P) y x ∧
      (8 ≤ (V ∩ blockOf (Subgroup.closure P) y).card → ∃ D ⊆ V, Tile P D) := by
  obtain ⟨g,c,t,s⟩ := hit
  have h : g ∈ Subgroup.closure P := (short_iff g).mpr ⟨8,c⟩
  have a : x ∈ g.support := by
    by_contra ne
    apply free
    refine ⟨g,c,t,fun y hy => ?_⟩
    exact (mem_insert.mp (s hy)).resolve_left (by rintro rfl; exact ne hy)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (g.support.erase x).card by
    rw [card_erase_of_mem a,t.card_support]; decide)
  obtain ⟨ne,w⟩ := mem_erase.mp hy
  refine ⟨y,(mem_insert.mp (s w)).resolve_left ne,support_link t h _ _ w a,?_⟩
  intro n
  have v : g.support ⊆ V ∩ blockOf (Subgroup.closure P) y :=
    fun z hz => mem_inter.mpr ⟨insert_subset hv sub (s hz),
      block_mem.mpr (support_link t h y z w hz)⟩
  obtain ⟨D,gD,e,size⟩ := exists_subsuperset_card_eq v (by rw [t.card_support]; decide) n
  have all : ∀ i ∈ D, ∀ j ∈ D, Linked (Subgroup.closure P) i j :=
    fun _ l _ r => (block_mem.mp (mem_inter.mp (e l)).2).symm.trans
      (block_mem.mp (mem_inter.mp (e r)).2)
  refine ⟨D,e.trans inter_subset_left,size,?_⟩
  intro v
  have z := Alt.cycle_spelling 8 v.val (mem_alternatingGroup.mp v.property)
    ((card_le_univ _).trans_eq ((Fintype.card_coe D).trans size))
  apply (z.project ofSubtype).bind
  rintro _ ⟨u,hu,rfl⟩
  exact component_cycle all (by omega) c t gD hu

theorem one_tile (enough : Enough P) (large : Fintype.card E ≤ 2*V.card) :
    ∃ D ⊆ V, Tile P D := by
  obtain ⟨U,sub,free,more⟩ := maximal_in P V
  by_contra fail
  let N (y) := V ∩ blockOf (Subgroup.closure P) y
  let B (y) := if (N y).card<8 then N y else ∅
  have inc : V \ U ⊆ U.biUnion B := by
    intro x hx
    obtain ⟨v,u⟩ := mem_sdiff.mp hx
    obtain ⟨y,m,e,t⟩ := tile_of_neighbors v u sub free (more x v u)
    have lt : (N y).card<8 := lt_of_not_ge (fun h => fail (t h))
    exact mem_biUnion.mpr ⟨y,m,by rw [show B y=N y from if_pos lt]
                                  exact mem_inter.mpr ⟨v,block_mem.mpr e⟩⟩
  have z : (V \ U).card ≤ 7*U.card := by
    apply ((card_le_card inc).trans card_biUnion_le).trans
    apply le_trans (b:=∑ _ ∈ U, 7)
    · apply sum_le_sum
      intro y _
      unfold B
      split
      · omega
      rw [card_empty]; decide
    simp [mul_comm]
  have := enough _ free
  have := card_sdiff_add_card_eq_card sub
  omega


open Function

lemma Tile.chart {D : Finset E} (t : Tile P D) :
    ∃ a : Eight →* Perm E, Injective a ∧
      ∀ v, Sampling.Cost P (8*(2*Fintype.card E^3+8)) (a v) ∧ ∀ x ∉ D, a v x=x := by
  let e : Fin 8 ≃ ↥D := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,t.1])
  let a := (ofSubtype (p:=(· ∈ D))).comp
    ((Descent.rename e).toMonoidHom.comp (alternatingGroup (Fin 8)).subtype)
  refine ⟨a,ofSubtype_injective.comp ((Descent.rename e).injective.comp Subtype.val_injective),?_⟩
  intro v
  have m : e.permCongr v.val ∈ alternatingGroup (↥D) :=
    mem_alternatingGroup.mpr ((sign_permCongr e _).trans (mem_alternatingGroup.mp v.property))
  exact ⟨t.2 ⟨_,m⟩,fun _ h => ofSubtype_apply_of_not_mem _ h⟩

def Represents (P : Set (Perm E)) (V : Finset E) (k : ℕ) :=
  ∃ a : (Fin k → Eight) →* Perm E, Injective a ∧
    ∀ v, Sampling.Cost P (k*(8*(2*Fintype.card E^3+8))) (a v) ∧ ∀ x ∉ V, a v x=x

lemma Represents.more {D : Finset E} (t : Tile P D) (sub : D ⊆ V)
    (h : Represents P (V \ D) k) : Represents P V (k+1) := by
  obtain ⟨a,ia,ha⟩ := t.chart
  obtain ⟨b,ib,hb⟩ := h
  have dis (v w) : Perm.Disjoint (a v) (b w) := by
    intro x
    by_cases l : x ∈ D
    · exact .inr ((hb w).2 x (fun e => (mem_sdiff.mp e).2 l))
    exact .inl ((ha v).2 x l)
  let tail (v : Fin (k+1) → Eight) := fun j : Fin k => v j.succ
  let f : (Fin (k+1) → Eight) →* Perm E :=
    { toFun := fun v => a (v 0) * b (tail v)
      map_one' := by
        change a 1 * b 1=1
        rw [map_one,map_one,mul_one]
      map_mul' := by
        intro x y
        change a (x 0*y 0)*b (tail x*tail y)=a (x 0)*b (tail x)*(a (y 0)*b (tail y))
        rw [map_mul,map_mul,mul_assoc,mul_assoc,←mul_assoc (a (y 0)),
          (dis _ _).commute.eq,mul_assoc] }
  refine ⟨f,?_,?_⟩
  · apply (injective_iff_map_eq_one f).mpr
    intro v e
    change a (v 0)*b (tail v)=1 at e
    have l : a (v 0)=1 := by
      apply Perm.ext
      intro x
      rcases dis (v 0) (tail v) x with z|z
      · exact z
      have d := DFunLike.congr_fun e x
      rwa [Perm.mul_apply,z] at d
    rw [l,one_mul] at e
    have i := ia (l.trans (map_one a).symm)
    have j := ib (e.trans (map_one b).symm)
    funext z
    cases z using Fin.cases with
    | zero => exact i
    | succ u => exact congrFun j u
  intro v
  refine ⟨((ha (v 0)).1.mul (hb (tail v)).1).weaken (by rw [Nat.succ_mul k,add_comm]),?_⟩
  intro x hx
  change (a (v 0)*b (tail v)) x=x
  rw [Perm.mul_apply,(hb _).2 x (fun m => hx (mem_sdiff.mp m).1),(ha _).2 x (fun e => hx (sub e))]

theorem pack (enough : Enough P) (room : Fintype.card E + 16*k ≤ 2*V.card) :
    Represents P V k := by
  induction k generalizing V with
  | zero =>
    exact ⟨1,fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨.one _ _,fun _ _ => rfl⟩⟩
  | succ k ih =>
    obtain ⟨D,h,t⟩ := one_tile enough (by omega : Fintype.card E ≤ 2*V.card)
    have := card_sdiff_add_card_eq_card h
    have := t.1
    exact Represents.more t h (ih (by omega))

theorem many_small_factors (p : 1 ≤ b) (large : 2^(256*b) ≤ Fintype.card E)
    (d : (Fintype.card E).factorial ≤ (2^(2*b))^Fintype.card E * Fintype.card P)
    (room : 16*k ≤ Fintype.card E) :
    ∃ a : (Fin k → Eight) →* Perm E, Injective a ∧
      ∀ v, Sampling.Cost P (Fintype.card E*(2*Fintype.card E^3+8)) (a v) := by
  obtain ⟨a,inj,h⟩ := pack (V:=univ) (k:=k) (enough_of_dense p large d)
    (by rw [card_univ]; omega)
  exact ⟨a,inj,fun v => (h v).1.weaken (by rw [←mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))⟩

end
end DFA.DiameterProof.Packing
