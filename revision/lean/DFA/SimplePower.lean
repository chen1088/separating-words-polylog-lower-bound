import DFA.Monolith

/-!
# Simple factors of a nonabelian monolith

Take all distinct kernels of maps onto one fixed simple quotient.
Their intersection is characteristic and all their maps are independent.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Sampling Subgroup

variable {G T : Type} [Group G] [Group T]

lemma over [Nontrivial T] (a : Active G)
    (f : monolith G →* T) (onto : Surjective f) : Nonabelian T := by
  by_contra n
  have le : commutator (monolith G) ≤ f.ker := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact show Commute (f x) (f y) from of_not_not fun d => n ⟨_,_,d⟩
  rw [perfect a] at le
  obtain ⟨t,ht⟩ := exists_ne (1 : T)
  obtain ⟨x,rfl⟩ := onto t
  exact ht (MonoidHom.mem_ker.mp (le (mem_top x)))

lemma joint {K : Subgroup (monolith G)}
    (f : monolith G →* T) [Nontrivial T] (onto : Surjective f)
    (le : K ≤ f.ker) (char : ∀ e : MulAut (monolith G), ∀ x ∈ K, e x ∈ K) : K=⊥ := by
  let U := K.map (monolith G).subtype
  have norm : U.Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ g
    exact ⟨_,char (MulAut.conjNormal g) _ hx,rfl⟩
  by_cases z : U=⊥
  · apply Subgroup.map_injective (monolith G).subtype_injective
    rw [Subgroup.map_bot]
    exact z
  obtain ⟨t,ht⟩ := exists_ne (1 : T)
  obtain ⟨x,rfl⟩ := onto t
  obtain ⟨y,hy,e⟩ := contained norm z x.property
  exfalso
  exact ht (MonoidHom.mem_ker.mp (le (show x ∈ K from
    (show y=x from Subtype.ext e) ▸ hy)))

structure Power (G : Type) [Group G] where
  T : Type
  group : Group T
  finite : Fintype T
  simple : IsSimpleGroup T
  nonab : Nonabelian T
  I : Type
  count : Fintype I
  maps : I → monolith G →* T
  onto : ∀ i, Surjective (maps i)
  read : monolith G ≃* (I → T)
  eq : ∀ x i, read x i=maps i x

attribute [instance] Power.group Power.finite Power.simple Power.count
attribute [local instance] Socle.finite_subgroups

theorem simple_power [Fintype G] (a : Active G) : Nonempty (Power G) := by
  let N := monolith G
  haveI : Nontrivial N := (nontrivial_iff_ne_bot _).mpr (active_nontrivial a)
  obtain ⟨T,gr,fin,simpT,f,onto⟩ := Descent.simple_quotient N le_rfl
  have na := over a f onto
  let I := {K : Subgroup N // ∃ g : N →* T, Surjective g ∧ g.ker=K}
  letI : Fintype I := Fintype.ofFinite I
  have all (i : I) : ∃ g : N →* T, Surjective g ∧ g.ker=i.val := i.property
  choose g s k using all
  let p : N →* (I → T) :=
    { toFun := fun x i => g i x
      map_one' := funext fun _ => map_one _
      map_mul' := fun x y => funext fun _ => map_mul _ x y }
  have inj : Injective p := by
    have low (q : N →* T) (hs : Surjective q) : p.ker ≤ q.ker := by
      let i : I := ⟨q.ker,q,hs,rfl⟩
      intro x hx
      have e : q.ker=(g i).ker := (k i).symm
      rw [e]
      exact MonoidHom.mem_ker.mpr (congrFun (MonoidHom.mem_ker.mp hx) i)
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply joint f onto (low f onto)
    intro e x hx
    apply MonoidHom.mem_ker.mpr
    funext i
    exact MonoidHom.mem_ker.mp
      (low ((g i).comp e.toMonoidHom) ((s i).comp e.surjective) hx)
  have sep : Injective fun i => (g i).ker := by
    intro i j h
    exact Subtype.ext ((k i).symm.trans (h.trans (k j)))
  exact ⟨T,gr,fin,simpT,na,I,inferInstance,g,s,
    MulEquiv.ofBijective p ⟨inj,independent_quotients na g s sep⟩,fun _ _ => rfl⟩

end
end DFA.Deep
