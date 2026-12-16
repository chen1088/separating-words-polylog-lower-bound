import DFA.OrbitIndex
import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# One or two rows of conjugate elements
-/

/-! A single conjugacy class suffices, as do the (at most two)
cosets of the squares of the multiplicative group of a finite field. -/
namespace DFA.Verification
noncomputable section
open Classical Function Subgroup
variable {G : Type} [Group G] [Fintype G] {m : ℕ}

theorem single_row (A : Subgroup G) (order : Fintype.card A=m) (big : 1<m)
    (same : ∀ u v : A, u≠1 → v≠1 → IsConj u.val v.val) : HasRows G m := by
  let D := {a : A // a ≠ 1}
  let e := (Equiv.uniqueProd (Fin (Fintype.card D)) (Fin 1)).trans (Fintype.equivFin D).symm
  have h := Fintype.card_congr (Equiv.optionSubtypeNe (1:A))
  rw [Fintype.card_option] at h
  have pos : 0<Fintype.card D := by unfold D; omega
  refine ⟨A,order,1,Fintype.card D,by decide,by decide,pos,⟨e,?_⟩⟩
  intro i j k
  exact same _ _ (e (i,j)).property (e (i,k)).property

lemma quotient_fst {U : Type} [Group U] (C : Subgroup U) (u : U ⧸ C) (a : C) :
    QuotientGroup.mk ((groupEquivQuotientProdSubgroup (s:=C)).symm (u,a))=u := by
  exact congrArg Prod.fst ((groupEquivQuotientProdSubgroup (s:=C)).apply_symm_apply (u,a))

theorem coset_rows (A : Subgroup G) (order : Fintype.card A=m)
    {U : Type} [Group U] [Fintype U] (e : U ≃ {a : A // a≠1})
    (C : Subgroup U) (small : C.index≤2)
    (same : ∀ u v, u⁻¹*v∈C → IsConj (e u).val.val (e v).val.val) : HasRows G m := by
  let u := (Fintype.equivFin (U ⧸ C)).symm
  let a := (Fintype.equivFin C).symm
  let r := (u.prodCongr a).trans ((groupEquivQuotientProdSubgroup (s:=C)).symm.trans e)
  rw [index_eq_card,Nat.card_eq_fintype_card] at small
  refine ⟨A,order,_,_,Fintype.card_pos,small,Fintype.card_pos,⟨r,?_⟩⟩
  intro i j k
  exact same _ _ (QuotientGroup.eq.mp
    ((quotient_fst C (u i) (a j)).trans (quotient_fst C (u i) (a k)).symm))

variable (K : Type) [Field K] [Fintype K]

theorem square_index : (powMonoidHom (α:=Kˣ) 2).range.index ≤ 2 := by
  let q := powMonoidHom (α:=Kˣ) 2
  have size : Nat.card q.ker ≤ 2 := by
    let S : Finset K := {1,-1}
    have h (a : q.ker) : (a.val:K)∈S := by
      have p : (a.val:K)^2=1 := by
        have f : a.val^2=1 := MonoidHom.mem_ker.mp a.property
        simpa using congrArg (fun t : Kˣ => (t:K)) f
      simpa [S] using sq_eq_one_iff.mp p
    let f : q.ker → S := fun x => ⟨_,h x⟩
    have inj : Injective f := fun _ _ e => Subtype.ext (Units.ext (congrArg Subtype.val e))
    apply (Nat.card_le_card_of_injective f inj).trans
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have eq := q.ker.index_mul_card
  rw [index_ker, Nat.mul_comm] at eq
  exact (Nat.le_of_mul_le_mul_right ((q.range.index_mul_card).le.trans eq.ge)
    (Nat.card_pos (α:=q.range))).trans size

end
end DFA.Verification

/-! A parameterized root group in which rescaling by any nonzero
square gives a conjugate. -/
namespace DFA.Verification
noncomputable section
open Classical Function
variable {G : Type} [Group G] [Fintype G] {A : Subgroup G}
  {K : Type} [Field K] [Fintype K]

def rootUnits (e : K ≃ A) (h : e 0=1) : Kˣ ≃ {a : A // a≠1} := by
  let f := fun u : Kˣ => (⟨e u,fun a => u.ne_zero (e.injective (a.trans h.symm))⟩ :
    {a : A // a≠1})
  apply Equiv.ofBijective f
  constructor
  · exact fun _ _ same => Units.ext (e.injective (congrArg Subtype.val same))
  rintro ⟨a,ne⟩
  obtain ⟨x,rfl⟩ := e.surjective a
  have nz : x≠0 := fun t => ne ((congrArg e t).trans h)
  exact ⟨Units.mk0 x nz,rfl⟩

lemma square_rows (e : K ≃ A) (h : e 0=1)
    (conj : ∀ a : K, ∀ t : Kˣ, IsConj (e a).val (e (a*(t:K)^2)).val) :
    HasRows G (Fintype.card K) := by
  apply coset_rows A (Fintype.card_congr e).symm (rootUnits e h) _ (square_index K)
  intro u v hu
  obtain ⟨t,eq⟩ := hu
  have z : u*t^2=v := by
    change t^2=u⁻¹*v at eq
    rw [eq,mul_inv_cancel_left]
  rw [←z]
  change IsConj (e (u:K)).val (e ((↑(u*t^2)):K)).val
  rw [Units.val_mul,Units.val_pow_eq_pow_val]
  exact conj _ t

end
end DFA.Verification

/-! Conjugation by elementary matrices acts on a column by row
operations. In dimension at least two all nonzero columns are linked. -/
namespace DFA.Verification
noncomputable section
open Classical Function Finset
variable {G I K : Type} [Group G] [Field K] [Fintype I] [DecidableEq I]
  {f : (I → K) → G}

def Shears (f : (I → K) → G) :=
  ∀ (i j : I), i≠j → ∀ x : I → K, ∀ t : K,
    IsConj (f x) (f (update x i (x i+t*x j)))

omit [Fintype I] in
lemma Shears.change (h : Shears f) {x : I → K} {j : I} (nz : x j ≠ 0)
    (i : I) (ne : i≠j) (v : K) :
    IsConj (f x) (f (update x i v)) := by
  have e := h i j ne x ((v-x i)/x j)
  rwa [div_mul_cancel₀ _ nz,add_sub_cancel] at e

omit [Fintype I] in
lemma Shears.agree (h : Shears f) {x y : I → K} {j : I}
    (nz : x j ≠ 0) (s : Finset I) (outside : j∉s) (eq : ∀ i∉s, x i=y i) :
    IsConj (f x) (f y) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [show x=y from funext (fun i => eq i (by simp))]
  | @insert i s fresh ih =>
    have e := not_or.mp (mt mem_insert.mpr outside)
    apply (h.change nz i (Ne.symm e.1) (y i)).trans
    apply ih _ e.2
    · intro k hk
      by_cases a : k=i
      · rw [a,update_self]
      rw [update_of_ne a]
      exact eq _ (by simp [a,hk])
    · rwa [update_of_ne e.1]

lemma Shears.all_ones [Nontrivial I] (h : Shears f) {x : I → K} (nz : x≠0) :
    IsConj (f x) (f (fun _ => 1)) := by
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! all
    exact nz (funext all)
  obtain ⟨k,hk⟩ := exists_ne j
  let y := update (fun _ : I => (1:K)) j (x j)
  have e : IsConj (f x) (f y) := by
    apply h.agree hj (univ.erase j) (by simp)
    intro i hi
    have ij : i=j := by simpa using hi
    simp [y,ij]
  apply e.trans
  have a : y k≠0 := by simp [y,hk]
  have v := h.change a j hk.symm 1
  simpa [y] using v

theorem column_rows [Nontrivial I] [Fintype K] [Fintype G] (A : Subgroup G)
    (e : (I → K) ≃ A) (z : e 0=1) (h : Shears (fun a => (e a).val)) :
    HasRows G ((Fintype.card K)^(Fintype.card I)) := by
  have ord := (Fintype.card_congr e).symm
  rw [Fintype.card_fun] at ord
  apply single_row A ord
  · rw [← Fintype.card_fun]
    exact Fintype.one_lt_card
  intro a b u v
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := e.surjective b
  exact (h.all_ones (show x≠0 from fun p => u (p.symm ▸ z))).trans
    (h.all_ones (show y≠0 from fun p => v (p.symm ▸ z))).symm

end
end DFA.Verification

/-! The affine line subgroup used for the Suzuki groups. -/
namespace DFA.Verification
noncomputable section
open Classical Function SemidirectProduct

def scalarAction (K : Type) [Field K] : Kˣ →* MulAut (Multiplicative K) where
  toFun u := AddEquiv.toMultiplicative (DistribMulAction.toAddAut Kˣ K u)
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl

def AffineBlock (G : Type) [Group G] (q : ℕ) : Prop :=
  ∃ K : Type, ∃ (_ : Field K) (_ : Fintype K), Fintype.card K=q ∧
    ∃ p : (Multiplicative K ⋊[scalarAction K] Kˣ) →* G, Injective p

theorem AffineBlock.rows {G : Type} [Group G] [Fintype G] {q : ℕ}
    (h : AffineBlock G q) : HasRows G q := by
  obtain ⟨K,_,_,rfl,p,inj⟩ := h
  have good : Injective (p.comp inl) := inj.comp inl_injective
  let e := MonoidHom.ofInjective good
  apply square_rows (Multiplicative.ofAdd.trans e.toEquiv) (map_one e)
  intro a u
  have w : scalarAction K (u^2) (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd (a*(u:K)^2) := by
    change Multiplicative.ofAdd ((↑(u^2):K)*a) = _
    rw [Units.val_pow_eq_pow_val,mul_comm]
  apply isConj_iff.mpr
  refine ⟨p (inr (u^2)),?_⟩
  change _ * p (inl (Multiplicative.ofAdd a)) * _ = p (inl (Multiplicative.ofAdd (a*(u:K)^2)))
  rw [← w,inl_aut,map_mul,map_mul,map_inv,map_inv]

end
end DFA.Verification
