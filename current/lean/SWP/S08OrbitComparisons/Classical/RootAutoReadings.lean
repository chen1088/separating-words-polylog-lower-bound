import SWP.S08OrbitComparisons.Classical.RootOuterCopies
import SWP.S06FactorActions.Dictionaries.RootProjectiveInversion

/-! # The full automorphism group of a numbered finite group -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Ambient Kind)
variable {R : Type} [Field R] {a b d e h l m q p r u : Nat}

section
open SWP.Outer (Auto)
variable {T : FinGroup m}

/-- The indices of a numbered group, with the given multiplication. -/
structure Carrier (T : FinGroup m) where
  val : Fin m

namespace Carrier

theorem of_val {x y : Carrier T} (eq : x.val = y.val) : x = y := by
  cases x
  cases y
  exact congrArg mk eq

instance : Group (Carrier T) where
  one := ⟨T.one⟩
  inv x := ⟨T.inv x.val⟩
  mul x y := ⟨T.mul x.val y.val⟩
  one_mul _ := of_val (T.one_mul _)
  mul_one _ := of_val (T.mul_one _)
  mul_assoc _ _ _ := of_val (T.mul_assoc _ _ _)
  inv_mul_cancel _ := of_val (T.inv_mul _)

def index (T : FinGroup m) : Carrier T ≃ Fin m := ⟨val,mk,fun _ => rfl,fun _ => rfl⟩

instance : Fintype (Carrier T) := Fintype.ofEquiv _ (index T).symm

theorem card : Nat.card (Carrier T) = m := by rw [Nat.card_congr (index T),Nat.card_fin]

def number (f : MulAut (Carrier T)) (i : Fin m) := (f ⟨i⟩).val

theorem auto (f : MulAut (Carrier T)) : Auto T (number f) := by
  refine ⟨fun x y => congrArg val (map_mul f ⟨x⟩ ⟨y⟩),?_,?_⟩
  · intro x y eq
    exact congrArg val (f.injective (of_val eq))
  intro x
  obtain ⟨y,eq⟩ := f.surjective ⟨x⟩
  exact ⟨y.val,congrArg val eq⟩

noncomputable def ofAuto {f : Fin m → Fin m} (a : Auto T f) : MulAut (Carrier T) where
  toEquiv := (index T).trans ((Equiv.ofBijective f ⟨fun _ _ => a.inj _ _,a.onto⟩).trans
    (index T).symm)
  map_mul' _ _ := of_val (a.mul _ _)

theorem number_inj : Function.Injective (number (T:=T)) := by
  intro f g h
  exact MulEquiv.ext fun x => of_val (congrFun h x.val)

theorem finiteAut (T : FinGroup m) : Finite (MulAut (Carrier T)) :=
  Finite.of_injective number number_inj

end Carrier

/-! ## The inner action and its trivial centralizer -/

namespace Carrier

theorem inner_injective (simple : SimpleQuotients.NonabelianSimple T) :
    Function.Injective (MulAut.conj : Carrier T → MulAut (Carrier T)) := by
  intro x y eq
  apply inv_mul_eq_one.mp
  have h : MulAut.conj (x⁻¹ * y) = 1 := by rw [map_mul,map_inv,eq,inv_mul_cancel]
  apply of_val
  exact Mixed.center simple fun z => congrArg (fun f : MulAut (Carrier T) => (f ⟨z⟩).val) h

theorem inner_conjugate (f : MulAut (Carrier T)) (x) :
    f * MulAut.conj x * f⁻¹ = MulAut.conj (f x) := by
  apply MulEquiv.ext
  intro y
  simp only [MulAut.mul_apply,MulAut.inv_apply,MulAut.conj_apply,map_mul,map_inv,
    MulEquiv.apply_symm_apply]

theorem centralizer (simple : SimpleQuotients.NonabelianSimple T) (f : MulAut (Carrier T))
    (comm : ∀ x, f * MulAut.conj x = MulAut.conj x * f) : f = 1 := by
  apply MulEquiv.ext
  intro x
  apply inner_injective simple
  change MulAut.conj (f x) = MulAut.conj x
  rw [← inner_conjugate,comm,mul_inv_cancel_right]

theorem pull_normal {U : Type} [Group U] (p : Carrier T →* U)
    (N : Subgroup U) [N.Normal] : SimpleQuotients.Normal T (fun i => p ⟨i⟩ ∈ N) := by
  have h (g x : Fin m) (a : p ⟨x⟩ ∈ N) : p ⟨conjugate T g x⟩ ∈ N := by
    change p ((⟨g⟩ : Carrier T) * ⟨x⟩ * (⟨g⟩ : Carrier T)⁻¹) ∈ N
    rw [map_mul,map_mul,map_inv]
    exact Subgroup.Normal.conj_mem _ a _
  refine ⟨⟨?_,?_,?_⟩,fun g x => ⟨fun u => ?_,h g x⟩⟩
  · change p 1 ∈ N
    rw [map_one]
    exact N.one_mem
  · intro x y a b
    change p ((⟨x⟩ : Carrier T) * ⟨y⟩) ∈ N
    rw [map_mul]
    exact N.mul_mem a b
  · intro x a
    change p (⟨x⟩ : Carrier T)⁻¹ ∈ N
    rw [map_inv]
    exact N.inv_mem a
  have a := h (T.inv g) _ u
  rwa [← conjugate_mul,T.inv_mul,conjugate_one] at a

end Carrier

/-! ## The simple socle of the full automorphism group -/

/-- An injective copy of the specified simple group whose image
is normal and lies in every nontrivial normal subgroup. -/
structure SimpleSocle {U : Type} [Group U] (p : Carrier T →* U) : Prop where
  faithful : Function.Injective p
  normal : p.range.Normal
  contained : ∀ (N : Subgroup U), N.Normal → N ≠ ⊥ → p.range ≤ N

theorem Carrier.inner_socle (simple : SimpleQuotients.NonabelianSimple T) :
    SimpleSocle (MulAut.conj : Carrier T →* MulAut (Carrier T)) := by
  have inj := Carrier.inner_injective simple
  refine ⟨inj,⟨?_⟩,?_⟩
  · rintro _ ⟨x,rfl⟩ f
    exact ⟨f x,(Carrier.inner_conjugate f x).symm⟩
  intro N norm nontrivial
  have inner : ∃ i, MulAut.conj (⟨i⟩ : Carrier T) ∈ N ∧ i ≠ T.one := by
    by_contra none
    apply nontrivial
    apply le_bot_iff.mp
    intro f mem
    apply Subgroup.mem_bot.mpr
    apply Carrier.centralizer simple f
    intro x
    have comm : MulAut.conj (f x * x⁻¹) ∈ N := by
      rw [map_mul,← Carrier.inner_conjugate,map_inv,mul_assoc,mul_assoc]
      apply N.mul_mem mem
      rw [← mul_assoc]
      exact norm.conj_mem _ (N.inv_mem mem) _
    have eq : f x * x⁻¹ = 1 := by
      by_contra ne
      exact none ⟨(f x * x⁻¹).val,comm,fun h => ne (Carrier.of_val h)⟩
    have u := Carrier.inner_conjugate f x
    rw [mul_inv_eq_one.mp eq] at u
    exact mul_inv_eq_iff_eq_mul.mp u
  have all := simple.2 _ (Carrier.pull_normal MulAut.conj N) inner
  rintro _ ⟨x,rfl⟩
  exact all x.val

/-- A.16 in terms of numbers of conjugacy classes. Here the specified
simple Chevalley group has absolute rank r and field parameter q. -/
def ClassNumber (T : FinGroup m) (r q : Nat) :=
  ∀ {U : Type} [Group U] [Finite U] (p : Carrier T →* U), SimpleSocle p →
    Nat.card (ConjClasses U) ≤ 100*q^r

/-! ## Specializing the class number bound to the automorphism group -/

/-- Select representatives in the full automorphism group and
express conjugacy as the intertwining identity required for the
coordinate readings. -/
theorem ClassNumber.readings {Q d : Nat} (h : ClassNumber T r q)
    (simple : SimpleQuotients.NonabelianSimple T) (field : q ≤ Q) (big : 2 ≤ Q) (rank : r ≤ d) :
    ∃ s, s ≤ 100*Q^d ∧ ∃ B : Fin s → Fin m → Fin m, Readings.Classes T B := by
  classical
  have := Carrier.finiteAut T
  let U := MulAut (Carrier T)
  have : Finite (ConjClasses U) := Finite.of_surjective _ ConjClasses.mk_surjective
  let _ : Fintype (ConjClasses U) := Fintype.ofFinite _
  have size : Fintype.card (ConjClasses U) ≤ 100*q^r := by
    rw [← Nat.card_eq_fintype_card]
    exact h _ (Carrier.inner_socle simple)
  let e := (Fintype.equivFin (ConjClasses U)).symm
  choose c hc using fun i => ConjClasses.mk_surjective (e i)
  have num := (Nat.pow_le_pow_left field r).trans (Nat.pow_le_pow_right (by omega) rank)
  refine ⟨_,size.trans (Nat.mul_le_mul_left 100 num),fun i => Carrier.number (c i),
    fun i => Carrier.auto _,?_⟩
  intro θ aut
  let a := Carrier.ofAuto aut
  obtain ⟨i,eqa⟩ := e.surjective (ConjClasses.mk a)
  have conj := ConjClasses.mk_eq_mk_iff_isConj.mp ((hc i).trans eqa)
  obtain ⟨f,hf⟩ := isConj_iff.mp conj
  refine ⟨i,Carrier.number f,Carrier.auto _,?_⟩
  intro x
  have eq := (mul_inv_eq_iff_eq_mul.mp hf).symm
  exact congrArg (fun g : MulAut (Carrier T) => Carrier.number g x) eq

end

section
open SWP.Outer (Auto)
open SWP.Pairing (Ambient)
open SWP.Offered (Projection ActsLinearly)
variable {T : FinGroup m} {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}
  {τ : Fin l → Fin m} {g : Fin l} {k c : Nat} {θ : Fin m → Fin m}
variable {f : Fin m → Fin m}
open SWP.Pairing (Full Fixed SolubleOver Isometry)
variable {kind : Kind} {form : Vec R e → Vec R e → R} {σ : R → R} {D : Fin m → Prop}

/-! ## Lemma 8.27 from the class number theorem and the regular action -/

theorem Shape.parameter_le {Q : Nat} (s : Shape r q d Q) (big : 2 ≤ q) :
    q ≤ Q ∧ r ≤ d := by
  have sq : q ≤ q^2 := (pow_one q).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  unfold Shape at s
  omega

/-- The same output automorphism works at every integer time and for
every letter. A.16 is used only for the numerical class count. -/
theorem simultaneous_readings [Fintype R] (simple : SimpleQuotients.NonabelianSimple T)
    (type : Shape r q (128+e) (Fintype.card R)) (big : 2 ≤ q)
    (classes : ClassNumber T r q)
    (p : Projection A L T τ) (lin : ActsLinearly A) (full : Full A)
    (law : kind = .unitary → Fixed σ 1)
    (chain : SolubleOver F L (Isometry A kind σ form))
    (off : Offered.IsOffered A T τ LinearSeries.det D)
    {Y : Fin a → Fin m} (sub : ∀ i, D (Y i)) (k : Nat) :
    ∃ l, l ≤ (k*(Fintype.card R)^(128+e))^263 ∧
      ∃ f : Fin l → Int → Fin a → Fin m, ReadingShift.Representatives T Y k f := by
  obtain ⟨field,rank⟩ := type.parameter_le big
  exact readings_with_classes simple p lin full law chain
    (classes.readings simple field (big.trans field) rank) off sub k

end

end SWP.ClassicalGeometry
