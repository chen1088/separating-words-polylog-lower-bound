import SWP.Foundations.Mathlib.Groups
import SWP.S08OrbitComparisons.Classical.RootAutoReadings

/-! # Schreier and odd order in terms of the derived series of a group -/
namespace SWP.RootCitations.Appendix

open scoped commutatorElement
open SWP.PositiveWalk SWP.SimpleQuotients SWP.ClassicalGeometry
variable {n : Nat} {T : FinGroup n}

private theorem inverse_number (f : MulAut (Carrier T)) {g : Fin n → Fin n}
    (inv : Projective.Inverses (Carrier.number f) g) :
    Carrier.number f⁻¹ = g := by
  funext i
  apply congrArg Carrier.val (a₂ := (⟨g i⟩ : Carrier T))
  apply f.injective
  exact Carrier.of_val ((congrArg Carrier.val (f.apply_symm_apply ⟨i⟩)).trans (inv.1 i).symm)

/-- Each represented automorphism belongs to the corresponding term
of the ordinary derived series. -/
theorem derived_auto {r : Nat} {f : Fin n → Fin n} (d : Projective.Derived T r f) :
    ∃ a ∈ Subgroup.derivedSeries (MulAut (Carrier T)) r, Carrier.number a = f := by
  induction d with
  | start h =>
    obtain ⟨⟨g,left,right⟩,mul⟩ := h
    have a : Outer.Auto T _ :=
      ⟨mul,fun i j eq => (right i).symm.trans ((congrArg g eq).trans (right j)),
        fun i => ⟨g i,left i⟩⟩
    exact ⟨Carrier.ofAuto a,Subgroup.mem_top _,rfl⟩
  | one h => exact ⟨1,Subgroup.one_mem _,(funext h).symm⟩
  | mul _ _ e ih jh =>
    obtain ⟨a,ha,rfl⟩ := ih
    obtain ⟨b,hb,rfl⟩ := jh
    exact ⟨a*b,Subgroup.mul_mem _ ha hb,(funext e).symm⟩
  | comm _ _ u v e ih jh =>
    obtain ⟨a,ha,rfl⟩ := ih
    obtain ⟨b,hb,rfl⟩ := jh
    refine ⟨⁅a,b⁆,Subgroup.commutator_mem_commutator ha hb,?_⟩
    rw [← inverse_number a u,← inverse_number b v] at e
    exact (funext e).symm

theorem inner_normal (T : FinGroup n) :
    (MulAut.conj : Carrier T →* MulAut (Carrier T)).range.Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ f
  exact ⟨f x,(Carrier.inner_conjugate f x).symm⟩

attribute [local instance] inner_normal

/-- A.4 for the quotient of the automorphism group by its inner subgroup. -/
def OuterSolvable := ∀ {n} (T : FinGroup n), NonabelianSimple T →
  Group.IsSolvable (MulAut (Carrier T) ⧸ (MulAut.conj : Carrier T →* MulAut (Carrier T)).range)

theorem OuterSolvable.schreier (h : OuterSolvable) : Projective.Schreier := by
  intro n T simple
  let H := (MulAut.conj : Carrier T →* MulAut (Carrier T)).range
  obtain ⟨k,hk⟩ := (h T simple).solvable
  have sub := (Subgroup.map_derivedSeries_le_derivedSeries (QuotientGroup.mk' H) k).trans hk.le
  have ker := (Subgroup.map_eq_bot_iff _).mp (le_bot_iff.mp sub)
  rw [QuotientGroup.ker_mk'] at ker
  refine ⟨k,?_⟩
  intro f mem
  obtain ⟨a,ha,rfl⟩ := derived_auto mem
  obtain ⟨y,rfl⟩ := ker ha
  exact ⟨y.val,fun _ => rfl⟩

/-- A.5 for every group of odd order. -/
def OddOrder := ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G

theorem OddOrder.even (odd : OddOrder)
    (ore : ∀ {n} (T : FinGroup n), NonabelianSimple T → Mixed.Ore T)
    (T : FinGroup n) (simple : NonabelianSimple T) : 2 ∣ n := by
  by_contra h
  have oddn := Nat.not_even_iff_odd.mp (fun e => h (even_iff_two_dvd.mp e))
  have sol := odd (Carrier T) (by rwa [Carrier.card])
  obtain ⟨x,y,ne⟩ := simple.1
  have nontriv : Nontrivial (Carrier T) :=
    ⟨⟨T.mul x y⟩,⟨T.mul y x⟩,fun e => ne (congrArg Carrier.val e)⟩
  apply (Group.IsSolvable.commutator_lt_top_of_nontrivial (Carrier T)).not_ge
  intro z _
  obtain ⟨i,j,eq⟩ := ore T simple z.val
  have e : ⁅(⟨i⟩ : Carrier T), (⟨j⟩ : Carrier T)⁆ = z := Carrier.of_val eq
  rw [← e]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end SWP.RootCitations.Appendix
