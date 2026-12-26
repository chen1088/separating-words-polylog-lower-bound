import SWP.S08OrbitComparisons.Classical.RootAutoReadings

/-! # From the finite classical model to the high-rank probe construction -/
namespace SWP.ClassicalGeometry

open SWP.PositiveWalk
open SWP.Pairing (Vec Mat Ambient Kind)
variable {R : Type} [Field R] {b d h l m n t q p r u : Nat}

open SWP.ClassicalData (Presentation Inclusion)
open SWP.LinearSeries (natural)

/-- The classical presentation on the matrix field, which may differ
from the field parameter in the classification list. The first 128
coordinates consist of the designated 64 pairs. -/
inductive Realized (T : FinGroup m) (r q : Nat) : Prop where
  | model {d h l n b : Nat} {G : FinGroup n} {H : FinGroup d} {π : Fin n → Fin d}
      {ρ : Fin n → Fin m} {R : Type} [Field R] [Fintype R]
      {F : FinGroup l} {A : Ambient F R 64 (h+h+b)} {L : Fin l → Prop} {τ : Fin l → Fin m}
      {σ : R → R} {kind : Kind} {form : Vec R (h+h+b) → Vec R (h+h+b) → R}
      {ι : Fin l → Fin n} {X : Fin n → Mat R (128+(h+h+b))}
      (P : Natural A L T τ σ kind form) (cmp : Offered.Comparison A L T τ)
      (classes : ClassNumber T r q)
      (std : Standard G X) (Q : ProjectiveData G H π T ρ X (Fintype.card R))
      (I : Inclusion F L τ G H π ρ ι) (inc : ∀ g, L g → X (ι g) = natural A g)
      (type : Shape r q (128+(h+h+b)) (Fintype.card R)) (big : 2 ≤ q) : Realized T r q

theorem Realized.large {T : FinGroup m} (x : Realized T r q)
    (width : ∀ {m} (T : FinGroup m), SimpleQuotients.NonabelianSimple T → NormalSubsetWidth T u)
    (sch : Projective.Schreier) :
    ∃ Q, 2 ≤ Q ∧ Q ≤ q^2 ∧ ModelProbes.Large T r Q u (120*u) := by
  classical
  cases x with
  | @model d h l n b G H π ρ R _ _ F A L τ σ kind form ι X
      P cmp classes std Q I inc type big =>
    obtain ⟨field,degree⟩ := type.parameter_le big
    have high : 9 ≤ r := by
      have size := P.rank
      unfold Shape at type
      omega
    obtain ⟨card,_,rank⟩ := type.bounds high big
    have bounds := classes.readings Q.simple field (big.trans field) degree
    have rep := Q.group.rep
    obtain ⟨J,tests⟩ := std.action.tests rep
    have M : Presentation G H π T ρ X J (Fintype.card R) :=
      ⟨Q.group,Q.simple,Q.surj,Q.kernel,fun z _ => tests.member z,tests.full⟩
    obtain ⟨t,B,basis⟩ := std.basis rep
    have abs := std.action.absolute rep Q.group.epi.ker Q.soluble (AlgebraicClosure R)
    obtain ⟨pairs,small⟩ := std.residual
    obtain ⟨s,cycles⟩ := pairs.complement rfl small P.rank rep
    obtain ⟨p,ch,pp,pq,le,_⟩ := characteristic R
    obtain ⟨label,alpha,onto⟩ := labels R
    refine ⟨_,Nat.le_trans pp le,card,.setup (P.supply cmp bounds width sch alpha) M I
      basis onto abs ?_ cycles (P.support inc) ch pp pq le (by omega)⟩
    exact LinearSeries.has_eigen (by omega)

end SWP.ClassicalGeometry
