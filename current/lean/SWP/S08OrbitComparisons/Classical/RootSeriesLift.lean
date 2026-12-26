import SWP.S06FactorActions.Models.RootOrthogonalPair

/-! # Lemma 8.25 from the numerical outer orders of the four series -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Kind)
variable {R : Type} [Field R] {a b d h l m n t q p r u : Nat}
variable {T : FinGroup m}
open scoped commutatorElement
open SWP.LinearSeries (lift)
variable [Fintype R] {J K : Subgroup (LinearGroup R (128+(h+h+b)))} {k : Kind}
variable (series : Series R h b r q k J K) (proj : ImageMap K T)
  (simple : SimpleQuotients.NonabelianSimple T) (big : 2 ≤ q) (high : 160 ≤ 128+(h+h+b))
  (idx : K.relIndex J = indexSize q (Fintype.card R) k) (witt : WittExtension)
  (upper : OrderBound R T r q b k) (u : LinearGroup R (128+(h+h+b)) ≃ Fin l)

section

include series simple big idx witt upper

theorem Series.comparison :
    Offered.Comparison (spaceAction u) (inside u K) T (quotientMap u proj) := by
  cases series with
  | linear => exact linear_comparison proj simple idx upper u
  | symplectic P D _ ft _ small =>
    exact symplectic_comparison D ft small proj simple (witt.planes D.first) idx upper u
  | unitary q P D _ ft size power small =>
    exact unitary_comparison D ft big size power small proj simple (witt.planes D.first) idx upper u
  | orthogonal P D onQ _ anis =>
    by_cases small : b = 1
    · exact odd_comparison D onQ small proj simple (witt.planes D.first) idx upper u
    exact even_comparison D onQ anis small proj simple (witt.planes D.first) idx upper u

include high proj

/-- The copy is a GL-conjugate inside the classical subgroup, and the
specified projection restricts to an isomorphism onto the offered copy. -/
theorem Series.lift {D : Fin m → Prop}
    (off : Offered.IsOffered (spaceAction u) T (quotientMap u proj) LinearSeries.det D) :
    ∃ g, Offered.Lift (transportGroup u) (Pairing.Copy (spaceAction u) Pairing.Prime)
      (inside u K) (quotientMap u proj) D g := by
  classical
  obtain ⟨σ,form,a⟩ := series.natural proj simple high u
  have comp : Pairing.Compatible form := fun _ _ _ _ x y => by rw [funext x,funext y]
  exact Offered.classical_lift a.proj high a.full LinearSeries.volume comp a.law a.chain
    (series.comparison proj simple big idx witt upper u) off

theorem Series.model (classes : ClassNumber T r q) : Realized T r q :=
  series.realized proj simple high big idx witt classes
    (fun v => series.comparison proj simple big idx witt upper v)

end

section

/-! ## Uniform interval length for every offered copy -/

include proj series simple big idx witt upper
variable {w : Nat} (classes : ClassNumber T r q)
  (width : ∀ {m} (T : FinGroup m), SimpleQuotients.NonabelianSimple T → NormalSubsetWidth T w)
  (sch : Projective.Schreier)
include high classes width sch

/-- Lemma 8.28. One choice of the exponent works for every interval
and shift. The matrix field can be quadratic over the parameter field. -/
theorem Series.interval {D : Fin m → Prop}
    (off : Offered.IsOffered (spaceAction u) T (quotientMap u proj) LinearSeries.det D)
    (n : Nat) : ReadingInterval.Spells T D n
      ((n*(Fintype.card R)^(128+(h+h+b)))^ReadingInterval.exponent w (120*w)) := by
  classical
  obtain ⟨σ,form,a⟩ := series.natural proj simple high u
  obtain ⟨le,d⟩ := series.shape.parameter_le big
  have bounds := classes.readings simple le (big.trans le) d
  have cmp := series.comparison proj simple big idx witt upper u
  obtain ⟨label,alpha,_⟩ := labels R
  exact (a.supply cmp bounds width sch alpha).movement simple off n

end

section

/-! ## Proposition 6.19 with the actual matrix dimension and field -/

include proj series simple big idx witt upper
variable {w : Nat} (classes : ClassNumber T r q)
  (width : ∀ {m} (T : FinGroup m), SimpleQuotients.NonabelianSimple T → NormalSubsetWidth T w)
  (sch : Projective.Schreier)
include high classes width sch

theorem Series.bounds (ore : Mixed.Ore T) :
    ClassicalData.Admits T ((Fintype.card R)^
      (ClassicalData.exponent w (120*w) * (128+(h+h+b))))
      (ClassicalData.span (Fintype.card R) (128+(h+h+b)) w (120*w)) := by
  classical
  let _ : Finite (LinearGroup R (128+(h+h+b))) := finiteGL
  let u := Finite.equivFin (LinearGroup R (128+(h+h+b)))
  let v := Finite.equivFin J
  obtain ⟨σ,form,a⟩ := series.natural proj simple high u
  obtain ⟨le,d⟩ := series.shape.parameter_le big
  have cmp := series.comparison proj simple big idx witt upper u
  obtain ⟨label,alpha,onto⟩ := labels R
  have P := a.supply cmp (classes.readings simple le (big.trans le) d) width sch alpha
  obtain ⟨j,H,π,Q,ker⟩ := proj.reader series.between simple v
    (idx.le.trans (index_bound big series.shape))
  obtain ⟨ι,I,inc⟩ := inclusion u proj v series.between ker
  have std := series.standard witt v
  have rep := Q.group.rep
  obtain ⟨tests,A⟩ := std.action.tests rep
  have M : ClassicalData.Presentation (transportGroup v) H π T (proj.fromFull v)
      (table v) tests (Fintype.card R) :=
    ⟨Q.group,Q.simple,Q.surj,Q.kernel,fun z _ => A.member z,A.full⟩
  obtain ⟨t,B,basis⟩ := std.basis rep
  have abs := std.action.absolute rep Q.group.epi.ker Q.soluble (AlgebraicClosure R)
  obtain ⟨pairs,small⟩ := std.residual
  obtain ⟨s,cycles⟩ := pairs.complement rfl small high rep
  obtain ⟨p,ch,pp,pq,bnd,_⟩ := characteristic R
  exact ClassicalData.classical_bounds P M I basis onto abs (LinearSeries.has_eigen (by omega))
    ore cycles (a.support inc) ch pp pq bnd

end

end SWP.ClassicalGeometry
