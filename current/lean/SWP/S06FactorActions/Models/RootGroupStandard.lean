import SWP.S08OrbitComparisons.Classical.RootWittMaps

/-! # The standard natural and reader actions in all four series -/
namespace SWP.ClassicalGeometry

open SWP.PositiveWalk
open SWP.Pairing (Kind)
variable {R : Type} [Field R] {a b h l m n q p r u : Nat}
variable {T : FinGroup m}
open scoped commutatorElement
variable [Fintype R] {J K : Subgroup (LinearGroup R (128+(h+h+b)))} {k : Kind}

theorem Series.standard (s : Series R h b r q k J K) (witt : WittExtension)
    (v : J ≃ Fin n) : Standard (transportGroup v) (table v) := by
  cases s with
  | linear small => exact .linear (top_full _) small
  | symplectic P D norm | unitary _ P D norm =>
    exact .form (P.table_full _) D norm (witt.planes D.first) (witt.columns D.first)
  | orthogonal P D onQ =>
    have norm : P.Normalized := by intro f; rw [onQ] at f; contradiction
    exact .form (P.table_full _) D norm (witt.planes D.first) (witt.columns D.first)

theorem Series.natural (s : Series R h b r q k J K) (p : ImageMap K T)
    (simple : SimpleQuotients.NonabelianSimple T) (high : 160 ≤ 128+(h+h+b))
    (u : LinearGroup R (128+(h+h+b)) ≃ Fin l) :
    ∃ σ form, Natural (spaceAction u) (inside u K) T (quotientMap u p) σ k form := by
  have a := s.between
  cases s with
  | linear => exact ⟨_,_,linear_natural u p a simple high⟩
  | symplectic P D _ kind | unitary _ P D _ kind =>
    exact ⟨_,_,form_natural u p kind D.first a simple high⟩
  | orthogonal P D onQ =>
    exact ⟨_,_,form_natural u p (.quadratic onQ) D.first a simple high⟩

theorem Series.realized (s : Series R h b r q k J K) (p : ImageMap K T)
    (simple : SimpleQuotients.NonabelianSimple T) (high : 160 ≤ 128+(h+h+b)) (big : 2 ≤ q)
    (index : K.relIndex J = indexSize q (Fintype.card R) k) (witt : WittExtension)
    (classes : ClassNumber T r q)
    (cmp : ∀ {l} (u : LinearGroup R (128+(h+h+b)) ≃ Fin l),
      Offered.Comparison (spaceAction u) (inside u K) T (quotientMap u p)) :
    Realized T r q := by
  refine p.realized s.between simple (index.le.trans (index_bound big s.shape)) classes
    s.shape big (s.standard witt) ?_ cmp
  intro l u
  obtain ⟨σ,f,z⟩ := s.natural p simple high u
  exact ⟨σ,k,f,z⟩

end SWP.ClassicalGeometry
