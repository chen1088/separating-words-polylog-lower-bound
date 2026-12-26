import SWP.S06FactorActions.Models.RootPolarGram

/-! # Absolute irreducibility from the natural classical action -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat)
variable {R : Type} [Field R] {a d e h m n t p u : Nat}
open SWP.Rank (mv)
open SWP.BlockReader (Rep)
variable {G : FinGroup n} {X : Fin n → Mat R (128+e)}

section
open SWP.LinearSeries (flatten flatten_unpack)
variable {P : Polar R (128+e)} {i j : Fin 64}
open SWP.LinearSeries (castVec cast_mv cast_flatten cast_block)
open SWP.ClassicalReader (extend)
variable {N : Fin n → Prop} {E : Type} [Field E] {φ : R → E}

theorem ElementaryIn.cast (h : ElementaryIn X N) (f : SimultaneousLinear.Embedding φ) :
    ElementaryIn (extend φ X) N := by
  intro i j ne t ht
  obtain ⟨x,hx,rfl⟩ := LinearSeries.prime_preimage f ht
  obtain ⟨g,hg,act⟩ := h i j ne x hx
  refine ⟨g,hg,?_⟩
  have eq (v : Vec R (128+e)) :
      mv (LinearSeries.extend φ (X g)) (castVec φ v) = shear e i j (φ x) (castVec φ v) := by
    rw [← flatten_unpack (d:=64) (e:=e) v,← cast_mv f,act,cast_flatten,
      cast_block f,cast_flatten,shear_flat]
  intro u
  exact (LinearSeries.agree f (LinearSeries.Linear.mv _) (shear_linear _ _ _ _) eq
    (flatten u)).trans (shear_flat _ _ _ _)

theorem Action.absolute (h : Action G X) (rep : Rep G X) (norm : SimpleQuotients.Normal G N)
    (chain : Pairing.SolubleOver G N (fun _ => True)) (E : Type) [Field E] [Algebra R E] :
    Restriction.Irreducible (extend (algebraMap R E) X) N := by
  have f : SimultaneousLinear.Embedding (algebraMap R E) := ⟨map_zero _,map_one _,map_add _,map_mul _⟩
  obtain ⟨cols,rows⟩ := h.spans rep
  exact irreducible (extension_rep f rep) norm ((h.elementary rep chain).cast f)
    (cols.cast f) rows.cast

end

section
open SWP.Candidates (Unipotent Observation Circuit Exact depth)
open SWP.MatrixReader (Plan)
variable {N : Fin n → Prop} {T : FinGroup m} {ρ : Fin n → Fin m} {S : Fin a → Fin n} {x : Fin m}
  {k : Nat}

/-! ## Lemma 8.29 for the full linear and classical isometry groups -/

/-- Recover all the scalar candidates and both matrices at depth
`46 (u+1)^2 k`. The action supplies the group membership tests. Normality
and solubility are used for the elementary subgroup. The probe input
is any list of unipotent lifts covering one nontrivial class. -/
theorem Action.candidates [Fintype R] [DecidableEq R] (h : Action G X) (rep : Rep G X)
    (norm : SimpleQuotients.Normal G N) (chain : Pairing.SolubleOver G N (fun _ => True))
    (hom : Section.Hom G N T ρ) (kernel : ∀ g, N g → ρ g = T.one → Restriction.IsScalar (X g))
    (simple : Powers.Simple T) (mem : ∀ i, N (S i)) (ne : x ≠ T.one)
    (probes : ∀ g, ∃ i, ρ (S i) = conjugate T g x)
    (src : ∀ i, Unipotent (X (S i))) (width : Fintype.card R ≤ 2^k)
    (base : Fin (128+e)) (fit : 128+e ≤ 2^u) :
    ∃ J, Detects G X J ∧ ∃ bits : R → Fin k → Bool, CosetReader.Separates bits ∧
    ∃ P : ∀ j, Plan (X ∘ S) j,
      Circuit (Observation.bits (X:=X ∘ S) bits) P base J (fun o => o.Y) (depth 0 k u) ∧
      ∀ o, Exact P base J (Observation.input base src o) := by
  classical
  obtain ⟨J,tests⟩ := h.tests rep
  obtain ⟨_,alpha,onto⟩ := labels R
  have f := (LinearSeries.closure_data R).1
  have p := extension_rep f rep
  have a := h.absolute rep norm chain (AlgebraicClosure R)
  obtain ⟨bits,sep,P,hP⟩ := Candidates.matrix_candidates (X:=X ∘ S)
    alpha onto width base fit f ⟨norm.1,p.act_one,fun _ _ => p.product _ _⟩
    hom mem simple ne probes (fun g m k => ClassicalReader.cast_scalar f (kernel g m k))
    a (fun _ _ _ => rfl) (fun B _ => LinearSeries.has_eigen (by omega) B) src
  exact ⟨J,tests,bits,sep,P,hP J⟩

end

end SWP.ClassicalGeometry
