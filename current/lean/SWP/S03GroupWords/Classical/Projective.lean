import SWP.S03GroupWords.Classical.ProjectiveSmall

/-! # Nonabelian simplicity of the projective image -/
namespace SWP.Projective
open SWP.PositiveWalk SWP.Pairing
open SWP.Restriction SWP.Nonabelian
open SWP.CosetWords (Whole)
variable {R : Type} [Field R] {a n b e m : Nat} {G : FinGroup n} {T : FinGroup m}
  {U P : Fin n → Prop} {π : Fin n → Fin m} {x z : Fin n} {L : Fin n → Mat R b} {W : Vec R b → Prop}
  {u v w : Vec R b}

theorem nontrivial (H : Nonabelian.Projective G U L T π)
    (S : Source G U L) (irr : Irreducible L U) : Active T Whole := by
  rcases Counting.casesOf (fun g => g ≠ T.one) with ⟨g,ne⟩|all
  · exact ⟨g,trivial,ne⟩
  let i : Fin b := ⟨0,Nat.lt_of_lt_of_le (by decide) S.size⟩
  let j : Fin b := ⟨1,Nat.lt_of_lt_of_le (by decide) S.size⟩
  have ne : i ≠ j := fun e => Nat.noConfusion (congrArg Fin.val e : (0:Nat) = 1)
  let W := fun v : Vec R b => v i = 0
  have modW : Module L U W := by
    refine ⟨⟨rfl,fun e h => (e i).symm.trans h,?_⟩,?_⟩
    · intro v w s hv hw
      unfold W at *
      rw [combine,hv,hw,mul_zero,add_zero]
    intro x hx v hv
    obtain ⟨c,p⟩ := (H.kernel x hx).mp (Decidable.byContradiction (all _))
    exact (p v i).trans ((congrArg (fun z => c*z) hv).trans (mul_zero _))
  have live : Live W :=
    ⟨unit j,unit_ne ne,fun z => zero_ne_one ((z j).symm.trans (unit_eq j))⟩
  exact (irr _ modW live (unit i) (fun e => zero_ne_one (e.symm.trans (unit_eq i)))).elim

variable [DecidableEq R]

theorem simple (H : Nonabelian.Projective G U L T π)
    (S : Source G U L) (eigen : ∀ x, U x → HasEigen (L x)) (irr : Irreducible L U)
    (sch : Schreier) : SimpleQuotients.NonabelianSimple T := by
  obtain ⟨f,a,_⟩ := Minimal.select (Section.normal_self (CosetWords.whole_subgroup T))
    (nontrivial H S irr)
  obtain ⟨K,g,p,u,hom⟩ := Section.subgroup a.normal.group
  have hs := image_simple H S eigen irr a u hom
  have inner := by_inner a.full_normal u hom sch hs (perfect H S)
  exact no_others a (fun x => inner_only H S eigen irr a.full_normal a.live x (inner x))
    (nonabelian H S eigen irr a.full_normal a.live)

/-- Lemma 3.24. The external group-theoretic input is exactly the
derived-series form of the Schreier conjecture (A.4). -/
theorem constituent_simple {H : Ambient G R 64 e} {Δ : Mat R 64 → R}
    (W : Constituent.Quot H b) (full : Full H) (det : Volume Δ)
    (lin : ∀ p, P p → Linear (H.act p)) (L : Fin n → Mat R b)
    (act : ∀ x, Constituent.Group H Δ P x → Constituent.Acts W x (L x))
    (eigen : ∀ x, Constituent.Group H Δ P x → HasEigen (L x))
    (irr : Irreducible L (Constituent.Group H Δ P))
    (live : ∃ x, Constituent.Group H Δ P x ∧ ∃ w, ¬Rank.FixedBy (L x) w)
    (Q : Nonabelian.Projective G (Constituent.Group H Δ P) L T π)
    (sch : Schreier) : SimpleQuotients.NonabelianSimple T :=
  simple Q (source W full det lin act live) eigen irr sch

end SWP.Projective
