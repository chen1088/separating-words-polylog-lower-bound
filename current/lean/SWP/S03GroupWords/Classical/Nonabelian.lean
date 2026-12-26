import SWP.S03GroupWords.Classical.Restriction
import SWP.Foundations.SubgroupNumbering

/-! # Small scalar changes and commutation in the projective image -/

namespace SWP.Nonabelian
open SWP.PositiveWalk SWP.Pairing
open SWP.Restriction
variable {R : Type} [Field R] {n b e k m : Nat} {G : FinGroup n} {T : FinGroup m}
  {U P : Fin n → Prop} {M B : Fin m → Prop} {π : Fin n → Fin m} {x y z t : Fin n}
  {L : Fin n → Mat R b}

section
variable [DecidableEq R]

theorem scalar_small {D : Mat R b} (p : IsScalar D) (low : Bound D k) (lt : k < b) :
    ∀ v, Rank.FixedBy D v := by
  obtain ⟨s,h⟩ := p
  obtain ⟨l,le,⟨C⟩⟩ := low
  obtain ⟨w,ker,i,ne⟩ := Rank.null_vector C.coord (Nat.lt_of_le_of_lt le lt)
  have e : s * w i = w i := (h w i).symm.trans ((C.kernel _).mpr ker i)
  have q := mul_left_cancel₀ ne ((mul_comm _ _).trans (e.trans (mul_one _).symm))
  subst s
  exact fun v j => (h _ _).trans (one_mul _)

structure Projective (G : FinGroup n) (U : Fin n → Prop) (L : Fin n → Mat R b)
    (T : FinGroup m) (π : Fin n → Fin m) : Prop where
  onto : Counting.Onto G U T π
  kernel : ∀ x, U x → (π x = T.one ↔ IsScalar (L x))

omit [DecidableEq R] in
theorem Projective.hom (H : Projective G U L T π) : Section.Hom G U T π := H.onto.mul

omit [DecidableEq R] in
theorem Projective.comm (H : Projective G U L T π) (D : Rep G U L) (hx : U x) (hy : U y) :
    π (SimpleQuotients.comm G x y) = SimpleQuotients.comm T (π x) (π y) := by
  rw [SimpleQuotients.comm,H.hom _ _ (D.conj hx hy) (D.inv hy),H.hom.conj D.group hx hy,
    H.hom.inv D.group hy,SimpleQuotients.comm]

theorem unscale (H : Projective G U L T π) (D : Rep G U L) (hx : U x) (hy : U y)
    (small : Bound (L y) k) (lt : k+k < b) (eq : T.mul (π x) (π y) = T.mul (π y) (π x)) :
    Restriction.Commute (L x) (L y) := by
  have p : π (SimpleQuotients.comm G x y) = T.one :=
    (H.comm D hx hy).trans ((SimpleQuotients.comm_one _ _ _).mpr eq)
  have z := (H.kernel _ (D.prod (D.conj hx hy) (D.inv hy))).mp p
  exact commute_of_comm D hx hy (scalar_small z (comm_bound D hx hy small) lt)

end

/-! ## Linear inverse images of projective subgroups -/

def Pull (U : Fin n → Prop) (π : Fin n → Fin m) (M : Fin m → Prop) (x) := U x ∧ M (π x)

theorem Projective.pull (H : Projective G U L T π) (D : Rep G U L)
    (h : FiniteSubgroup T M) : FiniteSubgroup G (Pull U π M) := by
  refine ⟨⟨D.group.1,?_⟩,?_,?_⟩
  · rw [H.hom.one D.group]
    exact h.1
  · rintro a b ⟨ha,p⟩ ⟨hb,q⟩
    exact ⟨D.prod ha hb,by rw [H.onto.mul _ _ ha hb]; exact h.2.1 _ _ p q⟩
  rintro a ⟨ha,p⟩
  exact ⟨D.inv ha,by rw [H.hom.inv D.group ha]; exact h.2.2 _ p⟩

theorem Projective.normal (H : Projective G U L T π) (D : Rep G U L)
    (h : SimpleQuotients.Normal T M) : Normal G U (Pull U π M) := by
  refine ⟨H.pull D h.1,fun p => p.1,?_⟩
  rintro a b ha ⟨hb,p⟩
  exact ⟨D.conj ha hb,by rw [H.hom.conj D.group ha hb]; exact (h.2 _ _).mpr p⟩

theorem Projective.normal_in (H : Projective G U L T π) (D : Rep G U L)
    (h : Section.NormalIn T M B) : Normal G (Pull U π M) (Pull U π B) := by
  refine ⟨H.pull D h.group,fun p => ⟨p.1,h.sub _ p.2⟩,?_⟩
  rintro a b ⟨ha,p⟩ ⟨hb,q⟩
  exact ⟨D.conj ha hb,by rw [H.hom.conj D.group ha hb]; exact h.stable _ p _ q⟩

def Active (T : FinGroup m) (M : Fin m → Prop) := ∃ x, M x ∧ x ≠ T.one

theorem Projective.nonscalar (H : Projective G U L T π) (h : Active T M) :
    Nonscalar L (Pull U π M) := by
  obtain ⟨g,hg,ne⟩ := h
  obtain ⟨x,hx,rfl⟩ := H.onto.surj g
  exact ⟨x,⟨hx,hg⟩,fun p => ne ((H.kernel x hx).mpr p)⟩

theorem witnesses [DecidablePred M] (h : ¬Counting.Abelian T M) :
    ∃ a b, M a ∧ M b ∧ T.mul a b ≠ T.mul b a := by
  let D := fun a b => M a ∧ M b ∧ T.mul a b ≠ T.mul b a
  let _ : DecidablePred (fun a => ∃ b, D a b) := fun _ => Counting.existsDec _
  rcases Counting.casesOf (fun a => ∃ b, D a b) with yes|no
  · exact yes
  exact (h (fun a b p q => Decidable.byContradiction (fun e => no a ⟨b,p,q,e⟩))).elim

section
variable [DecidableEq R]

/-! ## Every nontrivial normal subgroup in the projective image is nonabelian -/

theorem small_central (H : Projective G U L T π) (S : Source G U L)
    (irr : Irreducible L (Pull U π M)) (hz : U z) (e : HasEigen (L z))
    (c : ∀ y, M y → T.mul y (π z) = T.mul (π z) y) (r : Bound (L z) 4) :
    ∀ v, Rank.FixedBy (L z) v := by
  apply scalar_small _ r (Nat.lt_of_lt_of_le (by decide) S.size)
  apply schur irr e
  intro y hy v i
  exact (unscale H S.toRep hy.1 hz r (Nat.lt_of_lt_of_le (by decide) S.size)
    (c _ hy.2) v i).symm

/-- The same argument rules out all nontrivial abelian normal subgroups,
including those not assumed minimal. -/
theorem nonabelian (H : Projective G U L T π) (S : Source G U L)
    (eigen : ∀ x, U x → HasEigen (L x)) (irr : Irreducible L U)
    (h : SimpleQuotients.Normal T M) (act : Active T M) : ¬Counting.Abelian T M := by
  intro ab
  have N := H.normal S.toRep h
  obtain ⟨x,hx,ne⟩ := H.nonscalar act
  have res := irreducible S N irr hx ne (eigen x hx.1)
  apply ne
  apply central_scalar S irr hx.1 (eigen x hx.1)
  intro t ht _ r
  have hz := N.comm hx ht
  exact small_central H S res hz.1 (eigen _ hz.1) (fun y hy => ab y _ hy hz.2)
    (comm_bound S.toRep hx.1 ht r)

/-- Lemma 3.23. Minimality is unnecessary. The projective image is a
finite quotient with kernel exactly the scalar actions. -/
theorem constituent_nonabelian {H : Ambient G R 64 e} {Δ : Mat R 64 → R}
    (W : Constituent.Quot H b) (full : Full H) (det : Volume Δ)
    (lin : ∀ p, P p → Linear (H.act p)) (L : Fin n → Mat R b)
    (act : ∀ x, Constituent.Group H Δ P x → Constituent.Acts W x (L x))
    (eigen : ∀ x, Constituent.Group H Δ P x → HasEigen (L x))
    (irr : Irreducible L (Constituent.Group H Δ P))
    (Q : Projective G (Constituent.Group H Δ P) L T π)
    (h : SimpleQuotients.Normal T M) (active : Active T M) : ¬Counting.Abelian T M := by
  have S := source W full det lin act (live L (Q.nonscalar active) (fun _ t => t.1))
  exact nonabelian Q S eigen irr h active

end

end SWP.Nonabelian
