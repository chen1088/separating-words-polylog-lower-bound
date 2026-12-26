import SWP.S05SimpleGroups.GatePolynomial

/-! # Conditional table entries in the order and natural settings -/
namespace SWP.Gate
open SWP.PositiveWalk SWP.Sampling SWP.Counting
variable {n m l b a s t Q D h : Nat} {G : FinGroup n} {F : FinGroup m} {x : Fin m}
  {X : Fin l → Fin n} {Y : Fin a → SignedWord l} {T : Fin m → SignedWord l} {ord : Fin b → Nat}
  {M : ∀ i, FinGroup (ord i)}

open Support (Action)
open SWP.Pure (Alternating)
variable {B : Test l}

/-- Lemma 5.4, order case. The family of models is fixed. The proof
allows any order-bounded simple target, including one outside that family. -/
theorem order (M : ∀ i, FinGroup (ord i)) (big : 2 ≤ Q) (few : b ≤ Q)
    (size : ∀ i, ord i ≤ Q) (simple : SimpleQuotients.NonabelianSimple F) (fit : m ≤ Q)
    (list : a ≤ Q^s) (letters : ∀ i, (Y i).length ≤ t) (table : ∀ i, (T i).length ≤ t)
    (bounded : Bounded t h B) (x : Fin m) :
    ∃ p : SignedWord l, p.length ≤ t*Q^(30*s+251)*4^h ∧
      ∀ n (G : FinGroup n) (X : Fin l → Fin n), Modelled M G →
        SimpleQuotients.NonabelianSimple G → n ≤ Q → (∀ g, ∃ i, val G X Y i = g) →
        (Pass F G X T B → evalWord G X p = val G X T x) ∧
        (¬Pass F G X T B → evalWord G X p = G.one) := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  have cap : m ≤ Q^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans fit (Nat.le_mul_of_pos_right _ pos)
  have src := Source.order (M:=M) simple pos few size letters table
  obtain ⟨p,len,hp⟩ := (uniform src big list cap bounded x).word
  exact ⟨p,len,fun n G X model hs sz cov => hp n G X ⟨model,.inl ⟨hs,sz,cov⟩⟩⟩

/-- Lemma 5.4, natural case. The word works simultaneously in every
degree from five through Q, for any element of the proposed A₅ table. -/
theorem natural {A : Action F 5} (alt : Alternating A) (big : 8 ≤ Q)
    (list : a ≤ Q^s) (letters : ∀ i, (Y i).length ≤ t) (table : ∀ i, (T i).length ≤ t)
    (bounded : Bounded t h B) (x : Fin m) :
    ∃ p : SignedWord l, p.length ≤ t*Q^(30*s+251)*4^h ∧
      ∀ n (G : FinGroup n) (X : Fin l → Fin n) d (D : Action G d),
        5 ≤ d → d ≤ Q → Alternating D → Error.Covers D (val G X Y) →
        (Pass F G X T B → evalWord G X p = val G X T x) ∧
        (¬Pass F G X T B → evalWord G X p = G.one) := by
  obtain ⟨M,model,all⟩ := degrees (Nat.le_trans (by decide) big)
  have src := Source.natural alt (Nat.lt_of_lt_of_le (by decide) big)
    (Nat.le_refl _) model letters table
  have cap : m ≤ Q^2 := Nat.le_trans (Nat.le_of_eq (five_order alt))
    (Nat.le_trans (by decide : 60 ≤ 8^2) (Nat.pow_le_pow_left big _))
  obtain ⟨p,len,hp⟩ := (uniform src (Nat.le_trans (by decide) big) list cap bounded x).word
  refine ⟨p,len,fun n G X d D five le full cov => hp n G X ?_⟩
  exact ⟨all _ _ d D five le full,.inr ⟨d,D,five,le,full,cov⟩⟩

end SWP.Gate
