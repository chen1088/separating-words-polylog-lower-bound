import DFA.LargeFactors
import Mathlib.GroupTheory.GroupAction.Quotient
import DFA.PrimitiveCheck

/-!
# A lower bound for the index from fixed point counts
-/

/-! A lower bound for the index of a proper subgroup of a simple group
by counting fixed points on its cosets. No minimum degree tables enter. -/
namespace DFA.Verification
noncomputable section
open Classical Function MulAction
variable {G X : Type} [Group G] {A : Subgroup G} {b d : ℕ}

/-- Partition the nonidentity elements of A into b rows of length d.
All elements of a row are conjugate in G. -/
structure ConjugateRows (A : Subgroup G) (b d : ℕ) where
  entry : Fin b × Fin d ≃ {u : A // u ≠ 1}
  same : ∀ i j k, IsConj (entry (i,j)).val.val (entry (i,k)).val.val

lemma ConjugateRows.order (R : ConjugateRows A b d) [Fintype A] :
    Fintype.card A=b*d+1 := by
  have e := Fintype.card_congr
    ((Equiv.optionCongr R.entry).trans (Equiv.optionSubtypeNe (1:A)))
  simpa using e.symm

lemma ConjugateRows.sum (R : ConjugateRows A b d) (p : 0<d) [Fintype A] (f : A → ℕ)
    (same : ∀ u v : A, IsConj u.val v.val → f u=f v) :
    ∃ c, ∑ a : A, f a = f 1 + d*c := by
  let j : Fin d := ⟨0,p⟩
  refine ⟨∑ i : Fin b, f (R.entry (i,j)).val,?_⟩
  rw [← (Equiv.optionSubtypeNe (1:A)).sum_comp f,Fintype.sum_option]
  change f 1 + ∑ a : {u : A // u ≠ 1}, f a.val = _
  rw [← R.entry.sum_comp (fun t => f t.val),Fintype.sum_prod_type,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have eq (k : Fin d) : f (R.entry (i,k)).val=f (R.entry (i,j)).val :=
    same _ _ (R.same i k j)
  simp [eq]

variable [MulAction G X]

def fixedEquiv {a c : A} (g : G) (h : g*a.val=c.val*g) :
    fixedBy X a ≃ fixedBy X c :=
  (MulAction.toPerm g).subtypeEquiv (by
    intro x
    rw [mem_fixedBy,mem_fixedBy]
    change a.val • x = x ↔ c.val • (g • x) = g • x
    rw [← mul_smul,← h,mul_smul]
    exact (show Injective (fun z : X => g • z) from (MulAction.toPerm g).injective).eq_iff.symm)

lemma fewer_orbits [Fintype X] [Fintype (orbitRel.Quotient A X)]
    (faithful : Injective (toPermHom G X)) (x : A) (hx : x≠1) :
    Fintype.card (orbitRel.Quotient A X) < Fintype.card X := by
  apply Fintype.card_lt_of_surjective_not_injective _ Quotient.mk_surjective
  intro inj
  apply hx
  apply Subtype.ext
  apply faithful
  change toPermHom G X x.val=toPermHom G X 1
  rw [map_one]
  apply Equiv.Perm.ext
  intro z
  change x • z=z
  exact inj (Quotient.sound (orbitRel_apply.mpr ⟨x,rfl⟩))

lemma average_gap {i m c : ℕ} (h : i+d*c=m*(b*d+1)) (lt : m < i) : d < i := by
  have p : c < m*b := by
    by_contra! bad
    have le := Nat.mul_le_mul_left d bad
    nlinarith
  have le := Nat.mul_le_mul_left d (show c+1 ≤ m*b from p)
  nlinarith

end
end DFA.Verification

/-! Burnside's counting formula detects a large orbit or many fixed
points on a nontrivial action of a simple group. -/
namespace DFA.Verification
noncomputable section
open Classical Function MulAction Subgroup
variable {G X : Type} [Group G] {A : Subgroup G} {b d : ℕ}

theorem ConjugateRows.degree (R : ConjugateRows A b d) [Fintype G] [Fintype X]
    [MulAction G X] (faithful : Injective (toPermHom G X)) (hb : 0<b) (hd : 0<d) :
    d < Fintype.card X := by
  let f := fun a : A => Fintype.card (fixedBy X a)
  have eq : f 1 = Fintype.card X := by
    have h : fixedBy X (1:A)=Set.univ :=
      Set.eq_univ_of_forall fun x => mem_fixedBy.mpr (one_smul _ _)
    exact Fintype.card_congr (Equiv.ofBijective (Subtype.val : fixedBy X (1:A) → X)
      ⟨Subtype.val_injective,fun z => ⟨⟨z,by rw [h]; trivial⟩,rfl⟩⟩)
  have same (a c : A) (h : IsConj a.val c.val) : f a=f c := by
    obtain ⟨g,w⟩ := h
    exact Fintype.card_congr (fixedEquiv g.val w)
  obtain ⟨c,e⟩ := R.sum hd f same
  rw [eq] at e
  letI : Fintype (orbitRel.Quotient A X) := Fintype.ofFinite _
  have t := R.entry (⟨0,hb⟩,⟨0,hd⟩)
  have code : ∑ u, f u = Fintype.card (orbitRel.Quotient A X)*Fintype.card A :=
    sum_card_fixedBy_eq_card_orbits_mul_card_group A X
  rw [R.order] at code
  exact average_gap (e.symm.trans code) (fewer_orbits faithful t.val t.property)

theorem ConjugateRows.index [Fintype G] [IsSimpleGroup G] (R : ConjugateRows A b d)
    (hb : 0<b) (hd : 0<d) {K : Subgroup G} (proper : K≠⊤) :
    d < K.index := by
  rw [index_eq_card,Nat.card_eq_fintype_card]
  exact R.degree (faithful_cosets proper) hb hd

theorem ConjugateRows.bound [Fintype G] [IsSimpleGroup G] (R : ConjugateRows A b d)
    (hb : 0<b) (small : b≤2) (hd : 0<d) {K : Subgroup G} (proper : K≠⊤) :
    Fintype.card A ≤ 2*K.index := by
  have h := R.index hb hd proper
  rw [R.order]
  have e := Nat.mul_le_mul_right d small
  omega

end
end DFA.Verification

/-! A small amount of information about a subgroup of a Lie type group
suffices. Order polynomials of quadratic degree in the rank are harmless
if the subgroup has order exponential in the same rank. -/
namespace DFA.Verification
noncomputable section
open Classical
variable {o q k i w : ℕ} {G : Type} [Group G]

def HasRows (G : Type) [Group G] [Fintype G] (m : ℕ) : Prop :=
  ∃ A : Subgroup G, Fintype.card A = m ∧ ∃ b d, 0<b ∧ b≤2 ∧ 0<d ∧
    Nonempty (ConjugateRows A b d)

lemma HasRows.index [Fintype G] [IsSimpleGroup G] (h : HasRows G o)
    {K : Subgroup G} (proper : K ≠ ⊤) : o ≤ 2*K.index := by
  obtain ⟨A,rfl,_,_,a,b,d,⟨r⟩⟩ := h
  exact r.bound a b d proper

lemma room_for_orders (l : ℕ) :
    (l+2)*(32*(l+2)+256) ≤ (max 64 (16*l)+1)^2 := by
  by_cases small : l≤4
  · apply (Nat.mul_le_mul (by omega : l+2≤6) (by omega : 32*(l+2)+256≤32*6+256)).trans
    exact (by decide : 6*(32*6+256)≤(64+1)^2).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ (le_max_left _ _)) _)
  rw [max_eq_right (by omega : 64≤16*l)]
  nlinarith

lemma order_capacity (two : 2≤q) (ord : o≤q^w)
    (pow : w ≤ k*(32*k+256)) (low : q^k ≤ 2*i) : o ≤ capacity 16 i := by
  let l := Nat.log 2 i
  have up : q^k ≤ 2^(l+2) := by
    rw [pow_succ']
    exact low.trans (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1<2) i).le)
  have a : k ≤ l+2 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left two k).trans up)
  apply ord.trans
  apply (Nat.pow_le_pow_right (by omega : 0<q) pow).trans
  rw [pow_mul]
  apply (Nat.pow_le_pow_left up _).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left _ (show 32*k+256 ≤ 32*(l+2)+256 by omega)).trans
      (room_for_orders l))

theorem HasRows.capacity [Fintype G] [IsSimpleGroup G]
    (h : HasRows G (q^k)) (two : 2≤q) (ord : Fintype.card G ≤ q^w)
    (pow : w ≤ k*(32*k+256)) {K : Subgroup G} (proper : K ≠ ⊤) :
    Fintype.card G ≤ Verification.capacity 16 K.index :=
  order_capacity two ord pow (h.index proper)

end
end DFA.Verification
