import DFA.LengthJoint
import DFA.PrimitiveOrders

/-!
# The price of one simple component

The inner group costs one factor. The remaining price is at most
the binary logarithm of the outer index.
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Descent Reference Equiv Sampling
variable {T G : Type} [Group T] [Group G] [Finite G] [Finite T] [IsSimpleGroup T]

def weight (T : Type) [Group T] : ℕ := Nat.log 2 (Reference.inner T).index + 1

theorem automorphism (f : G →* MulAut T) (inn : Reference.inner T ≤ f.range) :
    price f ≤ weight T := by
  letI := normal_inner T
  let q := (QuotientGroup.mk' (Reference.inner T)).comp f.range.subtype
  have upper : price q ≤ Nat.log 2 (Reference.inner T).index := by
    apply (by_order q.range).trans
    rw [Subgroup.index_eq_card]
    exact Nat.log_mono_right (Nat.card_le_card_of_injective _ q.range.subtype_injective)
  let p := (MulAut.conj (G:=T)).codRestrict f.range (fun x => inn ⟨x,rfl⟩)
  let k := p.codRestrict q.ker (fun x => (QuotientGroup.eq_one_iff _).mpr
    (show MulAut.conj x∈Reference.inner T from ⟨x,rfl⟩))
  have onto : Surjective k := by
    intro x
    obtain ⟨y,hy⟩ := (QuotientGroup.eq_one_iff x.val.val).mp
      (show (x.val.val : MulAut T ⧸ Reference.inner T)=1 from x.property)
    exact ⟨y,Subtype.ext (Subtype.ext hy)⟩
  exact (split q).trans (Nat.add_le_add upper ((quotient k onto).trans simple))

omit [Finite G] in
lemma outer_le (k : Kohl) (na : Nonabelian T) : (Reference.inner T).index ≤ Nat.log 2 (Nat.card T) := by
  letI := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card]
  obtain ⟨x,y,n⟩ := na
  exact Nat.le_log_of_pow_le (by decide) (k T ⟨x,y,fun e => n e⟩).le

omit [Finite G] in
lemma by_square (k : Kohl) (na : Nonabelian T)
    {d : ℕ} (_pos : 1≤d) (cap : Nat.card T≤2^(d^2)) : weight T ≤ 2*Nat.log 2 d+3 := by
  have a := outer_le k na
  have b := (Nat.log_mono_right (b:=2) cap)
  rw [Nat.log_pow (by decide : 1<2)] at b
  have u : d≤2^(Nat.log 2 d+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
  have e := Nat.log_mono_right (b:=2) ((a.trans b).trans (Nat.pow_le_pow_left u 2))
  rw [←pow_mul,Nat.log_pow (by decide : 1<2)] at e
  unfold weight
  omega

omit [Finite G] in
lemma by_index (k : Kohl) (na : Nonabelian T) {M : Subgroup T} (ne : M≠⊤) :
    weight T ≤ 5*Nat.log 2 M.index := by
  have a : 2≤M.index := Subgroup.one_lt_index_of_ne_top ne
  have b : Nat.card T ≤ 2^(M.index^2) := by
    apply (Verification.simple_index ne).trans
    have u := DiameterProof.perm_count M.index
    rwa [Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_fin] at u
  have p := by_square k na (by omega : 1≤M.index) b
  have l := DiameterProof.log_pos a
  omega

omit [Finite G] in
lemma by_card (k : Kohl) (na : Nonabelian T) : weight T ≤ 2*Nat.log 2 (Nat.card T) := by
  have a := outer_le k na
  have b : 1≤Nat.log 2 (Nat.card T) := by
    apply DiameterProof.log_pos
    letI := Fintype.ofFinite T
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have c := (Nat.log_le_self 2 (Reference.inner T).index).trans a
  unfold weight
  omega

end
end DFA.Revision.Composition
