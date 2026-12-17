import DFA.PrimitiveOrders

/-!
# The index of a transitive subgroup missing the alternating group
-/

/-! A transitive imprimitive action on cd letters has order at most
c! (d!)^c. We will use an index of at least twice 2^(cd/2). -/
namespace DFA.Verification.Primitive
noncomputable section
open Nat
variable {a b c d n : ℕ}

lemma factorial_strip (a d : ℕ) (b : ℕ) (le : b ≤ d) :
    (a+1)^b * b.factorial * (a*d).factorial ≤ (a*d+b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, factorial_succ, ← Nat.add_assoc, factorial_succ]
    calc
      _ = ((a+1)*(b+1))*((a+1)^b * b.factorial * (a*d).factorial) := by ring
      _ ≤ _ := Nat.mul_le_mul (by nlinarith) (ih (by omega))

lemma paired (four : 4≤d) :
    2^(d+2)*d.factorial^2 ≤ (2*d).factorial := by
  induction d, four using Nat.le_induction with
  | base => decide
  | succ d ge ih =>
    rw [show 2*(d+1)=2*d+1+1 by ring,factorial_succ (2*d+1),factorial_succ (2*d),
      factorial_succ d,show d+1+2=d+2+1 by omega,pow_succ 2 (d+2)]
    calc
      _ = (2*(d+1)^2)*(2^(d+2)*d.factorial^2) := by ring
      _ ≤ ((2*d+2)*(2*d+1))*(2*d).factorial := Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by ring

lemma many_blocks (c d : ℕ) (hc : 2≤c) (hd : 2≤d) (lo : 9≤c*d) :
    4*2^(c*d)*(c.factorial*d.factorial^c)^2 ≤ (c*d).factorial^2 := by
  induction c, hc using Nat.le_induction with
  | base =>
    have h := Nat.pow_le_pow_left (paired (d:=d) (by omega)) 2
    rw [show 2*d=d+d by omega, pow_add, show (2 : ℕ).factorial=2 by decide]
    rw [pow_add 2 d 2,show 2*d=d+d by omega] at h
    apply le_trans _ h
    exact le_of_eq (by ring)
  | succ c hc ih =>
    by_cases small : c*d < 9
    · have c4 : c ≤ 4 := by nlinarith
      have d4 : d ≤ 4 := by nlinarith
      interval_cases c <;> interval_cases d <;> first | omega | decide
    have prev := ih (by omega)
    have aux := factorial_strip c d d le_rfl
    rw [← Nat.succ_mul] at aux
    have grd : 2^d * (c+1)^2 ≤ ((c+1)^d)^2 := by
      calc
        _ ≤ (c+1)^d * (c+1)^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)
        _ ≤ (c+1)^d * (c+1)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)
        _ = _ := (pow_two _).symm
    apply le_trans _ (Nat.pow_le_pow_left aux 2)
    rw [Nat.succ_mul c d,pow_add,factorial_succ c,pow_succ d.factorial c]
    calc
      _ = (2^d*(c+1)^2)*d.factorial^2 * (4*2^(c*d)*(c.factorial*d.factorial^c)^2) := by ring
      _ ≤ (((c+1)^d)^2*d.factorial^2) * (c*d).factorial^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ grd) prev
      _ = _ := by ring

lemma half_lower (lo : 5 ≤ n) : 2^(n+1) ≤ n.factorial := by
  induction n,lo using Nat.le_induction with
  | base => decide
  | succ n ge ih =>
    rw [pow_succ',factorial_succ n]
    exact Nat.mul_le_mul (by omega) ih

end
end DFA.Verification.Primitive

/-! A transitive subgroup of the symmetric group of degree a ≥ 9
which does not contain the alternating group has index ≥ 2^(a/2+1).
We use only a short base argument and elementary block counting. -/
namespace DFA.Verification.Primitive
noncomputable section
open Classical Equiv Perm Function Finset MulAction Descent DiameterProof Sampling
variable {n d : ℕ} {U : Subgroup (Perm (Fin n))}

lemma top_and_kernel {G : Type} [Group G] [Fintype G] (p : G →* Sym d) :
    Nat.card G ≤ d.factorial * Nat.card p.ker := by
  have e := Subgroup.card_eq_card_quotient_mul_card_subgroup p.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange p).toEquiv] at e
  have ub := Nat.card_le_card_of_injective _ p.range.subtype_injective
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α:=Fin d),Fintype.card_fin] at ub
  exact e.le.trans (Nat.mul_le_mul_right _ ub)

lemma on_blocks (tr : Transitive U.subtype) {p : U →* Sym d}
    {b : Fin n → Fin d} (onto : Surjective b) (eq : Commutes U.subtype p b)
    (i : Fin d) : Nat.card U ≤ d.factorial*(piece b i).factorial^d := by
  let f (g : p.ker) (j : Fin d) := onPart _ _ (stable_piece eq j) g
  have inj : Injective f := by
    intro g h e
    apply Subtype.ext
    apply Subtype.ext
    apply Perm.ext
    intro x
    exact congrArg Subtype.val (Equiv.congr_fun (congrFun e (b x)) ⟨x,rfl⟩)
  have ub := (Nat.card_le_card_of_injective f inj).trans_eq Nat.card_pi
  apply (top_and_kernel p).trans
  apply Nat.mul_le_mul_left
  apply ub.trans
  simp_rw [Nat.card_perm,Nat.card_eq_fintype_card (α:={x : Fin n // b x=_})]
  change ∏ j : Fin d, (piece b j).factorial ≤ _
  simp_rw [fun j => Descent.same_size tr onto eq j i]
  simp

theorem transitive_index (lo : 9≤n) (tr : Transitive U.subtype)
    (proper : ¬ alternatingGroup (Fin n) ≤ U) :
    4*2^n*(Nat.card U)^2 ≤ n.factorial^2 := by
  by_cases blocks : HasBlocks U.subtype
  · obtain ⟨d,hd,lt,p,b,onto,eq⟩ := blocks
    let i : Fin d := ⟨0,by omega⟩
    have sz := pieces tr onto eq i
    have large : 2 ≤ piece b i := by
      by_contra! a
      have h := Nat.mul_le_mul_left d (show piece b i ≤ 1 by omega)
      omega
    have bound := many_blocks d (piece b i) hd large (lo.trans sz.ge)
    rw [sz] at bound
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (on_blocks tr onto eq i) 2)).trans bound
  by_contra! short
  have halves (D : Finset (Fin n)) (sub : D ⊆ univ) (h : BaseOn (U : Set _) univ D) :
      (univ \ D).card < D.card := by
    have a := point_bound h
    rw [Fintype.card_fin,←Nat.card_eq_fintype_card] at a
    have e := card_sdiff_add_card_eq_card sub
    rw [card_univ,Fintype.card_fin] at e
    by_contra! many
    let k := (univ \ D).card
    have m : n≤2*k := by unfold k; omega
    have bound : 4*2^n ≤ k.factorial^2 := by
      calc
        _ = 2^(n+2) := by rw [pow_add,mul_comm]; rfl
        _ ≤ 2^((k+1)*2) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2^(k+1))^2 := pow_mul 2 _ _
        _ ≤ k.factorial^2 := Nat.pow_le_pow_left (half_lower (by omega)) _
    apply not_le_of_gt short
    exact (Nat.mul_le_mul_right _ bound).trans ((mul_pow _ _ 2).ge.trans (Nat.pow_le_pow_left a 2))
  obtain ⟨g,c,t,_⟩ := triple_of_long halves
  apply proper
  apply primitive_triple (Reference.standard_primitive ⟨tr,blocks⟩) t
  exact (Subgroup.closure_le U).mpr (Set.Subset.refl _) ((short_iff _).mpr ⟨_,c⟩)

end
end DFA.Verification.Primitive
