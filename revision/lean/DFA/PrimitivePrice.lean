import DFA.PrimitiveOrders
import DFA.PowerDiameter
import DFA.Phases

/-!
# The cost of a primitive action
-/

/-! On the subgroup preserving the components, the actions on the
natural alternating factors are subnormal inside the symmetric groups. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Function Equiv Perm Socle Descent Verification
variable {n m r s d : ℕ} {U : Subgroup (Perm (Fin n))}

lemma AlternatingPieces.range (h : AlternatingPieces U m) (b : Pieces U)
    (f : MulAut b.val →* Perm (Fin m)) (inj : Injective f) :
    Below ⊤ (f.comp (onPiece b)).range := by
  haveI : IsSimpleGroup b.val := b.property.simple
  let H := (f.comp (onPiece b)).range
  have inside (x : b.val) : f (MulAut.conj x) ∈ H := by
    obtain ⟨z,hz⟩ := covers_inners b (show MulAut.conj x ∈ MulAut.conj.range from ⟨x,rfl⟩)
    exact ⟨z,congrArg f hz⟩
  let v := fun x : b.val => (⟨_,inside x⟩ : H)
  have vi : Injective v := fun _ _ e =>
    (Phases.faithful_conjugation (b.property.nonabelian h.red))
      (inj (congrArg (fun y : H => y.val) e))
  have size := Nat.card_le_card_of_injective v vi
  obtain ⟨iso⟩ := h.same b
  rw [Nat.card_congr iso.toEquiv] at size
  exact contains_subnormal (factorial_subgroup
    ((alternating_size h.lo).ge.trans (Nat.mul_le_mul_left 2 size)))

lemma two_log (n : ℕ) : 2*Nat.log 2 n ≤ n := by
  by_cases h : n=0
  · simp [h]
  have base (k : ℕ) : 2*k ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]; have := Nat.lt_two_pow_self (n:=k); omega
  exact (base _).trans (Nat.pow_log_le_self _ h)

lemma AlternatingPieces.power (h : AlternatingPieces U m)
    (cap : r*n ≤ s) (p : CoordinateBound (Perm (Fin m)) s d) :
    CoordinateBound (arrange U).ker r d := by
  have choice (b : Pieces U) : ∃ f : MulAut b.val →* Perm (Fin m), Injective f :=
    automorphism_action h.lo (Classical.choice (h.same b))
  choose f inj using choice
  apply p.transport (fun b => (f b).comp (onPiece b)) (fun b => h.range b _ (inj b))
    _ ((Nat.mul_le_mul_left _ (h.count.trans (two_log n))).trans cap)
  intro x hx
  apply jointly_faithful h.red x
  intro b
  exact inj b ((hx b).trans (map_one _).symm)

end
end DFA.DiameterProof

/-! The bit allowance for an action of degree n inside an ambient
degree N. It is superadditive when degrees multiply. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Socle Descent
variable {T : Type} [Group T] {N n d m r b : ℕ}

def allowance (N n : ℕ) := 200000*bits N*(Nat.log 2 n)^2

def Priced (N n : ℕ) (T : Type) [Group T] (r : ℕ) : Prop :=
  ∃ L : List ℕ, (∀ d ∈ L, 5 ≤ d ∧ 20*d ≤ 19*N) ∧ L.prod ≤ n ∧
    CoordinateBound T r (2^allowance N n*(L.map worst).prod)

lemma combine_allowance (hd : 0 < d) (hm : 0 < m) (N : ℕ) :
    allowance N d + allowance N m ≤ allowance N (d*m) := by
  unfold allowance
  rw [←mul_add]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.pow_le_pow_left (log_product hd hm) 2)
  linarith [Nat.zero_le (Nat.log 2 d*Nat.log 2 m)]

lemma permit_small [Finite T] (rn : r ≤ N) (size : Nat.card T ≤ 2^b) :
    CoordinateBound T r (2^(16*bits N*b)) := by
  have a : Nat.log 2 (Nat.card T) ≤ b := by
    have e := Nat.log_mono_right (b:=2) size
    rwa [Nat.log_pow (by decide : 1<2)] at e
  exact (small_power T r).weaken (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (bits_mono rn)) a))

lemma priced_small [Finite T] (rn : r ≤ N) (p : 1 ≤ n)
    (size : Nat.card T ≤ 2^(10000*(Nat.log 2 n)^2)) : Priced N n T r := by
  refine ⟨[],by simp,p,?_⟩
  simp only [List.map_nil,List.prod_nil,mul_one]
  apply (permit_small rn size).weaken
  apply Nat.pow_le_pow_right (by decide)
  unfold allowance
  linarith [Nat.zero_le (bits N*(Nat.log 2 n)^2)]

lemma sym_price (mn : m ≤ N) (lo : 9 ≤ m) :
    CoordinateBound (Perm (Fin m)) N (2^(32*bits N)*worst m) := by
  have hi : N+1 ≤ 2^bits N := bits_up N
  have h : m*4 ≤ 2^(bits N+2) := by
    rw [pow_add]; exact Nat.mul_le_mul (le_trans mn (bits_up N).le) le_rfl
  apply (sym_power lo N).weaken
  calc
    _ ≤ 2^(16*bits N) * (2^6*(2^bits N)^3 * 2^(bits N+2) * (2^(bits N+2)*worst m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 3)) h)
        (Nat.mul_le_mul_right _ h))
    _ ≤ _ := by
      rw [←mul_assoc _ _ (worst m),←mul_assoc _ _ (worst m),←pow_mul,←pow_add,←pow_add,
        ←pow_add,←pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by
        have := bits_pos N; omega))

lemma natural_price (lo : 2 ≤ n) (N : ℕ) :
    16*bits N*(4*(Nat.log 2 n)^2) + 32*bits N ≤ allowance N n := by
  have e := Nat.le_mul_of_pos_right (bits N) (Nat.pow_pos (log_pos lo) : 0<(Nat.log 2 n)^2)
  unfold allowance
  linarith [Nat.zero_le (bits N)]

end
end DFA.DiameterProof

/-! Discharge the primitive case of the transitive-group estimate,
allowing many copies of the same action at once. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Function Equiv Perm Socle Descent Verification
variable {N n m r : ℕ} {U : Subgroup (Perm (Fin n))}

lemma AlternatingPieces.degree (h : AlternatingPieces U m) : m ≤ n := by
  by_contra! bad
  have bound := Nat.card_le_card_of_injective _ U.subtype_injective
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α:=Fin n),Fintype.card_fin] at bound
  have c := (Nat.factorial_le bad).trans (h.order.trans (Nat.mul_le_mul_left 2 bound))
  rw [Nat.factorial_succ] at c
  have := Nat.le_of_mul_le_mul_right c (Nat.factorial_pos n)
  have := h.big
  omega

lemma AlternatingPieces.price (h : AlternatingPieces U m)
    (le : n ≤ N) (cap : r*n ≤ N) (down : 20*m ≤ 19*N) :
    Priced N n U r := by
  refine ⟨[m],by simpa using And.intro (show 5≤m from le_trans (by decide) h.lo) down,
    by simpa using h.degree,?_⟩
  let q := arrange U
  have size := (Nat.card_le_card_of_injective _ q.range.subtype_injective).trans
    (perm_count (Fintype.card (Pieces U)))
  have k : Nat.card q.range ≤ 2^(4*(Nat.log 2 n)^2) := size.trans
    (Nat.pow_le_pow_right (by decide) ((Nat.pow_le_pow_left h.count 2).trans_eq (by ring)))
  have lo : 2 ≤ n := by have := h.big; omega
  have rn := (Nat.le_mul_of_pos_right r (show 0<n by omega)).trans cap
  have sub : Below ⊤ q.rangeRestrict.range := by
    rw [MonoidHom.range_eq_top.mpr q.rangeRestrict_surjective]; exact .same
  have v : CoordinateBound q.rangeRestrict.ker r (2^(32*bits N)*worst m) := by
    rw [q.ker_rangeRestrict]
    exact h.power cap (sym_price (h.degree.trans le) h.lo)
  apply (CoordinateBound.extension _ sub (permit_small rn k) v).weaken
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [←mul_assoc,←pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (natural_price lo N))

theorem price_primitive (k : Reference.Kohl) (data : DegreeBound 16) (lo : 2 ≤ n)
    (le : n ≤ N) (cap : r*n ≤ N) (prim : Primitive U.subtype)
    (ok : 20*n ≤ 19*N ∨ ¬alternatingGroup (Fin n) ≤ U) :
    Priced N n U r := by
  rcases primitive_orders k data lo prim with small|⟨m,h⟩
  · exact priced_small ((Nat.le_mul_of_pos_right _ (by omega : 0<n)).trans cap) (by omega) small
  apply h.price le cap
  rcases ok with p|bad
  · exact (Nat.mul_le_mul_left 20 h.degree).trans p
  by_contra! large
  exact bad (near_primitive (Reference.standard_primitive prim) h.big (by omega) h.order)

end
end DFA.DiameterProof
