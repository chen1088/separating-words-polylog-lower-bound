import DFA.OrderCodes

/-!
# Counting different orders without counting the marked simple groups
-/
namespace DFA.Verification.Serial
noncomputable section
open Classical Finset Catalogue Assembly Bounds
variable {r b o : ℕ}

abbrev Address (r b : ℕ) := Fin (2^r+1) × Fin (b+1) × Fin (b+3)

def line (x : Address r b) :=
  (rows (x.1.val^x.2.1.val) x.2.2.val ++ finiteCases.map Prod.fst).toFinset

def pool (r b : ℕ) := (univ : Finset (Address r b)).biUnion line

lemma in_pool (u : Code r b o) : o∈pool r b := by
  obtain ⟨p,hp,f,hf,d,hd,h⟩ := u
  let x : Address r b := (⟨p,by omega⟩,⟨f,by omega⟩,⟨d,by omega⟩)
  exact mem_biUnion.mpr ⟨x,mem_univ _,List.mem_toFinset.mpr h⟩

lemma line_size (x : Address r b) : (line x).card ≤ 64 :=
  (List.toFinset_card_le _).trans (by rw [List.length_append,List.length_map]; exact
    (by decide : 17+32≤64))

lemma pool_size (bd : b≤68*(r+1)^2) :
    (pool r b).card ≤ 2^Uniform.orderBits (periodLog r) := by
  have first : (pool r b).card ≤ Fintype.card (Address r b)*64 := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun x _ => line_size x)).trans
    rw [sum_const,card_univ,smul_eq_mul]
  apply first.trans
  simp only [Address,Fintype.card_prod,Fintype.card_fin]
  have p := Upper.initial (le_refl (2^r))
  have q := (Upper.initial (Nat.lt_two_pow_self (n:=r)).le).plus
  have s : Upper r 72 b := ⟨bd.trans (((q.pow 2).times 68).out)⟩
  have left := p.plus.mul (s.plus.mul s.plus.plus.plus)
  apply (left.right 64).out.trans
  apply Nat.pow_le_pow_right (by decide)
  unfold Uniform.orderBits periodLog
  omega

end
end DFA.Verification.Serial

namespace DFA.Verification
noncomputable section
open Classical Equiv Perm Assembly Serial Reference

theorem OrderCoverage.orders (data : OrderCoverage) : OrderList := by
  intro r b bd
  refine ⟨pool r b,pool_size bd,?_⟩
  intro T gr fin simple ne cap dvd
  have u : Serial.Limit r b (Fintype.card T) := ⟨Fintype.card_pos,cap,dvd⟩
  obtain ⟨x,y,h⟩ := ne
  apply in_pool
  rcases data T ⟨x,y,fun eq => h eq⟩ with ⟨m,lo,⟨e⟩⟩|⟨F,ord⟩
  · haveI : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
    have card := two_mul_card_alternatingGroup (α:=Fin m)
    rw [Fintype.card_perm,Fintype.card_fin,← Fintype.card_congr e.toEquiv] at card
    exact u.alternating card
  exact u.family F ord

/-- A common input includes both the concrete realizations used to
bound simple degrees and the classical orders used to count trials. -/
def Tables : Prop :=
  ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x*y ≠ y*x) →
    (∃ m, 9≤m ∧ Nonempty (T ≃* alternatingGroup (Fin m))) ∨
    ∃ F : Family, F.orders (Fintype.card T) (inner T).index ∧ F.model T

lemma Tables.numbers (h : Tables) : OrderCoverage := by
  intro T _ _ _ ne
  rcases h T ne with alt|⟨F,ord,_⟩
  · exact .inl alt
  exact .inr ⟨F,ord⟩

lemma Family.to_parameters {o b : ℕ} {F : Family} (h : F.orders o b) :
    F.parameters o b := by
  cases F with
  | finite | exceptionalType | smallRee => exact h
  | line => exact ⟨h.1,h.2.2.2⟩
  | linear => exact ⟨h.1,h.2.1,h.2.2.2.2⟩
  | symplectic => exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩
  | orthogonal => exact ⟨h.1,h.2.1,h.2.2.2⟩
  | suzuki => exact ⟨h.1,h.2.2⟩

lemma Tables.blocks (h : Tables) : Coverage := by
  intro T _ _ _ ne
  rcases h T ne with alt|⟨F,ord,rep⟩
  · exact .inl alt
  exact .inr ⟨F,Family.to_parameters ord,rep⟩

end
end DFA.Verification
