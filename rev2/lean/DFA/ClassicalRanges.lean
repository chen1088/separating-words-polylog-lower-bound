import DFA.LastRange

/-!
# Reading the high ranks from the group tables

Retain the base field size w and the number k of unipotent column
parameters in a linear block. A proper subgroup of index i forces
w^k ≤ 2i by the fixed-point count. The extra data concern just the
natural models in large dimension. Their field size q is w or w².
-/
namespace DFA.Revision
noncomputable section
open Classical Verification Verification.Models Verification.Catalogue Sampling Reference

abbrev Feature := ∀ T : Type, [Group T] → [Fintype T] → ℕ → ℕ → Prop

variable {T : Type} [Group T] [Fintype T] {q w d k f b t r g : ℕ} {P : Feature}

def Extra (P : Feature) (T : Type) [Group T] [Fintype T] : Verification.Family → Prop
  | .linear q _ d tw => 128≤Models.width d → P T (if tw then q^2 else q) d
  | .symplectic q _ n odd => 128≤n-1 → P T q (if odd then 2*n+1 else 2*n)
  | .orthogonal q _ n _ => 128≤n-2 → P T q (2*n)
  | _ => True

/-- Four entries record the possible two-dimensional quadratic summand. -/
abbrev Mark (q : ℕ) := Fin 16 × (Fin 2 → Fin 2 → Fin q)

/-- At fixed field of entries and natural dimension there is room
for the linear, unitary, symplectic and orthogonal types. -/
structure Registry (P : Feature) where
  tag : ∀ T : Type, [Group T] → [Fintype T] → ∀ q : ℕ, ℕ → Mark q → Prop
  unique : ∀ T U : Type, ∀ [Group T] [Fintype T] [Group U] [Fintype U],
    ∀ q d j, tag T q d j → tag U q d j → Nonempty (T ≃* U)
  supply : ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x*y ≠ y*x) →
    (∃ m, 9≤m ∧ Nonempty (T ≃* alternatingGroup (Fin m))) ∨
    ∃ F : Verification.Family, F.orders (Fintype.card T) (inner T).index ∧ F.model T ∧
      Extra (fun U _ _ q d => P U q d ∧ ∃ j, tag U q d j) T F

lemma Registry.tables (E : Registry P) : Tables := by
  intro T _ _ _ ne
  rcases E.supply T ne with alt | ⟨F,ord,rep,_⟩
  · exact .inl alt
  exact .inr ⟨F,ord,rep⟩

structure Conditions (P : Feature) (T : Type) [Group T] [Fintype T] (w k : ℕ) : Prop where
  field : 2≤w
  rank : 1≤k
  rows : HasRows T (w^k)
  size : Fintype.card T ≤ w^(256*k^2)
  large : 128≤k → ∃ q d, 2≤q ∧ q≤w^2 ∧ k≤d ∧ d≤5*k ∧ P T q d

def ScaleInfo (P : Feature) (T : Type) [Group T] [Fintype T] :=
  Fintype.card T ≤ 2^256 ∨ ∃ w k, Conditions P T w k

lemma single (field : 2≤w) (row : HasRows T w) (cap : Fintype.card T≤w^249) :
    ScaleInfo P T :=
  .inr ⟨w,1,field,le_rfl,by rwa [pow_one],
    cap.trans (Nat.pow_le_pow_right (by omega) (by decide)),by intro; omega⟩

lemma short_rank (field : 2≤w) (rank : 1≤k) (dim : k≤d) (upper : d≤5*k)
    (block : LinearBlock T w k) (cap : Fintype.card T ≤ w^(7*d^2))
    (l : 2≤q) (h : q≤w^2) (extra : 128≤k → P T q d) :
    ScaleInfo P T := by
  refine .inr ⟨w,k,field,rank,block.rows rank,cap.trans (Nat.pow_le_pow_right (by omega) ?_),
    fun big => ⟨q,d,l,h,dim,upper,extra big⟩⟩
  nlinarith only [Nat.pow_le_pow_left upper 2,Nat.zero_le (k^2)]

lemma square (field : 2≤w) : w ≤ w^2 :=
  (pow_one w).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))

lemma bounds (F : Verification.Family) (ord : F.parameters (Fintype.card T) b)
    (rep : F.model T) (extra : Extra P T F) : ScaleInfo P T := by
  cases F with
  | finite => exact .inl (finite_bounds ord).2
  | line q f =>
    obtain ⟨p,_⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    have field := p.field.two
    apply single field (by simpa using (Line.block h card).rows le_rfl)
    exact (Line.bounds h card).2.trans (Nat.pow_le_pow_right (by omega) (by decide))
  | linear q f d tw =>
    obtain ⟨p,rank,_⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    have field := p.field.two
    have l : 1≤Models.width d := by unfold Models.width; omega
    have m : Models.width d≤d := by unfold Models.width; omega
    have u : d≤5*Models.width d := by unfold Models.width; omega
    cases tw
    · apply short_rank field l m u (Linear.block h card) _ field (square field)
        extra
      exact (Linear.bounds h card rank).2.trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ (by decide)))
    apply short_rank field l m u (Unitary.block h card) _ (field.trans (square field)) le_rfl
      extra
    exact (Unitary.bounds h card field rank).2.trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by decide)))
  | symplectic q f n odd =>
    obtain ⟨p,rank,dim,_⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    have field := p.field.two
    cases odd
    · apply short_rank field (k:=n-1) (d:=2*n) (by omega) (by omega) (by omega)
        (Symplectic.block h card) _ field (square field) (fun _ => extra (by omega))
      exact (Symplectic.upper h card rank).trans (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
    have := dim rfl
    apply short_rank field (k:=n-1) (d:=2*n+1) (by omega) (by omega) (by omega)
      (Omega.block (r:=1) h card (by omega)) _ field (square field) (fun _ => extra (by omega))
    exact (Omega.upper (r:=1) h card rank (by omega)).trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  | orthogonal q f n minus =>
    obtain ⟨p,rank,_⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    have field := p.field.two
    apply short_rank field (k:=n-2) (d:=2*n) (by omega) (by omega) (by omega)
      (Omega.block h card (by omega)) _ field (square field) (fun _ => extra (by omega))
    exact (Omega.upper (t:=n) h card (by omega) (by omega)).trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  | exceptionalType q f e =>
    obtain ⟨p,size,out⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    have block : LinearBlock T q 1 := by
      cases e <;> first | exact Root.block h card | exact LargeRee.block h card
    exact single p.field.two (by simpa using block.rows le_rfl) (e.orders p size out).2
  | smallRee q f =>
    obtain ⟨p,size,out⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    have field := p.field.two
    exact single field (by simpa using (SmallRee.block h card).rows le_rfl)
      ((rank_one_orders (by decide : 1≤3) p size out).2.trans
        (Nat.pow_le_pow_right (by omega) (by decide)))
  | suzuki q f =>
    obtain ⟨p,_⟩ := ord
    obtain ⟨K,_,_,card,h⟩ := rep
    have field := p.field.two
    exact single field (Suzuki.Model.block h card).rows
      ((Suzuki_bounds h card).2.trans (Nat.pow_le_pow_right (by omega) (by decide)))

end
end DFA.Revision
