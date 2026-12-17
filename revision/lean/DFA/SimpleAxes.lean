import DFA.LayerChain

/-!
# Simple quotients of a subgroup of a direct product

Every nonabelian simple quotient factors through some coordinate.
All such quotients with different kernels can be assigned at once.
Their number is bounded by the logarithm of the order of the
subgroup, even when different targets have different orders.
-/
namespace DFA.Revision.Series
noncomputable section
open Classical Function Descent Sampling Finset

variable {G H T I : Type} [Group G] [Group H] [Group T]
    {S : Set G} {r n d : ℕ}

lemma perfect [IsSimpleGroup T] (na : Nonabelian T) : commutator T=⊤ :=
  Averaging.simple_perfect na

theorem coordinate [Fintype I] [IsSimpleGroup T] (p : I → G →* H)
    (joint : ∀ x, (∀ i, p i x=1) → x=1)
    (f : G →* T) (onto : Surjective f) (na : Nonabelian T) :
    ∃ i, (p i).ker ≤ f.ker := by
  by_contra! no
  have each (i : I) : (p i).ker.map f=⊤ :=
    ((p i).normal_ker.map f onto).eq_bot_or_eq_top.resolve_left
      (fun e => no i (((p i).ker.map_eq_bot_iff).mp e))
  have many (s : Finset I) : ∃ N : Subgroup G, N.Normal ∧ N.map f=⊤ ∧ ∀ i∈s, N≤(p i).ker := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨⊤,inferInstance,(f.range_eq_map).symm.trans
        (MonoidHom.range_eq_top_of_surjective _ onto),by simp⟩
    | @insert i s _ ih =>
      obtain ⟨N,norm,eq,old⟩ := ih
      refine ⟨⁅(p i).ker,N⁆,inferInstance,?_,?_⟩
      · rw [Subgroup.map_commutator,each,eq]
        exact perfect na
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact Subgroup.commutator_le_left _ _
      exact (Subgroup.commutator_le_right _ _).trans (old j h)
  obtain ⟨N,_,eq,h⟩ := many univ
  have bot : N=⊥ := bot_unique (fun x hx => Subgroup.mem_bot.mpr
    (joint x fun i => MonoidHom.mem_ker.mp (h i (mem_univ i) hx)))
  rw [bot,Subgroup.map_bot] at eq
  exact bot_ne_top eq

lemma marking (gen : Subgroup.closure S = ⊤)
    (diam : ∀ i : Keys G, Diameter (proj i '' S) d)
    (cls : ∀ i : Keys G, ClassDiameter (Target i) d) :
    Marking S (fun i : Keys G => proj i) d := by
  apply simple_marking diam cls (fun i => (rep i).na)
  rintro i j ne ⟨e,h⟩
  have eq (x : G) : e (proj j x) = proj i x := by
    have mem : x∈Subgroup.closure S := gen.ge (Subgroup.mem_top _)
    induction mem using Subgroup.closure_induction with
    | mem x hx => exact h x hx
    | one => simp
    | mul x y _ _ a b => rw [map_mul,map_mul,a,b,map_mul]
    | inv x _ a => rw [map_inv,map_inv,a,map_inv]
  apply ne
  apply Subtype.ext
  rw [← (rep i).ker,← (rep j).ker]
  ext x
  change x∈(proj i).ker ↔ x∈(proj j).ker
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← eq,e.map_eq_one_iff]

variable [Fintype G]
local instance keys : Fintype (Keys G) := Fintype.ofFinite _

lemma key_count (size : Fintype.card G≤2^r)
    (h : Marking S (fun i : Keys G => proj i) d) : Fintype.card (Keys G)≤r := by
  have onto : Surjective (fun x : G => fun i : Keys G => proj i x) := by
    intro t
    obtain ⟨x,_,ok⟩ := simultaneous h t
    exact ⟨x,funext ok⟩
  have cap := (Fintype.card_le_of_surjective _ onto).trans size
  rw [Fintype.card_pi] at cap
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  apply le_trans _ cap
  rw [← card_univ,← prod_const]
  exact prod_le_prod' (fun i _ => (show 2≤Fintype.card (Target i) from Fintype.one_lt_card))

theorem match_all (size : Fintype.card G≤2^r)
    (h : Marking S (fun i : Keys G => proj i) d) (x : G) :
    ∃ y, Sampling.Cost S (productCost r d) y ∧ y⁻¹*x∈residual G := by
  have cap := key_count size h
  obtain ⟨y,c,e⟩ := h.prescribe (fun i => proj i x) univ r (by rwa [card_univ])
  refine ⟨y,c.weaken (Nat.mul_le_mul_right _ ((card_univ).le.trans cap)),all_zero _ (fun i => ?_)⟩
  rw [map_mul,map_inv,e i (mem_univ i),inv_mul_cancel]

end
end DFA.Revision.Series
