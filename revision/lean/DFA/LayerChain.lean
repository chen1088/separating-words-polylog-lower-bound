import DFA.FastSeries

/-!
# A characteristic chain with short images

The residual subgroup at the second half of a round is the
intersection of the kernels of the nonabelian simple quotients.
The definition quantifies over all targets. For the diameter
argument we choose one target for each kernel.
-/
namespace DFA.Revision.Series
noncomputable section
open Classical Function Descent Sampling Alt

variable {G H T : Type} [Group G] [Group H] [Group T]

def residual (G : Type) [Group G] : Subgroup G where
  carrier := {x | ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T], Nonabelian T →
    ∀ p : G →* T, Surjective p → p x=1}
  one_mem' := fun _ _ _ _ _ _ _ => map_one _
  mul_mem' := by
    intro x y hx hy T _ _ _ a p onto
    rw [map_mul,hx T a p onto,hy T a p onto,mul_one]
  inv_mem' := by
    intro x hx T _ _ _ a p onto
    rw [map_inv,hx T a p onto,inv_one]

def rest (B : Subgroup H) := (residual B).map B.subtype
def next (A : Subgroup H) := rest ⁅A,A⁆

instance rest_normal (B : Subgroup H) [B.Normal] : (rest B).Normal where
  conj_mem := by
    rintro _ ⟨x,hx,rfl⟩ g
    let e := MulAut.conjNormal (H:=B) g
    refine ⟨e x,?_,MulAut.conjNormal_apply g x⟩
    intro T _ _ _ na p onto
    exact hx T na (p.comp e.toMonoidHom) (onto.comp e.surjective)

instance next_normal (A : Subgroup H) [A.Normal] : (next A).Normal := by
  unfold next
  infer_instance

lemma rest_le (B : Subgroup H) : rest B ≤ B := Subgroup.map_subtype_le _

lemma next_le (A : Subgroup H) [A.Normal] : next A≤A :=
  (rest_le ⁅A,A⁆).trans (Subgroup.commutator_le_left A A)

lemma step_ab (A : Subgroup H) : Abelian A (next A) := by
  intro G _ f _ x hx
  have mem : x.val ∈ (commutator A).map A.subtype := by
    rw [map_commutator_eq,Subgroup.range_subtype]
    exact rest_le _ hx
  obtain ⟨y,hy,eq⟩ := mem
  have ex : y=x := Subtype.ext eq
  subst y
  have le : commutator A≤f.ker := by
    apply Subgroup.commutator_le.mpr
    intro u _ v _
    rw [MonoidHom.mem_ker,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv]
    rw [mul_comm (f u),mul_assoc (f v),mul_inv_cancel,mul_one,mul_inv_cancel]
  exact MonoidHom.mem_ker.mp (le hy)

lemma step_peel [Fintype T] [IsSimpleGroup T] (A : Subgroup H) [A.Normal]
    (na : Nonabelian T) : Peels A (next A) T := by
  have test : Peels ⁅A,A⁆ (next A) T := by
    intro p chain x hx
    rcases chain.dichotomy with zero|onto
    · exact zero x
    obtain ⟨y,hy,eq⟩ := hx
    have ex : y=x := Subtype.ext eq
    exact ex ▸ hy T na p onto
  exact test.earlier (.step .same (Subgroup.commutator_le_left _ _)
    Subgroup.le_normalizer_of_normal) (rest_le _)

def stage (H : Type) [Group H] : ℕ → Subgroup H
  | 0 => ⊤
  | j+1 => next (stage H j)

instance stage_normal (j : ℕ) : (stage H j).Normal := by
  induction j with
  | zero => rw [stage]; infer_instance
  | succ j ih => rw [stage]; exact next_normal _

theorem rapid (H : Type) [Group H] : Rapid (stage H) := by
  refine ⟨fun r => ⟨fun j => ?_⟩,fun j => rest_le _⟩
  change Stage r j (stage H j) (next (stage H j))
  refine ⟨.step .same (next_le _) Subgroup.le_normalizer_of_normal,step_ab _,
    fun _ _ _ => ⟨?_,fun _ _ _ _ na _ => step_peel _ na⟩⟩
  intro d l _
  have cap : 10≤Fintype.card (Fin d) := by rw [Fintype.card_fin]; exact l
  haveI : IsSimpleGroup (Ranking.A d) := alt_simple ((by decide : 8≤10).trans cap)
  exact step_peel _ (alt_nonab ((by decide : 4≤10).trans cap))

theorem image [Fintype G] {L : ℕ} (length : CoarseLength)
    (out : Assembly.OuterBound) (sol : SolubleParts G L) (p : H →* G)
    (small : Fintype.card G ≤ 2^L) (x : H) (mem : x ∈ stage H (645*gain L^2)) : p x=1 := by
  let f := p.comp (stage H 0).subtype
  have chain : Below ⊤ f.rangeRestrict.range := by
    rw [MonoidHom.range_eq_top_of_surjective _ f.rangeRestrict_surjective]
    exact .same
  have b := (Fintype.card_le_of_injective _ f.range.subtype_injective).trans small
  have part : SolubleParts f.range L := fun T _ _ q inj =>
    sol T (f.range.subtype.comp q) (f.range.subtype_injective.comp inj)
  have gone := (rapid H).bounded length out part b _ chain
  exact congrArg Subtype.val (gone ⟨x,Subgroup.mem_top _⟩ (by rw [Nat.zero_add]; exact mem))

structure Stamp (G : Type) [Group G] (K : Subgroup G) where
  T : Type
  [group : Group T]
  [finite : Fintype T]
  [simple : IsSimpleGroup T]
  na : Nonabelian T
  p : G →* T
  onto : Surjective p
  ker : p.ker=K

attribute [instance] Stamp.group Stamp.finite Stamp.simple

abbrev Keys (G : Type) [Group G] := {K : Subgroup G // Nonempty (Stamp G K)}
def rep (i : Keys G) := choice i.property
abbrev Target (i : Keys G) := (rep i).T
def proj (i : Keys G) : G →* Target i := (rep i).p

lemma all_zero (x : G) (zero : ∀ i : Keys G, proj i x=1) : x∈residual G := by
  intro T _ _ _ na p onto
  let i : Keys G := ⟨p.ker,⟨⟨T,na,p,onto,rfl⟩⟩⟩
  apply MonoidHom.mem_ker.mp
  change x∈i.val
  rw [← (rep i).ker]
  exact MonoidHom.mem_ker.mpr (zero i)

end
end DFA.Revision.Series
