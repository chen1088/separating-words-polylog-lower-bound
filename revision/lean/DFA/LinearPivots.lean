import DFA.RankOneStep

/-!
# Column elimination in the general linear group

A pivot uses the current row or its sum with one other available
row. Its functional vanishes on previously fixed columns and is
nonzero on both the source and the target.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix Circuit
variable {F I G : Type} [Field F] [Fintype I] [DecidableEq I] [Group G]
    {τ : G →* Square I F} {S : Set I} {i : I} {x : V I F}

lemma coordinates_sum (v : V I F) : ∑ i, v i • axis F i=v := by
  have h := (Pi.basisFun F I).sum_repr v
  simpa only [Pi.basisFun_repr,Pi.basisFun_apply,axis] using h

lemma run_injective (τ : G →* Square I F) (g : G) : Injective (run τ g) := by
  apply LeftInverse.injective (g:=run τ g⁻¹)
  intro v
  rw [← run_mul,inv_mul_cancel,run_one]

lemma Fixed.support {M : Square I F} (fixed : Fixed M S)
    (h : ∀ j, j∉S → x j=0) : M *ᵥ x=x := by
  have ok (j : I) : M.mulVecLin (x j • axis F j)=x j • axis F j := by
    by_cases hj : j∈S
    · rw [map_smul,mulVecLin_apply,fixed j hj]
    rw [h j hj,zero_smul,map_zero]
  change M.mulVecLin x=x
  rw [← coordinates_sum x,map_sum]
  exact Finset.sum_congr rfl (fun j _ => ok j)

def FullLinear (τ : G →* Square I F) :=
  ∀ L : Op I F, Injective L → ∃ g, τ g=mat L

namespace Pivot

def row (F : Type) [Field F] (S : Set I) (i j : I) : V I F →ₗ[F] F :=
  let f (k : I) : V I F →ₗ[F] F := LinearMap.proj k
  if j=i ∨ j∈S then f i else f i+f j

omit [Fintype I] in
lemma value (S : Set I) (i j : I) (v : V I F) :
    row F S i j v=if j=i ∨ j∈S then v i else v i+v j := by
  unfold row
  split <;> rfl

omit [Fintype I] in
lemma current (F : Type) [Field F] (S : Set I) (i j : I) : row F S i j (axis F i)=1 := by
  rw [value]
  split
  · simp [axis_val]
  rename_i h
  simp [axis_val,(not_or.mp h).1]

omit [Fintype I] in
lemma previous (F : Type) [Field F] (fresh : i∉S) (j : I) {k : I} (hk : k∈S) :
    row F S i j (axis F k)=0 := by
  have ne : i≠k := fun e => fresh (e ▸ hk)
  rw [value]
  split
  · simp [axis_val,ne]
  rename_i h
  have other : j≠k := fun e => h (.inr (e ▸ hk))
  simp [axis_val,ne,other]

lemma available (i : I) (g : G) (fixed : Fixed (τ g) S) :
    ∃ j, row F S i j (τ g *ᵥ axis F i)≠0 := by
  let v := τ g *ᵥ axis F i
  by_contra! all
  have zero : v i=0 := by simpa only [value,or_true,true_or,↓reduceIte,v] using all i
  have span : ∀ j, j∉S → v j=0 := by
    intro j hj
    by_cases e : j=i
    · rwa [e]
    have z : row F S i j v=0 := all j
    simpa [value,e,hj,zero] using z
  have h : v=axis F i := run_injective τ g (fixed.support span)
  rw [h,axis_val,if_pos rfl] at zero
  exact one_ne_zero zero

theorem trials [Fintype F] (full : FullLinear τ) (fresh : i∉S) :
    Nonempty (Trials τ S i) := by
  refine ⟨fun j v => row F S i j v≠0,
    fun j v => mat (slide (row F S i j) v (axis F i)),available i,?_,?_⟩
  · intro g _ j nz
    let v := τ g *ᵥ axis F i
    have dest : row F S i j (axis F i)≠0 := by rw [current]; exact one_ne_zero
    have image := full _ (slide_injective nz dest)
    exact ⟨correct τ _ (slide_rank _ _ _) image,
      (mat_apply _ _).trans (slide_moves nz),fun k hk =>
        (mat_apply _ _).trans (slide_fixes (previous F fresh j hk))⟩
  intro Y A d v pos seen j
  let L := row F S i j
  have a := forms_visible L pos seen
  have t := slide_cost (B:=fun _ => L) (seen.more (Nat.le_add_right _ (pace I F)))
    (by omega) a (fun k => Seen.const (L (axis F k)) (by omega)) (axis F i)
  exact ⟨(a (·≠0)).weaken (by unfold allowance; omega),t.more (by unfold allowance; omega)⟩

omit [DecidableEq I] in
def enumeration (i : I) : Order I (Fintype.card I) := by
  let e := (Fintype.equivFin I).symm
  let name (k : ℕ) := if h : k<Fintype.card I then e ⟨k,h⟩ else i
  refine ⟨name,?_,i,i,fun j => .inl ?_⟩
  · rintro k hk ⟨n,hn,he⟩
    have h := hn.trans hk
    rw [show name n=e ⟨n,h⟩ from dif_pos h,show name k=e ⟨k,hk⟩ from dif_pos hk] at he
    exact hn.ne (congrArg Fin.val (e.injective he))
  obtain ⟨t,rfl⟩ := e.surjective j
  exact ⟨t.val,t.isLt,dif_pos t.isLt⟩

theorem reduce [Fintype F] (full : FullLinear τ) (i : I) :
    Nonempty (Reduction τ (Fintype.card I) (64*pace I F)) :=
  (enumeration i).reduce (fun k h => trials full ((enumeration i).fresh k h))

end Pivot
end
end DFA.Revision.MatrixGroup
