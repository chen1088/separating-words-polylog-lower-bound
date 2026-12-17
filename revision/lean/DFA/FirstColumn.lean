import DFA.FormCircuit

/-!
# The first vector of a hyperbolic pair

A successful trial uses either a single reflection or the
product of two. In the second case the intermediate vector
is constant, so the second reflection is also constant.
-/
namespace DFA.Revision.MatrixGroup.Geometry
noncomputable section
open Classical Function Matrix Circuit
variable {F I G : Type} [Field F] [Fintype I] [DecidableEq I] [Group G]
    {H : Geometry I F} {τ : G →* Square I F} {S : Set I} {i j : I}

lemma nonzero (τ : G →* Square I F) (g : G) (i : I) : run τ g (axis F i)≠0 := by
  intro bad
  have e := run_injective τ g (bad.trans (map_zero (run τ g)).symm)
  exact one_ne_zero ((show (1:F)=axis F i i by simp [axis_val]).trans (congrFun e i))

namespace ListData
variable (D : H.ListData S i)

def patch (k : I) (x : V I F) :=
  if D.item k=axis F i then mat (H.reflect x (D.item k))
  else mat (H.reflect (D.item k) (axis F i))*mat (H.reflect x (D.item k))

lemma available (full : H.Full τ) {g : G} (fixed : Fixed (τ g) S)
    (first : H.Perp S (axis F i)) :
    ∃ k, H.B (D.item k) (run τ g (axis F i))≠0 := by
  apply D.detects _ _ (nonzero τ g i)
  exact fun s hs => (H.fixed_pairing full fixed hs _).trans (first s hs)

lemma works (full : H.Full τ) (first : H.Isotropic (axis F i)) (old : H.Perp S (axis F i))
    {x : V I F} (iso : H.Isotropic x) (perp : H.Perp S x) (k : I) (hit : H.B (D.item k) x≠0) :
    Correct τ S i x (D.patch k x) := by
  obtain ⟨nice,ok,dest⟩ := D.good k
  obtain ⟨g,hg⟩ := full.2 _ (H.reflect_iso iso nice hit)
  have fix (s : I) (hs : s∈S) :
      H.reflect x (D.item k) (axis F s)=axis F s :=
    H.reflect_fix (orth (perp s hs)) (orth (ok s hs))
  unfold patch
  split
  · rename_i same
    refine ⟨correct τ _ (slide_rank _ _ _) ⟨g,hg⟩,?_,?_⟩
    · rw [mat_apply,H.reflect_move iso hit,same]
    exact fun s hs => (mat_apply _ _).trans (fix s hs)
  rename_i different
  have last := dest.resolve_left different
  obtain ⟨h,hh⟩ := full.2 _ (H.reflect_iso nice first last)
  refine ⟨correct τ _ (slide_pair _ _ _ _ _) ⟨h*g,by rw [map_mul,hh,hg]⟩,?_,?_⟩
  · rw [← mulVec_mulVec,mat_apply,mat_apply,H.reflect_move iso hit,H.reflect_move nice last]
  intro s hs
  rw [← mulVec_mulVec,mat_apply,mat_apply,fix s hs]
  exact H.reflect_fix (orth (ok s hs)) (orth (old s hs))

lemma cost [Fintype F] {Y : Type} {A : Input Y} {d : ℕ} {v : Y → V I F}
    (pos : 1≤d) (seen : Circuit.Vector A d v) (k : I) :
    Entries A (d+allowance I F) (fun y => D.patch k (v y)) := by
  have h := H.reflect_cost pos seen (D.item k)
  by_cases eq : D.item k=axis F i
  · simpa only [patch,eq,↓reduceIte] using
      (h.more (show d+7*pace I F≤d+allowance I F by unfold allowance; omega))
  simp only [patch,if_neg eq]
  have a := Entries.const (A:=A) (mat (H.reflect (D.item k) (axis F i)))
    (show 1≤d+7*pace I F by omega)
  exact (a.mul h).more (by unfold allowance; omega)

end ListData

theorem Partners.first_trials [Fintype F] (P : H.Partners S i j) (full : H.Full τ)
    (clean : H.Split S) : Nonempty (Trials τ S i) := by
  obtain ⟨D⟩ := P.list clean
  refine ⟨fun k x => H.B (D.item k) x≠0,D.patch,fun _ h => D.available full h P.left,?_,?_⟩
  · intro g fixed k hit
    exact D.works full P.pair.first P.left (H.preserves full g _ P.pair.first)
      (fun s hs => (H.fixed_pairing full fixed hs _).trans (P.left s hs)) k hit
  intro Y A d v pos seen k
  have test := forms_visible (H.B (D.item k)) pos seen
  exact ⟨(test (·≠0)).weaken (by unfold allowance; omega),D.cost pos seen k⟩

end
end DFA.Revision.MatrixGroup.Geometry
