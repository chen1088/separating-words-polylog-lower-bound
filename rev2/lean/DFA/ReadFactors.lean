import DFA.Reduction

/-!
# Testing the list of corrections

All the matrix labels are looked up in parallel, after the
reduction. The test accepts exactly when all correction matrices
and the remainder have labels. On failure no conditions are
placed on the value of the resulting word.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix Circuit Selector
open DFA.Schedule
variable {F I G Y : Type} [Field F] [Fintype I] [DecidableEq I]
    [Group G] {τ : G →* Square I F} {l n u d b : ℕ} {A : Input Y} {v : Y → Square I F}

structure Attempt (τ : G →* Square I F) (A : Input Y) (v : Y → Square I F) (n d : ℕ) where
  f : Y → ℕ → Letter τ
  yes : Y → Prop
  ready : ∀ y, ∀ x, v y=τ x → yes y
  sound : ∀ y, yes y → τ (product (word (f y)) n)=v y
  test : Depth A d yes
  seen : ∀ i<n, Seen A d (fun y => f y i)

namespace Reduction
variable [Fintype F] (R : Reduction τ l u)

def readTime (I F : Type) [Fintype I] [Fintype F] (d l u b : ℕ) :=
  time I F d l u+2*bits I+3*b+10+gain (l+1)

include R in
theorem attempt [Fintype G] (size : Fintype.card (Letter τ)≤2^b)
    (pos : 1≤d) (h : Entries A d v) :
    Nonempty (Attempt τ A v (l+1) (readTime I F d l u b)) := by
  let check (i : ℕ) (a : Letter τ) (y : Y) := R.written i (v y)=τ a.val
  have ask (i : ℕ) (a : Letter τ) :
      Depth A (time I F d l u+2*bits I) (check i a) :=
    (R.visible pos h i).test _
  have picks (i : ℕ) := Circuit.choice size (ask i) (identity τ)
  choose a pick see using picks
  let good (y : Y) := ∀ i : Fin (l+1), ∃ x, check i.val x y
  let f (y : Y) (i : ℕ) := direct l i (a i y)
  refine ⟨f,good,?_,?_,?_,?_⟩
  · intro y x eq i
    unfold check
    rw [eq]
    exact R.valid_all x _
  · intro y ok
    exact R.reconstruct (v y) (fun i => a i y) (fun i hi => pick _ _ (ok ⟨i,hi⟩))
  · have cap : Fintype.card (Fin (l+1))≤2^gain (l+1) := by
      rw [Fintype.card_fin]; exact field_size _
    exact (Depth.every cap (fun i => Depth.some_of size (ask i.val))).weaken
      (by unfold readTime; omega)
  · intro i _
    exact ((see i).map (direct l i)).more (by unfold readTime; omega)

end Reduction
end
end DFA.Revision.MatrixGroup
