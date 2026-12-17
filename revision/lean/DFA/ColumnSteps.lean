import DFA.ColumnPlan

/-!
# One correction and the whole reduction

We select a trial on the space of all possible column values.
Substitution into a larger circuit then adds its depth. This fixes
a single reduction for all inputs and all scalar candidates.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix Circuit Selector
variable {F I G : Type} [Field F] [Fintype F] [Fintype I] [DecidableEq I] [Group G]
    {τ : G →* Square I F} {S : Set I} {i : I} {l : ℕ}

structure Step (τ : G →* Square I F) (S : Set I) (i : I) where
  patch : Square I F → Square I F
  price : CheapStep patch (64*pace I F)
  valid : ∀ g, Fixed (τ g) S → ∃ a : Letter τ, τ a.val=patch (τ g) ∧
    Fixed (τ (a.val*g)) (insert i S)

theorem Trials.select (D : Trials τ S i) : Nonempty (Step τ S i) := by
  have h := D.cost _ (coordinates I F) 1 id le_rfl visible
  obtain ⟨f,ok,read⟩ := Circuit.choice (bits_cap I) (fun j => (h j).1) i
  let R (v : V I F) := D.patch (f v) v
  have table : Entries (coordinates I F) (64*pace I F) R := by
    have make (j : I) := (h j).2.more
      (Nat.le_add_right (1+allowance I F) (3*bits I+10))
    apply (Entries.select (bits_cap I) read (g:=fun j v => D.patch j v)
      (fun j => (make j).more (by omega))).more
    unfold allowance
    have low := pace_pos I F
    have scale := cost_index I F
    omega
  refine ⟨fun M => R (M *ᵥ axis F i),?_,?_⟩
  · intro Y A d M _ hv r s P
    exact pull (read_axis hv i) (table r s P)
  intro g hg
  obtain ⟨⟨a,ha⟩,corrected,fixed⟩ := D.valid g hg _ (ok _ (D.exists_good g hg))
  refine ⟨a,ha,fun j hj => ?_⟩
  rw [map_mul,← mulVec_mulVec,ha]
  rcases hj with rfl|h
  · exact corrected
  rw [hg j h]
  exact fixed j h

theorem Order.reduce (o : Order I l)
    (trials : ∀ k<l, Nonempty (Trials τ (earlier o.name k) (o.name k))) :
    Nonempty (Reduction τ l (64*pace I F)) := by
  let step (k : ℕ) (h : k<l) := Classical.choice ((Classical.choice (trials k h)).select)
  let R (k : ℕ) := if h : k<l then (step k h).patch else id
  refine ⟨R,fun k g => Fixed (τ g) (earlier o.name k),?_,?_,?_,?_⟩
  · rintro g j ⟨k,h,_⟩
    omega
  · obtain ⟨s,t,last⟩ := o.tail
    exact fun _ h => at_end h last
  · intro k h g fixed
    simpa only [R,dif_pos h,earlier_succ] using (step k h).valid g fixed
  intro k h
  rw [show R k=(step k h).patch from dif_pos h]
  exact (step k h).price

end
end DFA.Revision.MatrixGroup
