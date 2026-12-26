import DFA.BooleanReader

/-!
# Spelling a list of outputs

Only one label wins at each position. We multiply all the
corresponding conditional words and then all the positions.
-/
namespace DFA.Revision.Circuit
noncomputable section
open Classical Function Sampling Selector Finset
open DFA.Schedule

variable {T X : Type} [Group T] {d e n m r : ℕ} {S : Set T} {v : T → X}

lemma live [Nontrivial T] (h : Diameter S d) : ∃ z∈S, z≠1 := by
  by_contra! none
  obtain ⟨x,nz⟩ := exists_ne (1:T)
  obtain ⟨w,rfl,_,hw⟩ := h x
  apply nz
  apply List.prod_eq_one
  intro z hz
  rcases hw z hz with t|t
  · exact none _ t
  exact inv_eq_one.mp (none _ t)

lemma one_value (g : X → T)
    (h : ∀ i, Sampling.Cost (probes T) n (branch (fun t => v t=i) (g i))) (s : Finset X) :
    Sampling.Cost (probes T) (s.card*n) (fun t => if v t∈s then g (v t) else 1) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [not_mem_empty,↓reduceIte]
    exact Sampling.Cost.one _ _
  | @insert i s hi ih =>
    rw [card_insert_of_not_mem hi,Nat.succ_mul]
    convert ih.mul (h i) using 1
    funext t
    rw [Pi.mul_apply]
    by_cases same : v t=i
    · simp [branch,same,hi]
    simp [branch,same]

def outCost (r d n e : ℕ) := r*(d*(2+4^n*e))

variable [Fintype T] [IsSimpleGroup T]

theorem spelling [Fintype X] (na : Nonabelian T) (pos : 1≤e)
    (diam : ClassDiameter T d) (size : Fintype.card X≤r)
    (h : Seen (sensor T e) n v) (g : X → T) :
    Sampling.Cost (probes T) (outCost r d n e) (g ∘ v) := by
  obtain ⟨S,cl,full⟩ := Deep.closed_set na
  have q := one_value g (fun i => boost (live full) cl pos diam (h.test i) (g i)) univ
  simp only [card_univ,mem_univ,↓reduceIte] at q
  exact q.weaken (Nat.mul_le_mul_right _ size)

theorem reader [Fintype X] (na : Nonabelian T) (pos : 1≤e)
    (diam : ClassDiameter T d) (size : Fintype.card X≤r)
    (f : ℕ → T → X) (g : X → T)
    (h : ∀ i<m, Seen (sensor T e) n (f i))
    (value : ∀ t, product (fun i => g (f i t)) m=t) :
    Control.ReadCost T (m*outCost r d n e) := by
  let u := fun i => g ∘ (f i)
  have q := Rows.cost_prod (u:=u) (fun i hi => spelling na pos diam size (h i hi) g)
  have eq : product u m = (fun t : T => t) :=
    funext fun t => (Rows.product_at u m t).trans (value t)
  rw [eq] at q
  exact q

end
end DFA.Revision.Circuit
