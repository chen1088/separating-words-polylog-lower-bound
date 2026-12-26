import DFA.SignalDepth

/-!
# A simultaneous gate without a conjugacy-class covering hypothesis

Choose the values of the words before specifying the Boolean test.
A test may therefore compare a candidate with the desired output
and select the first match. Each seed costs one list of candidates.
-/
namespace DFA.Averaging
noncomputable section
open Classical Function Sampling Finset
variable {H K X Y : Type} [Group H] [Group K]
open NormalWords Selector
variable {I : Type} {G : I → Type} [∀ i, Group (G i)] [Fintype X]
  {a : X → ∀ i, G i} {r q n d j t : ℕ} {z : ∀ i, G i}
open Uniform
variable {P Q P' Q' : I → Prop} {b : ℕ}

variable [Fintype I] [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)]
    {u : ∀ i, G i} {l : ℕ}

abbrev Candidates (X : Type) (r q : ℕ) := X × Fin (2*2^r*(q+1))

lemma lists (count : Fintype.card I≤2^q) (size : ∀ i, Fintype.card (G i)≤2^r)
    (na : ∀ i, Nonabelian (G i)) (all : Enough (fun _ => Set.univ) a)
    (u : ∀ i, G i) (n : ℕ) :
    ∃ v : Candidates X r q → ∀ i, G i, (∀ i, ∃ j, v j i=u i) ∧
      (∀ j, (pool a (a j.1) r n).ok (v j)) := by
  choose w len ok hit using fun x => projection_list count size na all u n (a x)
  let v (j : Candidates X r q) := (w j.1)[j.2.val]'(by rw [len]; exact j.2.isLt)
  refine ⟨v,?_,fun j => ok _ _ (List.getElem_mem _)⟩
  intro i
  obtain ⟨y,hy⟩ := exists_ne (1 : G i)
  obtain ⟨x,hx⟩ := all i (Set.mem_univ y)
  have nz : a x i≠1 := (show a x i=y from hx) ▸ hy
  obtain ⟨z,hz,e⟩ := hit x i nz
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
  exact ⟨(x,⟨j,(len x) ▸ hj⟩),e⟩

def cap (x r q l d t : ℕ) := wordCost x r q (Linear.depth l d) 1+t+1

def fee (x r q l d t : ℕ) := 2^l * wordCost x r q (Linear.depth l d) (cap x r q l d t)

theorem universal (count : Fintype.card I≤2^q) (size : ∀ i, Fintype.card (G i)≤2^r)
    (na : ∀ i, Nonabelian (G i)) (all : Enough (fun _ => Set.univ) a)
    (cost : Cost (Set.range a) t u) (test : Depth (Atom (Set.range a) t) d P)
    (few : Fintype.card (Candidates X r q)≤2^l) :
    Cost (Set.range a) (fee (Fintype.card X) r q l d t) (granted P u) := by
  let x := Fintype.card X
  let b := cap x r q l d t
  let e := l+2+d
  obtain ⟨v,good,ok⟩ := lists count size na all u (testDepth (2^r) q+Linear.depth l d)
  have basic (j) : Cost (Set.range a) (wordCost x r q (Linear.depth l d) 1) (v j) := by
    have s := switch count size all (Linear.letter a j.1)
      (Depth.truth.weaken (Nat.zero_le (Linear.depth l d))) (ok j)
    rwa [show granted (fun _ => True) (v j)=v j by ext i; simp [granted]] at s
  have bound : wordCost x r q (Linear.depth l d) 1+t≤b := Nat.le_succ _
  have matchD (j) : Depth (Atom (Set.range a) b) 0 (fun i => v j i=u i) :=
    atom_eq (basic _) cost bound
  obtain ⟨pick,win,which⟩ := choose_first few (fun j i => v j i=u i) matchD good
  have term : Depth (Atom (Set.range a) b) e P :=
    (widen test ((Nat.le_add_left t _).trans bound)).weaken (Nat.le_add_left _ _)
  have one (j) : Cost (Set.range a) (wordCost x r q (Linear.depth l d) b)
      (granted (fun i => pick i=j) (granted P u)) := by
    have chosen := (which j).weaken (by unfold e; omega : 0+l+2≤e)
    have h := switch count size all ((Linear.letter a j.1).weaken (Nat.succ_pos _))
      (chosen.both term) (ok j)
    have eq : granted (fun i => pick i=j) (granted P u) =
        granted (fun i => pick i=j ∧ P i) (v j) := by
      funext i
      by_cases f : pick i=j
      · subst j
        simp [granted,win i]
      simp [granted,f]
    rwa [eq]
  exact (unique_branch pick (granted P u) one).weaken (Nat.mul_le_mul_right _ few)

end
end DFA.Averaging
