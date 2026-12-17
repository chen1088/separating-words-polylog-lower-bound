import DFA.SharedSignal

/-!
# Compiling a Boolean test on the whole support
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

def Works (a : X → ∀ i, G i) (z : ∀ i, G i) (r n b : ℕ) (P : I → Prop) :=
  Signals a z r n (Linear.rate n (initial (Fintype.card X) r b)) P (fun i => ¬P i)

lemma always (z0 : Cost (Set.range a) b z) : Works a z r n b (fun _ => True) := by
  have e := shared (P:=fun _ => True) (n:=n) r z0 [] (by simp) (by simp)
  exact e.reduce (fun _ _ => trivial) (fun _ h => (h trivial).elim)

lemma Works.join (h : Works a z r n b P) (k : Works a z r n b Q) :
    Works a z r (n+1) b (fun i => P i ∧ Q i) := by
  rw [Works,Linear.rate_next]
  exact (((show Signals _ _ _ _ _ _ _ from h).both k (initial_room _ _ _ _)).weaken
    (Nat.le_mul_of_pos_left _ (by decide : 0<2))).reduce (fun _ p => p)
    (fun _ u => not_and_or.mp u)

lemma Works.later (h : Works a z r n b P) : Works a z r (n+1) b P := by
  simpa only [and_self] using h.join h

lemma Works.neg (h : Works a z r n b P) (z0 : Cost (Set.range a) b z) :
    Works a z r (n+1) b (fun i => ¬P i) := by
  have e : Works a z r n b (fun _ => True) := always z0
  unfold Works at *
  intro v hv
  obtain ⟨w,price,yes,no⟩ := h.both h (initial_room _ _ _ _) v hv
  obtain ⟨u,c,t,_⟩ := e.both e (initial_room _ _ _ _) v hv
  rw [Linear.rate_next,two_mul]
  refine ⟨u*w⁻¹,c.mul price.inv,?_,?_⟩
  · intro i hi
    rw [Pi.mul_apply,Pi.inv_apply,no i (.inl hi),inv_one,mul_one,t i ⟨trivial,trivial⟩]
  intro i hi
  have p := not_not.mp hi
  rw [Pi.mul_apply,Pi.inv_apply,yes i ⟨p,p⟩,t i ⟨trivial,trivial⟩,mul_inv_cancel]

variable [Fintype I] [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)]

lemma compile (count : Fintype.card I≤2^q) (size : ∀ i, Fintype.card (G i)≤2^r)
    (all : Enough (fun _ => Set.univ) a) (z0 : Cost (Set.range a) t z)
    (p : Depth (Atom (Set.range a) t) d P) :
    Works a z r (testDepth (2^r) q+d) (Linear.budget (Fintype.card X) r t) P := by
  have base := z0.weaken (show t≤Linear.budget (Fintype.card X) r t from
    by unfold Linear.budget; omega)
  induction p with
  | truth => exact always base
  | atom p =>
    obtain ⟨w,len,h,miss⟩ := equality_leaves count (Nat.two_pow_pos _) size all z0 p
    have k := shared r base _ len (fun x hx =>
      ⟨(h x hx).1.weaken (Nat.le_add_left _ _),(h x hx).2⟩)
    exact k.reduce (fun _ hp => hp) miss
  | neg _ ih => exact ih.neg base
  | both _ _ ih ik => exact ih.join ik
  | later _ ih => exact ih.later

def wordCost (x r q d t : ℕ) :=
  2^r * Linear.rate (testDepth (2^r) q+d+1) (initial x r (Linear.budget x r t))

theorem switch (count : Fintype.card I≤2^q) (size : ∀ i, Fintype.card (G i)≤2^r)
    (all : Enough (fun _ => Set.univ) a) (z0 : Cost (Set.range a) t z)
    (p : Depth (Atom (Set.range a) t) d P) {v : ∀ i, G i}
    (ok : (pool a z r (testDepth (2^r) q+d)).ok v) :
    Cost (Set.range a) (wordCost (Fintype.card X) r q d t) (granted P v) := by
  have u := (compile count size all z0 p).later
  exact (Partial.bind (repeat_cost _ _ ok) u).complete

end
end DFA.Averaging
