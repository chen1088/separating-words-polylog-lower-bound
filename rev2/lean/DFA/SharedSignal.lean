import DFA.BaseWalk

/-!
# One bottom test feeds every initial signal

A leaf changes just one letter. Every product of its conjugates
therefore vanishes at the same failed test. The other inputs keep
the full distribution used by the commutator tree.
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

def Signals (a : X → ∀ i, G i) (z : ∀ i, G i) (r n b : ℕ) (P Q : I → Prop) :=
  ∀ v, (tree (draw a r) (spread a z r) n).ok v → Partial (Set.range a) P Q b v

lemma start (h : Partial (Set.range a) P Q b z) :
    Signals a z r 0 (baseCost (Fintype.card X) r*(2+b)) P Q := by
  intro v hv
  have cost : Cost (Set.range (fun x => a x*z*(a x)⁻¹)) (baseCost (Fintype.card X) r) v :=
    draw_cost hv
  apply Partial.bind cost
  rintro _ ⟨x,rfl⟩
  exact h.conj (Cost.letter (Set.mem_range_self _))

lemma Signals.reduce (h : Signals a z r n b P Q) (p : ∀ i, P' i → P i)
    (q : ∀ i, Q' i → Q i) : Signals a z r n b P' Q' :=
  fun _ e => (h _ e).reduce p q

lemma Signals.weaken (h : Signals a z r n b P Q) (le : b≤d) : Signals a z r n d P Q :=
  fun _ e => (h _ e).weaken le

lemma Signals.both (h : Signals a z r n b P Q) (k : Signals a z r n b P' Q')
    (room : baseCost (Fintype.card X) r≤b) :
    Signals a z r (n+1) (64*b) (fun i => P i ∧ P' i) (fun i => Q i ∨ Q' i) := by
  intro v hv
  apply Partial.weaken (d:=8*(2*b+(2*b+2*b))) _ (by omega)
  apply Partial.bind (step_cost _ _ _ hv)
  rintro _ ⟨p,hp,q,hq,g,hg,rfl⟩
  have u := ((h p hp).inv.both (k q hq).inv).conj ((draw_cost hg).weaken room).inv
  rw [inv_inv,bracket,mul_inv_rev,inv_inv,inv_inv,← mul_assoc] at u
  simpa only [commutatorElement_def,mul_assoc] using u

def initial (x r b : ℕ) := baseCost x r*(2+b)

lemma initial_room (x r b n : ℕ) : baseCost x r≤Linear.rate n (initial x r b) :=
  (Nat.le_mul_of_pos_right _ (by omega : 0<2+b)).trans (Linear.rate_ge _ _)

lemma shared (r : ℕ) (base : Cost (Set.range a) b z)
    (w : List (∀ i, G i)) (len : w.length≤2^n)
    (ok : ∀ v∈w, Cost (Set.range a) b v ∧ ∀ i, P i → v i=z i) :
    Signals a z r n (Linear.rate n (initial (Fintype.card X) r b)) P (zeros w) := by
  induction n generalizing w with
  | zero =>
    rw [Linear.rate,pow_zero,one_mul]
    apply start
    cases w with
    | nil => exact ⟨z,base,fun _ _ => rfl,fun i h => by simp [zeros] at h⟩
    | cons u t =>
      have e0 : t=[] := List.length_eq_zero_iff.mp (by simpa using len)
      subst t
      obtain ⟨p,k⟩ := ok u List.mem_cons_self
      exact ⟨u,p,k,fun i h => by simpa [zeros] using h⟩
  | succ n ih =>
    let x := w.take (2^n)
    let y := w.drop (2^n)
    have join : w=x++y := (List.take_append_drop (2^n) w).symm
    have lx : x.length≤2^n := by simp [x]
    have ly : y.length≤2^n := by
      rw [pow_succ] at len
      simp only [y,List.length_drop]
      omega
    have f := ih x lx (fun _ hu => ok _ (by rw [join]; exact List.mem_append_left _ hu))
    have g := ih y ly (fun _ hu => ok _ (by rw [join]; exact List.mem_append_right _ hu))
    rw [Linear.rate_next]
    apply ((f.both g (initial_room _ _ _ _)).weaken (Nat.le_mul_of_pos_left _
      (by decide : 0<2))).reduce (fun _ hp => ⟨hp,hp⟩)
    rintro i ⟨u,hu,zero⟩
    rw [join,List.mem_append] at hu
    exact hu.imp (fun h => ⟨u,h,zero⟩) (fun h => ⟨u,h,zero⟩)

end
end DFA.Averaging
