import DFA.StableBias

/-!
# Propagation on simultaneous assignments

Projection commutes with every operation on the laws. Hence a
single tree of words works with every coordinate, even though
the coordinates need not be independent.
-/
namespace DFA.Averaging
noncomputable section
open Classical Function Sampling Finset
variable {H K X Y : Type} [Group H] [Group K]


def tree (M L : Law H) : ℕ → Law H
  | 0 => L
  | n+1 => raised M (tree M L n)

lemma project_twisted (π : H →* K) (M L : Law H) :
    Agrees (push π (twisted M L)) (twisted (push π M) (push π L)) := by
  intro f
  change L.avg (fun x => L.avg fun y => M.avg fun g => f (π (g⁻¹*⁅x,y⁆*g)))=
    L.avg (fun x => L.avg fun y => M.avg fun g => f ((π g)⁻¹*⁅π x,π y⁆*π g))
  simp only [map_mul,map_inv,map_commutatorElement]

lemma Agrees.trans {L M N : Law X} (a : Agrees L M) (b : Agrees M N) :
    Agrees L N := fun f => (a f).trans (b f)

lemma Agrees.times_many {L M : Law H} (a : Agrees L M) (n : ℕ) :
    Agrees (repeated L n) (repeated M n) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro f
    rw [repeated,repeated,times_avg,times_avg,a]
    exact M.congr (fun _ _ => ih _)

lemma project_raised (π : H →* K) (M L : Law H) :
    Agrees (push π (raised M L)) (raised (push π M) (push π L)) :=
  (push_repeat π _ 8).trans ((project_twisted π M L).times_many 8)

variable [Fintype K] {L M : Law H} {π : H →* K} {r : ℕ}

lemma projected (pf : commutator K=⊤) (a : Close (push π M)) (k : Bias (push π L) (1/64))
    (n : ℕ) : Sym (push π (tree M L (n+1))) ∧ Bias (push π (tree M L (n+1))) (1/64) := by
  have step (d : ℕ) (v : Bias (push π (tree M L d)) (1/64)) := stable pf a v
  have p : Bias (push π (tree M L n)) (1/64) := by
    induction n with
    | zero => exact k
    | succ d ih => exact (project_raised π M _).symm.bias (step d ih).2
  exact ⟨(project_raised π M _).symm.sym (step n p).1,
    (project_raised π M _).symm.bias (step n p).2⟩

def finalLaw (M L : Law H) (n r : ℕ) := repeated (tree M L (n+1)) (2^r)

theorem reachable (pf : commutator K=⊤) (a : Close (push π M)) (k : Close (push π L))
    (n : ℕ) (size : Fintype.card K≤2^r) (x : K) :
    (1:ℚ)/(2*2^r) ≤ (finalLaw M L n r).avg (fun u => bit (π u=x)) := by
  obtain ⟨s,b⟩ := projected pf a k.bias n
  have h := hit s b size x
  unfold Entropy.atom at h
  rw [← push_repeat π] at h
  exact h

lemma step_cost (M L : Law H) (n : ℕ) {x : H} (h : (tree M L (n+1)).ok x) :
    Cost {v | ∃ p, (tree M L n).ok p ∧ ∃ q, (tree M L n).ok q ∧
      ∃ g, M.ok g ∧ g⁻¹*⁅p,q⁆*g=v} 8 x := by
  refine (repeat_cost (twisted M (tree M L n)) 8 h).mono ?_
  rintro _ ⟨_,⟨p,hp,q,hq,rfl⟩,g,hg,rfl⟩
  exact ⟨p,hp,q,hq,g,hg,rfl⟩

section
variable [Fintype H]
def regular (H : Type) [Group H] [Fintype H] (n : ℕ) := tree (flat H) (flat H) n

theorem regular_diameter (pf : commutator H=⊤) (size : Fintype.card H≤2^r) (n : ℕ) :
    Diameter {z | (regular H n).ok z} (2^r) := by
  intro x
  cases n with
  | zero =>
    exact (Cost.letter (show (regular H 0).ok x from mem_univ _)).weaken Nat.one_le_two_pow
  | succ n =>
    let p := MonoidHom.id H
    have a : Close (push p (flat H)) := flat_close H
    have e := reachable pf a a n size x
    obtain ⟨y,h,yes⟩ := (finalLaw (flat H) (flat H) n r).pick (fun u => bit (p u=x))
    have eq : p y=x := by
      by_contra bad
      rw [bit_false bad] at yes
      exact (not_le.mpr (by positivity)) (e.trans yes)
    rw [← eq]
    exact repeat_cost (regular H (n+1)) _ h

end

end
end DFA.Averaging
