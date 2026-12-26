import DFA.LinearCircuit

/-!
# Gating an arbitrary signed word on all the assignments

The program which realizes a desired value may depend on the input.
The chosen word itself uses only positions in the original list.
-/
namespace DFA.Linear
noncomputable section
open Classical Sampling Selector
variable {I X : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)]
  {a : X → ∀ i, G i} {target : ∀ i, G i}
  {P : I → Prop} {r q t D : ℕ}

lemma available (gm : TwoClasses) (nonab : ∀ i, Nonabelian (G i))
    (all : Enough (fun _ => Set.univ) a) (target : ∀ i, G i) (n : ℕ) (i : I) :
    ∃ p : Program X, output a p n i=target i := by
  let f := Pi.evalMonoidHom G i
  obtain ⟨z,cover⟩ := gm (G i) (nonab i)
  have full : Function.Surjective (f ∘ a) := fun g => all i (Set.mem_univ g)
  obtain ⟨p,hp⟩ := program full (nonab i) cover (target i)
  exact ⟨p,(output_map f a p n).trans (hp n)⟩

variable [Fintype I] [Fintype X]

def bottom (r q : ℕ) := 2*Uniform.testDepth (2^r) q

def budget (x r t : ℕ) := t+1+Uniform.testLength x (2^r) t

theorem test_pair (count : Fintype.card I≤2^q) (size : ∀ i, Fintype.card (G i)≤2^r)
    (all : Enough (fun _ => Set.univ) a) (pos : 1≤t)
    (p : Program X) (test : Atom (Set.range a) t P) :
    Ready a p (bottom r q) (budget (Fintype.card X) r t) P := by
  obtain ⟨x,lx,fx,hx⟩ := Uniform.equality_leaves count (by positivity) size all
    ((letter a p.1.1).weaken pos) test
  obtain ⟨y,ly,fy,hy⟩ := Uniform.equality_leaves count (by positivity) size all
    ((letter a p.1.2).weaken pos) test
  let w := x.product y
  have len : w.length ≤ 2^bottom r q := by
    rw [bottom,two_mul,pow_add]
    exact (List.length_product x y).le.trans (Nat.mul_le_mul lx ly)
  have ok (u) (hu : u∈w) : Short a (budget (Fintype.card X) r t) u ∧
      ∀ i, P i → view u i = view (atHeight a p 0) i := by
    obtain ⟨v,w'⟩ := u
    obtain ⟨e,g⟩ := List.mem_product.mp hu
    obtain ⟨c,h⟩ := fx _ e
    obtain ⟨d,k⟩ := fy _ g
    exact ⟨⟨c.weaken (Nat.le_add_left _ _),d.weaken (Nat.le_add_left _ _)⟩,
      fun i hi => Prod.ext (h i hi) (k i hi)⟩
  refine (trial (by unfold budget; omega) _ _ len ok).reduce (fun _ h => h) ?_
  intro i hi
  obtain ⟨u,e,eq⟩ := hx i hi
  obtain ⟨v,k,eq'⟩ := hy i hi
  exact ⟨(u,v),List.mem_product.mpr ⟨e,k⟩,Prod.ext eq eq'⟩

def testCost (x r q D t : ℕ) := 2*rate (bottom r q+D) (budget x r t)+4

theorem conditional (count : Fintype.card I≤2^q) (size : ∀ i, Fintype.card (G i)≤2^r)
    (all : Enough (fun _ => Set.univ) a) (pos : 1≤t)
    (p : Program X) (test : Depth (Atom (Set.range a) t) D P) :
    Cost (Set.range a) (testCost (Fintype.card X) r q D t)
      (granted P (output a p (bottom r q+D))) := by
  have h := boolean (by unfold budget; omega)
    (fun _ => test_pair count size all pos p) test
  exact (Signal.readout h p.2.2).complete

omit [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype I] in
theorem baseline (a : X → ∀ i, G i) (r q D : ℕ) (p : Program X) :
    Cost (Set.range a) (testCost (Fintype.card X) r q D 1)
      (output a p (bottom r q+D)) := by
  have h := truth a p (bottom r q+D) (show 1≤budget (Fintype.card X) r 1 by unfold budget; omega)
  obtain ⟨w,c,e,_⟩ := Signal.readout h p.2.2
  exact (show w = output a p (bottom r q+D) from funext (fun i => e i trivial)) ▸ c

def depth (l D : ℕ) := l+2+D+1

def testCap (x r q l D t : ℕ) := testCost x r q (depth l D) 1 + t + 1

def gateCost (x r q l D t : ℕ) := 2^l*testCost x r q (depth l D) (testCap x r q l D t)

theorem universal_gate (gm : TwoClasses) (count : Fintype.card I≤2^q)
    (size : ∀ i, Fintype.card (G i)≤2^r) (nonab : ∀ i, Nonabelian (G i))
    (all : Enough (fun _ => Set.univ) a) (cost : Cost (Set.range a) t target)
    (test : Depth (Atom (Set.range a) t) D P) {l : ℕ} (cap : Fintype.card (Program X)≤2^l) :
    Cost (Set.range a) (gateCost (Fintype.card X) r q l D t) (granted P target) := by
  let x := Fintype.card X
  let b := testCap x r q l D t
  let d := l+2+D
  let v (p : Program X) := output a p (bottom r q+depth l D)
  have bound : testCost x r q (depth l D) 1+t≤b := Nat.le_succ _
  have matchD (p : Program X) : Depth (Atom (Set.range a) b) 0 (fun i => v p i=target i) :=
    atom_eq (baseline a _ _ _ p) cost bound
  obtain ⟨pick,good,which⟩ := choose_first cap (fun p i => v p i=target i) matchD
    (available gm nonab all target _)
  have term : Depth (Atom (Set.range a) b) d P :=
    (Uniform.widen test ((Nat.le_add_left t _).trans bound)).weaken (Nat.le_add_left _ _)
  have one (p : Program X) : Cost (Set.range a) (testCost x r q (depth l D) b)
      (granted (fun i => pick i=p) (granted P target)) := by
    have chosen := (which p).weaken (by unfold d; omega : 0+l+2≤d)
    have h := conditional count size all (Nat.succ_pos _) p (chosen.both term)
    have eq : granted (fun i => pick i=p) (granted P target) =
        granted (fun i => pick i=p ∧ P i) (v p) := by
      funext i
      by_cases f : pick i=p
      · subst p
        simp [granted,good i]
      simp [granted,f]
    rw [eq]
    exact h
  exact (unique_branch pick (granted P target) one).weaken (Nat.mul_le_mul_right _ cap)

end
end DFA.Linear
