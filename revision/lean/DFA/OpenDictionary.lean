import DFA.Costs

/-!
# Recovering a dictionary without a list of isomorphism types
-/

/-! Arbitrary collections of inputs have only doubly exponentially
many different marked permutation tables. We retain representatives
only during compilation. None of the words learns their indices. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling Equiv Function
variable {H : Type} [Group H] [Fintype H] {q r c : ℕ}

abbrev Sym (q : ℕ) := Perm (Fin q)

lemma regular (small : Fintype.card H≤q) :
    ∃ f : H →* Sym q, Injective f := by
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le (small.trans_eq (Fintype.card_fin q).symm)
  let e := Equiv.ofInjective i i.injective
  refine ⟨(Perm.extendDomainHom e).comp (MulAction.toPermHom H H),?_⟩
  intro x y he
  have h := Perm.extendDomainHom_injective e he
  have b : x*1=y*1 := DFunLike.congr_fun h 1
  simpa using b

variable {I X : Type} {G : I → Type} [∀ i, Group (G i)]

structure Sample (a : ∀ i, X → G i) (q : ℕ) where
  J : Type
  [finite : Fintype J]
  pick : J → I
  index : I → J
  code : ∀ i, G i →* Sym q
  inj : ∀ i, Injective (code i)
  same : ∀ i, code (pick (index i)) ∘ a (pick (index i)) = code i ∘ a i

attribute [instance] Sample.finite

theorem sample [Fintype X] [∀ i, Fintype (G i)] (a : ∀ i, X → G i)
    (small : ∀ i, Fintype.card (G i)≤2^r) (width : Upper r c (Fintype.card X)) :
    ∃ s : Sample a (2^r), Fintype.card s.J≤2^(2^((2+c)*(r+1))) := by
  choose f inj using fun i => regular (small i)
  let e := fun i => f i ∘ a i
  let J := Set.range e
  letI : Fintype J := Fintype.ofFinite J
  have has (j : J) : ∃ i, e i=j.val := j.property
  choose pick hp using has
  let s : Sample a (2^r) :=
    ⟨J,pick,Set.rangeFactorization e,f,inj,fun i => hp (Set.rangeFactorization e i)⟩
  refine ⟨s,?_⟩
  have k : Upper r 1 (2^r) := Upper.initial le_rfl
  have sym : Fintype.card (Sym (2^r)) ≤ 2^((2^r)*(2^r)) := by
    apply (Fintype.card_le_of_injective
      (fun z : Sym (2^r) => (z : Fin (2^r) → Fin (2^r))) (fun _ _ h => Equiv.ext (congrFun h))).trans
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  apply (Fintype.card_le_of_injective (Subtype.val : J → X → Sym (2^r))
    Subtype.val_injective).trans
  rw [Fintype.card_fun]
  apply (Nat.pow_le_pow_left sym _).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (((k.mul k).mul width).out)

end
end DFA.Uniform

/-! Transport short words, signed tests and Boolean computations
between a table and its representative. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector Inverting
variable {I X : Type} {G : I → Type} [∀ i, Group (G i)]
  {q r c d b a n : ℕ} {A : X → ∀ i, G i}
  {u v : ∀ i, G i} {P : I → Prop}

lemma transport {H K : Type} [Group H] [Group K] (f : H →* K) (x : X → H) (w : List X) :
    f (val x w) = val (f ∘ x) w := by
  simp [val,map_list_prod,List.map_map]

lemma transport_signs {H K : Type} [Group H] [Group K] (f : H →* K) (x : X → H)
    (w : Signed X) : f (val (signs x) w) = val (signs (f ∘ x)) w := by
  rw [transport]
  congr 1
  funext y
  cases y with | mk x b => cases b <;> simp [signs]

def restrict {J : Type} (G : I → Type) [∀ i, Group (G i)] (p : J → I) :
    (∀ i, G i) →* (∀ j, G (p j)) where
  toFun w j := w (p j)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma cost_restrict {J : Type} (p : J → I) (h : Sampling.Cost (Set.range A) n u) :
    Sampling.Cost (Set.range (restrict G p ∘ A)) n (restrict G p u) := by
  rw [Set.range_comp]
  exact h.project _

lemma depth_restrict {J : Type} (p : J → I) (h : Depth (Atom (Set.range A) n) d P) :
    Depth (Atom (Set.range (restrict G p ∘ A)) n) d (fun j => P (p j)) := by
  induction h with
  | atom h =>
    obtain ⟨w,hw,rfl⟩ := h
    exact .atom ⟨_,cost_restrict p hw,rfl⟩
  | truth => exact .truth
  | neg _ ih => exact .neg ih
  | both _ _ ih ig => exact .both ih ig
  | later _ ih => exact .later ih

variable (s : Sample (atInput A) q)
include s

lemma Sample.equation (h : Sampling.Cost (Set.range A) n u) (i : I) :
    s.code (s.pick (s.index i)) (u (s.pick (s.index i))) = s.code i (u i) := by
  obtain ⟨w,_,rfl⟩ := spell h
  rw [evaluate_signs,evaluate_signs,transport_signs,transport_signs,s.same]

lemma Sample.truth (h : Depth (Atom (Set.range A) n) d P) (i : I) :
    P (s.pick (s.index i)) ↔ P i := by
  induction h with
  | atom h =>
    obtain ⟨w,k,rfl⟩ := h
    have e := s.equation k i
    exact (s.inj _).eq_iff.symm.trans (by rw [map_one,e,←map_one (s.code i)]; exact (s.inj _).eq_iff)
  | truth => rfl
  | neg _ ih => exact not_congr ih
  | both _ _ ih ig => exact and_congr ih ig
  | later _ ih => exact ih

lemma Sample.lift (h : Sampling.Cost (Set.range (restrict G s.pick ∘ A)) n (restrict G s.pick u))
    (eq : ∀ i, s.code (s.pick (s.index i)) (u (s.pick (s.index i))) = s.code i (u i)) :
    Sampling.Cost (Set.range A) n u := by
  obtain ⟨w,l,e⟩ := spell h
  apply literal_cost l
  intro i
  let j := s.index i
  have g := congrFun e j
  rw [evaluate_signs] at g
  change val (signs (atInput A (s.pick (s.index i)))) w=u (s.pick (s.index i)) at g
  apply s.inj i
  rw [← eq,g.symm,transport_signs,transport_signs,s.same]

end
end DFA.Uniform

/-! Completeness of a dictionary and correctness of a tuple of
positive inverses descend from representative marked tables. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector Inverting
variable {I X : Type} {G : I → Type} [∀ i, Group (G i)]
  {q r c d b a n : ℕ} {A : X → ∀ i, G i}
  {u v : ∀ i, G i} {P : I → Prop}

variable {x : ∀ i, X → G i} (s : Sample x q)

lemma generating_range {H K : Type} [Group H] [Group K] (f : H →* K) {z : X → H}
    (gen : Subgroup.closure (Set.range z)=⊤) :
    Subgroup.closure (Set.range (f ∘ z))=f.range := by
  rw [Set.range_comp,←MonoidHom.map_closure,gen,MonoidHom.range_eq_map]

lemma Sample.induced (gen : ∀ i, Subgroup.closure (Set.range (x i))=⊤) (i : I) :
    (s.code (s.pick (s.index i))).range = (s.code i).range := by
  rw [← generating_range _ (gen _),← generating_range _ (gen _),s.same]

lemma Sample.cover {Y : Type} {D : Y → List X}
    (gen : ∀ i, Subgroup.closure (Set.range (x i))=⊤)
    (hit : Enough (fun _ => Set.univ) (mark (fun j => x (s.pick j)) D)) :
    Enough (fun _ => Set.univ) (mark x D) := by
  intro i g _
  have m : s.code i g ∈ (s.code (s.pick (s.index i))).range :=
    (s.induced gen i).symm ▸ (show s.code i g ∈ (s.code i).range from ⟨g,rfl⟩)
  obtain ⟨v,hv⟩ := m
  obtain ⟨y,hy⟩ := hit (s.index i) (Set.mem_univ v)
  change val (x (s.pick (s.index i))) (D y)=v at hy
  refine ⟨y,s.inj i ?_⟩
  change s.code i (val (x i) (D y))=s.code i g
  rw [←hv,←hy,transport,transport,s.same]

lemma Sample.correct {P : Tuple X} (ok : ∀ j, Correct (x (s.pick j)) P) :
    ∀ i, Correct (x i) P := by
  intro i y
  apply s.inj i
  have h := congrArg (s.code (s.pick (s.index i))) (ok (s.index i) y)
  rw [transport,s.same,map_inv] at h
  rw [transport,map_inv,h,show s.code (s.pick (s.index i)) (x (s.pick (s.index i)) y)=
    s.code i (x i y) from congrFun (s.same i) y]

end
end DFA.Uniform

/-! No constraint on the cardinality of the family. The restriction
and return use only marked word values and equality tests. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector
variable {I X Y : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype X] [Fintype Y]
  {A : X → ∀ i, G i} {r a b c d t : ℕ} {u v z : ∀ i, G i} {P : I → Prop}

structure Context (A : X → ∀ i, G i) (r c : ℕ) : Prop where
  width : Upper r c (Fintype.card X)
  size : ∀ i, Fintype.card (G i)≤2^r
  nonab : ∀ i, Nonabelian (G i)
  all : Enough (fun _ => Set.univ) A

def charge (c d : ℕ) := basicCharge (2+c) d

theorem Context.gate [Fact Linear.TwoClasses] {D : ℕ} (ctx : Context A r c) (len : Upper (scale r) a t)
    (dep : D≤d*(r+1)) (cost : Cost (Set.range A) t z)
    (test : Depth (Atom (Set.range A) t) D P) :
    Cost (Set.range A) (allowance r (a+charge c d)) (granted P z) := by
  obtain ⟨s,h⟩ := sample (atInput A) ctx.size ctx.width
  have small : Limited (restrict G s.pick ∘ A) r (2+c) :=
    ⟨h,ctx.width.mono (by omega),fun j => ctx.size (s.pick j),fun j => ctx.nonab (s.pick j),
      fun j => ctx.all (s.pick j)⟩
  have e := small.gate len dep (cost_restrict s.pick cost) (depth_restrict s.pick test)
  apply s.lift e
  intro i
  simp only [granted,s.truth test i]
  split
  · exact s.equation cost i
  rw [map_one,map_one]

end
end DFA.Uniform

/-! A complete list of bounded length, even when the set of
marked inputs is infinite. This extension retains the original letters. -/
namespace DFA.Uniform
noncomputable section
open Classical Bounds Sampling NormalWords Selector
variable {I X Y : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype X] [Fintype Y]
  {A : X → ∀ i, G i} {r a b c d t : ℕ} {u v z : ∀ i, G i} {P : I → Prop}

abbrev Expanded (X : Type) (r c : ℕ) :=
  Alphabet X Unit (2^r) (2^((2+c)*(r+1))) (2^r)

lemma expanded_width (small : Upper r c (Fintype.card X)) :
    Upper r (c+9) (Fintype.card (Expanded X r c)) := by
  have v : Upper r 1 (2^r) := Upper.initial le_rfl
  have p : Upper r (2+c) (2^((2+c)*(r+1))) := ⟨le_rfl⟩
  rw [letters]
  exact (small.add (short_list (p.add v) v)).mono (by omega)

theorem open_dictionary (x : ∀ i, X → G i)
    (gen : ∀ i, Subgroup.closure (Set.range (x i))=⊤)
    (small : Upper r c (Fintype.card X)) (size : ∀ i, Fintype.card (G i)≤2^r)
    (nonab : ∀ i, Nonabelian (G i)) :
    ∃ D : Expanded X r c → List X, (∀ j, D (.inl j)=[j]) ∧
      (∀ j, Upper r (c+87) (D j).length) ∧ Context (mark x D) r (c+9) := by
  obtain ⟨s,count⟩ := sample x size small
  have env := bounded_sampler _ (Nat.two_pow_pos r) (G:=fun j => G (s.pick j))
    (fun j => size (s.pick j))
  obtain ⟨D,orig,bd,has⟩ := env.enlarge count (fun j => x (s.pick j))
    (fun j => (finite_diameter (gen (s.pick j))).weaken (size _))
  refine ⟨D,orig,?_,expanded_width small,size,nonab,s.cover gen has⟩
  intro j
  have v : Upper r 1 (2^r) := Upper.initial le_rfl
  have k := (((short_walk small v).times 1).plus).mono (show 1+(c+85)+1≤c+87 by omega)
  exact ⟨(bd j).trans k.out⟩

end
end DFA.Uniform
