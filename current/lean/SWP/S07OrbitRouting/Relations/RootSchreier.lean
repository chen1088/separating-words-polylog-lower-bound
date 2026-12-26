import SWP.S05SimpleGroups.DegreeSection
import SWP.S05SimpleGroups.GatePolynomial
import SWP.S06FactorActions.Schedules.Schedule
import SWP.Foundations.Mathlib.Fintypes

/-! # Finite multiplication checks along a stabilizer chain

A table of selected products is enough for our application. A function
respecting the table agrees on the indicated generators with a genuine
homomorphism. One can also require agreement on any specified element
at the cost of one extra product per step of the chain.
-/

namespace SWP.RootSchreier
open SWP.PositiveWalk
open SWP.Section (Hom)
open SWP.Support (Action)

section
open SWP.Counting (Stab Orbit)
variable {n d m t c : Nat} {G : FinGroup n} {H : Fin n → Prop} {A : Action G d} {T : FinGroup m}
  {i : Fin d} {x y : Fin n}

theorem collect {α β : Type} [DecidableEq β] {s : Finset α}
    {P : α → Finset β → Prop} (each : ∀ x ∈ s, ∃ t : Finset β, t.card ≤ c ∧ P x t) :
    ∃ u : Finset β, u.card ≤ s.card*c ∧ ∀ x ∈ s, ∃ t, t ⊆ u ∧ P x t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨u,size,ok⟩ := ih (fun y hy => each y (Finset.mem_insert_of_mem hy))
    obtain ⟨t,le,h⟩ := each x (Finset.mem_insert_self _ _)
    refine ⟨u ∪ t,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hx,Nat.succ_mul]
      exact Nat.le_trans (Finset.card_union_le _ _) (Nat.add_le_add size le)
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | ys
    · exact ⟨t,Finset.subset_union_right,h⟩
    obtain ⟨v,sub,e⟩ := ok y ys
    exact ⟨v,Finset.Subset.trans sub Finset.subset_union_left,e⟩

abbrev Products (n : Nat) := Finset (Fin n × Fin n)

def Checks (G : FinGroup n) (T : FinGroup m) (e : Fin n → Fin m) (s : Products n) :=
  ∀ x y, (x,y) ∈ s → e (G.mul x y) = T.mul (e x) (e y)

theorem Checks.mono {e : Fin n → Fin m} {s u : Products n} (p : Checks G T e u)
    (sub : s ⊆ u) : Checks G T e s := fun x y h => p x y (sub h)

theorem Checks.unit {e : Fin n → Fin m} {s : Products n} (p : Checks G T e s)
    (h : (G.one,G.one) ∈ s) : e G.one = T.one := by
  have a := p _ _ h
  rw [G.one_mul] at a
  have l := congrArg (T.mul (T.inv (e G.one))) a
  rw [← T.mul_assoc,T.inv_mul,T.one_mul] at l
  exact l.symm

def Induction (G : FinGroup n) (H : Fin n → Prop) (B : Finset (Fin n)) :=
  ∀ P : Fin n → Prop, P G.one → (∀ b ∈ B, ∀ y, H y → P y → P (G.mul b y)) →
    ∀ x, H x → P x

def Agreement (G : FinGroup n) (H : Fin n → Prop) (B : Finset (Fin n))
    (x : Fin n) (s : Products n) :=
  ∀ {m} (T : FinGroup m) (e f : Fin n → Fin m), Checks G T e s → Hom G H T f →
    (∀ b ∈ B, f b = e b) → f x = e x

def ruleCount (d t : Nat) := 1+t*((1+t*d)*d*(t+3))

set_option genInjectivity false in
structure Chain (G : FinGroup n) (H : Fin n → Prop) (d t : Nat) where
  group : FiniteSubgroup G H
  B : Finset (Fin n)
  R : Products n
  mem : ∀ b ∈ B, H b
  size : B.card ≤ 1+t*d
  cost : R.card ≤ ruleCount d t
  unit : (G.one,G.one) ∈ R
  gen : Induction G H B
  extend : ∀ {m} (T : FinGroup m) (e : Fin n → Fin m), Checks G T e R →
    ∃ f, Hom G H T f ∧ ∀ b ∈ B, f b = e b
  test : ∀ x, H x → ∃ s : Products n, s.card ≤ t+1 ∧ Agreement G H B x s

theorem bottom (sub : FiniteSubgroup G H) (triv : ∀ x, H x → x = G.one) (d) :
    Nonempty (Chain G H d 0) := by
  refine ⟨⟨sub,{G.one},{(G.one,G.one)},?_,by simp,by simp [ruleCount],by simp,?_,?_,?_⟩⟩
  · intro b hb
    rw [Finset.mem_singleton.mp hb]
    exact sub.1
  · intro P one _ x hx
    rw [triv x hx]
    exact one
  · intro m T e h
    refine ⟨fun _ => T.one,fun _ _ _ _ => (T.one_mul _).symm,?_⟩
    intro b hb
    rw [Finset.mem_singleton.mp hb]
    exact (h.unit (by simp)).symm
  intro x hx
  refine ⟨∅,by simp,?_⟩
  intro m T e f _ _ eq
  exact eq x (Finset.mem_singleton.mpr (triv x hx))

set_option genInjectivity false in
structure Reps (A : Action G d) (H : Fin n → Prop) (i : Fin d) where
  R : Finset (Fin n)
  size : R.card ≤ d
  mem : ∀ r ∈ R, H r
  rep : Fin n → Fin n
  listed : ∀ x, rep x ∈ R
  same : ∀ x y, A.act x i = A.act y i → rep x = rep y
  acts : ∀ x, H x → A.act (rep x) i = A.act x i
  one : rep G.one = G.one

theorem transversal (A : Action G d) (sub : FiniteSubgroup G H) (i : Fin d) :
    Nonempty (Reps A H i) := by
  have each (y : Fin d) : ∃ r, H r ∧ (Orbit A H i y → A.act r i = y) ∧
      (y = i → r = G.one) := by
    by_cases h : y = i
    · exact ⟨G.one,sub.1,fun _ => (A.one i).trans h.symm,fun _ => rfl⟩
    by_cases ok : Orbit A H i y
    · obtain ⟨r,hr,e⟩ := ok
      exact ⟨r,hr,fun _ => e,fun e => (h e).elim⟩
    exact ⟨G.one,sub.1,fun e => (ok e).elim,fun _ => rfl⟩
  obtain ⟨r,h⟩ := Classical.axiomOfChoice each
  refine ⟨⟨Finset.univ.image r,?_,?_,fun x => r (A.act x i),
    fun x => Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,
    fun _ _ e => congrArg r e,fun x hx => (h _).2.1 ⟨x,hx,rfl⟩,(h _).2.2 (A.one _)⟩⟩
  · exact Nat.le_trans Finset.card_image_le (by simp)
  intro x hx
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
  exact (h y).1

namespace Reps
variable (D : Reps A H i)

def tail (x) := G.mul (G.inv (D.rep x)) x

theorem mem_rep (x) : H (D.rep x) := D.mem _ (D.listed x)

theorem tail_mem (sub : FiniteSubgroup G H) (hx : H x) : Stab A H i (D.tail x) := by
  refine ⟨sub.2.1 _ _ (sub.2.2 _ (D.mem_rep x)) hx,?_⟩
  unfold tail
  rw [A.mul,← D.acts x hx,A.undo]

theorem split (x) : G.mul (D.rep x) (D.tail x) = x := by
  rw [tail,← G.mul_assoc,G.mul_inv,G.one_mul]

theorem fixed (hx : Stab A H i x) : D.rep x = G.one ∧ D.tail x = x := by
  have e := (D.same x G.one (hx.2.trans (A.one _).symm)).trans D.one
  exact ⟨e,by simpa only [e,G.one_mul] using D.split x⟩

theorem move (b) (hx : H x) :
    D.rep (G.mul b x) = D.rep (G.mul b (D.rep x)) := by
  apply D.same
  rw [A.mul,A.mul,D.acts _ hx]

theorem moved_tail (b) (hx : H x) :
    D.tail (G.mul b x) = G.mul (D.tail (G.mul b (D.rep x))) (D.tail x) := by
  unfold tail
  rw [D.move b hx,G.mul_assoc,G.mul_assoc b]
  rw [← G.mul_assoc (D.rep x),G.mul_inv,G.one_mul]

end Reps

end

section
open SWP.Counting (Stab stabilizer)
variable {n d m t : Nat} {G : FinGroup n} {H : Fin n → Prop} {A : Action G d} {T : FinGroup m}
  {i : Fin d} {x y : Fin n} (D : Reps A H i) (p : Chain G (Stab A H i) d t)

/-! ## Extending a checked table by one orbit transversal -/

def basis := p.B ∪ D.R

theorem member (b) (hb : b ∈ basis D p) : H b := by
  rcases Finset.mem_union.mp hb with old | new
  · exact (p.mem _ old).1
  exact D.mem _ new

theorem width : (basis D p).card ≤ 1+(t+1)*d := by
  rw [Nat.succ_mul,← Nat.add_assoc]
  exact Nat.le_trans (Finset.card_union_le _ _) (Nat.add_le_add p.size D.size)

theorem induction_step (sub : FiniteSubgroup G H) : Induction G H (basis D p) := by
  intro P one step x hx
  have old : ∀ y, Stab A H i y → P y := p.gen P one
    (fun b hb y hy => step b (Finset.mem_union_left _ hb) y hy.1)
  have hy := D.tail_mem sub hx
  rw [← D.split x]
  exact step _ (Finset.mem_union_right _ (D.listed x)) _ hy.1 (old _ hy)

theorem test_step (sub : FiniteSubgroup G H) (x) (hx : H x) :
    ∃ s : Products n, s.card ≤ t+1+1 ∧ Agreement G H (basis D p) x s := by
  obtain ⟨s,size,ok⟩ := p.test _ (D.tail_mem sub hx)
  refine ⟨insert (D.rep x,D.tail x) s,Nat.le_trans (Finset.card_insert_le _ _)
    (Nat.succ_le_succ size),?_⟩
  intro m T e f checks hom eq
  have same := ok T e f (checks.mono (Finset.subset_insert _ _))
    (hom.restrict (fun _ h => h.1)) (fun b hb => eq b (Finset.mem_union_left _ hb))
  have r := eq _ (Finset.mem_union_right _ (D.listed x))
  have a := hom _ _ (D.mem_rep x) (D.tail_mem sub hx).1
  rw [D.split,r,same] at a
  have b := checks _ _ (Finset.mem_insert_self _ _)
  rw [D.split] at b
  exact a.trans b.symm

/-- Check the rewriting of a generator times a representative, and
identify the stabilizer element using the earlier chain. -/
def Rewrite (z : Fin n × Fin n) (s : Products n) :=
  ∀ {m} (T : FinGroup m) (e f : Fin n → Fin m), Checks G T e s →
    Hom G (Stab A H i) T f → (∀ b ∈ p.B, f b = e b) →
      T.mul (e z.1) (e z.2) =
        T.mul (e (D.rep (G.mul z.1 z.2))) (f (D.tail (G.mul z.1 z.2)))

theorem rewrite_at (sub : FiniteSubgroup G H) (z) (hz : z ∈ basis D p ×ˢ D.R) :
    ∃ s : Products n, s.card ≤ t+3 ∧ Rewrite D p z s := by
  obtain ⟨l,r⟩ := Finset.mem_product.mp hz
  let x := G.mul z.1 z.2
  obtain ⟨s,size,ok⟩ := p.test _ (D.tail_mem sub (sub.2.1 _ _ (member D p _ l) (D.mem _ r)))
  let a := (D.rep x,D.tail x)
  refine ⟨insert z (insert a s),Nat.le_trans (Finset.card_insert_le _ _)
    (Nat.succ_le_succ (Nat.le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ size))),?_⟩
  intro m T e f checks hom eq
  have small := checks.mono (Finset.subset_insert _ _)
  have same := ok T e f (small.mono (Finset.subset_insert _ _)) hom eq
  have right := small (D.rep x) (D.tail x) (Finset.mem_insert_self _ _)
  rw [D.split] at right
  rw [same,← checks z.1 z.2 (Finset.mem_insert_self _ _)]
  exact right

theorem all_rules (sub : FiniteSubgroup G H) :
    ∃ s : Products n, s.card ≤ ruleCount d (t+1) ∧ p.R ⊆ s ∧
      ∀ z ∈ basis D p ×ˢ D.R, ∃ u, u ⊆ s ∧ Rewrite D p z u := by
  obtain ⟨s,size,ok⟩ := collect (rewrite_at D p sub)
  refine ⟨p.R ∪ s,?_,Finset.subset_union_left,?_⟩
  · rw [Finset.card_product] at size
    apply Nat.le_trans (Finset.card_union_le _ _)
    let raw (k) := (1+k*d)*d*(k+3)
    have a : raw t ≤ raw (t+1) := Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)) (Nat.le_succ _)
    have b : s.card ≤ raw (t+1) := Nat.le_trans size
      (Nat.mul_le_mul (Nat.mul_le_mul (width D p) D.size) (Nat.le_succ _))
    change _ ≤ 1+(t+1)*raw (t+1)
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add (Nat.le_trans p.cost (Nat.add_le_add_left
      (Nat.mul_le_mul_left t a) _)) b
  intro z hz
  obtain ⟨u,a,b⟩ := ok _ hz
  exact ⟨u,Finset.Subset.trans a Finset.subset_union_right,b⟩

theorem extend (sub : FiniteSubgroup G H) {s : Products n} (includeR : p.R ⊆ s)
    (rules : ∀ z ∈ basis D p ×ˢ D.R, ∃ u, u ⊆ s ∧ Rewrite D p z u)
    (T : FinGroup m) (e : Fin n → Fin m) (checks : Checks G T e s) :
    ∃ f, Hom G H T f ∧ ∀ b ∈ basis D p, f b = e b := by
  obtain ⟨f,hom,eq⟩ := p.extend T e (checks.mono includeR)
  let F x := T.mul (e (D.rep x)) (f (D.tail x))
  have one : F G.one = T.one := by
    obtain ⟨a,b⟩ := D.fixed p.group.1
    unfold F
    rw [a,b,checks.unit (includeR p.unit),hom.one p.group,T.one_mul]
  have move (b) (hb : b ∈ basis D p) (x) (hx : H x) :
      F (G.mul b x) = T.mul (e b) (F x) := by
    obtain ⟨u,le,r⟩ := rules (b,D.rep x) (Finset.mem_product.mpr ⟨hb,D.listed _⟩)
    have step : T.mul (e b) (e (D.rep x)) =
        T.mul (e (D.rep (G.mul b (D.rep x)))) (f (D.tail (G.mul b (D.rep x)))) :=
      r T e f (checks.mono le) hom eq
    unfold F
    rw [D.move b hx,D.moved_tail b hx,hom _ _ (D.tail_mem sub
      (sub.2.1 _ _ (member D p b hb) (D.mem_rep x))) (D.tail_mem sub hx),
      ← T.mul_assoc,← step,T.mul_assoc]
  refine ⟨F,?_,?_⟩
  · intro x y hx hy
    apply induction_step D p sub (fun x => F (G.mul x y) = T.mul (F x) (F y)) _ _ x hx
    · rw [G.one_mul,one,T.one_mul]
    intro b hb z hz ih
    rw [G.mul_assoc,move b hb _ (sub.2.1 _ _ hz hy),ih,move b hb _ hz,T.mul_assoc (e b) (F z) (F y)]
  intro b hb
  have m := move b hb _ sub.1
  rwa [G.mul_one,one,T.mul_one] at m

theorem step (sub : FiniteSubgroup G H) (i : Fin d)
    (p : Chain G (Stab A H i) d t) : Nonempty (Chain G H d (t+1)) := by
  obtain ⟨D⟩ := transversal A sub i
  obtain ⟨s,size,le,rules⟩ := all_rules D p sub
  exact ⟨⟨sub,basis D p,s,member D p,width D p,size,le p.unit,induction_step D p sub,
    fun T => extend D p sub le rules T,test_step D p sub⟩⟩

end

section
open SWP.Counting (Stab stabilizer Faithful)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.Gate (Bound)
variable {n d m t v Q U : Nat} {G : FinGroup n} {H : Fin n → Prop} {A : Action G d}
  {T : FinGroup m} {letters : Fin v → Fin n}

/-! ## Polynomially many products suffice for a faithful permutation model

The selected products, including those for an additional list of
prescribed values, are chosen once and work for every target group.
No enumeration of the full multiplication table is charged.
-/

theorem chain (A : Action G d) (sub : FiniteSubgroup G H) (xs : List (Fin d))
    (faith : ∀ x, H x → (∀ i ∈ xs, A.act x i = i) → x = G.one) :
    Nonempty (Chain G H d xs.length) := by
  induction xs generalizing H with
  | nil => exact bottom sub (fun x hx => faith x hx (by simp)) d
  | cons i xs ih =>
    have f (x) (hx : Stab A H i x) (e : ∀ j ∈ xs, A.act x j = j) : x = G.one := by
      apply faith x hx.1
      intro j hj
      rcases List.mem_cons.mp hj with rfl | old
      · exact hx.2
      exact e j old
    obtain ⟨p⟩ := ih (stabilizer A sub i) f
    exact step sub i p

theorem full_chain (faith : Faithful A Whole) : Nonempty (Chain G Whole d d) := by
  have p := chain A (whole_subgroup _) (List.ofFn id)
    (fun x hx h => faith x hx (fun j => h j (List.mem_ofFn.mpr ⟨j,rfl⟩)))
  rwa [List.length_ofFn] at p

set_option genInjectivity false in
structure Presentation (G : FinGroup n) (letters : Fin v → Fin n) (U : Nat) where
  B : Finset (Fin n)
  R : Products n
  size : B.card ≤ U
  cost : R.card ≤ U
  gen : Induction G Whole B
  extend : ∀ {m} (T : FinGroup m) (e : Fin n → Fin m), Checks G T e R →
    ∃ f, Hom G Whole T f ∧ (∀ b ∈ B, f b = e b) ∧ ∀ i, f (letters i) = e (letters i)

theorem finite (faith : Faithful A Whole) (letters : Fin v → Fin n)
    (width : 1+d*d ≤ U) (cost : ruleCount d d + v*(d+1) ≤ U) :
    Nonempty (Presentation G letters U) := by
  obtain ⟨p⟩ := full_chain faith
  obtain ⟨s,bound,ok⟩ := collect (s:=Finset.univ)
    (P:=fun i => Agreement G Whole p.B (letters i)) (fun i _ => p.test (letters i) trivial)
  rw [Finset.card_univ,Fintype.card_fin] at bound
  refine ⟨⟨p.B,p.R ∪ s,Nat.le_trans p.size width,Nat.le_trans (Finset.card_union_le _ _)
    (Nat.le_trans (Nat.add_le_add p.cost bound) cost),p.gen,?_⟩⟩
  intro m T e checks
  obtain ⟨f,h,b⟩ := p.extend T e (checks.mono Finset.subset_union_left)
  refine ⟨f,h,b,?_⟩
  intro i
  obtain ⟨u,le,test⟩ := ok i (Finset.mem_univ _)
  exact test T e f (checks.mono (Finset.Subset.trans le Finset.subset_union_right)) h b

theorem polynomial (big : 2 ≤ Q) (deg : d ≤ Q) (few : v ≤ Q^4)
    (faith : Faithful A Whole) (letters : Fin v → Fin n) :
    Nonempty (Presentation G letters (Q^17)) := by
  have one : Bound Q 0 1 := ⟨Nat.le_refl _⟩
  have three : Bound Q 2 3 := Bound.num big (by decide)
  have d' : Bound Q 1 d := ⟨by simpa using deg⟩
  have v' : Bound Q 4 v := ⟨few⟩
  have width := one.plus (d'.prod d') big
  have charge := one.plus (d'.prod ((width.prod d').prod (d'.plus three big))) big
  apply finite faith letters
  · exact Nat.le_trans width.le (Nat.pow_le_pow_right (by omega) (by decide))
  exact (charge.plus (v'.prod (d'.plus one big)) big).le

theorem model (big : 2 ≤ Q) (simple : SimpleQuotients.NonabelianSimple G)
    (degree : ∃ d, Section.Degree G d ∧ d ≤ Q) (few : v ≤ Q^4)
    (letters : Fin v → Fin n) : Nonempty (Presentation G letters (Q^17)) := by
  obtain ⟨d,⟨_,A,g,x,moved⟩,le⟩ := degree
  exact polynomial big le few (Degree.faithful_of_move simple.2 moved) letters

namespace Presentation
variable (p : Presentation G letters U)

theorem agree {f g : Fin n → Fin m} (hf : Hom G Whole T f) (hg : Hom G Whole T g)
    (eq : ∀ b ∈ p.B, f b = g b) (x) : f x = g x := by
  apply p.gen (fun z => f z = g z) ((hf.one (whole_subgroup _)).trans
    (hg.one (whole_subgroup _)).symm) _ x trivial
  intro b hb z _ ih
  rw [hf _ _ trivial trivial,hg _ _ trivial trivial,eq _ hb,ih]

theorem commutes {f : Fin n → Fin m} (hf : Hom G Whole T f) {y}
    (comm : ∀ b ∈ p.B, T.mul (f b) y = T.mul y (f b)) (x) :
    T.mul (f x) y = T.mul y (f x) := by
  refine p.gen (fun z => T.mul (f z) y = T.mul y (f z)) ?_ ?_ x trivial
  · rw [hf.one (whole_subgroup _),T.one_mul,T.mul_one]
  intro b hb z _ ih
  rw [hf _ _ trivial trivial,T.mul_assoc,ih,← T.mul_assoc,comm _ hb,T.mul_assoc]

theorem central {l w : Nat} {F : FinGroup l} {D : Fin w → Fin l}
    (q : Presentation F D U) {f : Fin n → Fin m} {g : Fin l → Fin m}
    (hf : Hom G Whole T f) (hg : Hom F Whole T g)
    (comm : ∀ b ∈ p.B, ∀ c ∈ q.B, T.mul (f b) (g c) = T.mul (g c) (f b)) (x y) :
    T.mul (f x) (g y) = T.mul (g y) (f x) :=
  p.commutes hf (fun b hb =>
    (q.commutes hg (fun c hc => (comm b hb c hc).symm) y).symm) x

end Presentation

end

end SWP.RootSchreier
