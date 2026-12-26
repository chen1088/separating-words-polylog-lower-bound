import SWP.S07OrbitRouting.Relations.CellProofCells
import SWP.S05SimpleGroups.Compression

/-! # Cell and refinement maps after imposing the cell relations -/

namespace SWP.CellProof
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi)
open SWP.Schedule (Model Candidate)
variable {a b c e f h i j k l m n r s t u v w : Nat} {G : FinGroup n} {T : FinGroup m}
  {H J : Fin n → Prop} {x y z : Fin n} {π : Fin n → Fin m} {mods : List Model}

section
variable {α : Type} {Y : Fin a → Fin n}

set_option genInjectivity false in
structure Partition (G : FinGroup n) (mods : List Model) (α : Type) (r v : Nat) where
  parent : α → Copy G mods
  child : ∀ i : α, Fin r → Fin v → Fin (parent i).D.size → Fin n
  hom : ∀ i t u, Hom (parent i).D.group Whole G (child i t u)
  decompose : ∀ i t x, (parent i).f x = prod G v (fun u => child i t u x)

namespace Partition
variable {p : Partition G mods α r v}

def part (p : Partition G mods α r v) (i : α) (t : Fin r) (u : Fin v) : Copy G mods :=
  ⟨(p.parent i).D,(p.parent i).allowed,p.child i t u,p.hom i t u⟩

def block (p : Partition G mods α r v) (i : α) (x : Fin n) :=
  ∃ t u, (p.part i t u).range x

def laws (p : Partition G mods α r v) (Y : Fin a → Fin n) :=
  Rebuild G Y p.block ∧ Disjoint G p.block ∧ Disjoint G (fun i => (p.parent i).range)

def Live (p : Partition G mods α r v) (i) (t : Fin r) (u : Fin v) :=
  ∃ x, p.child i t u x ≠ G.one

def Sparse (p : Partition G mods α r v) :=
  ∀ i t u w, p.Live i t u → p.Live i t w → u = w

theorem collapse (sparse : p.Sparse) (i) (t : Fin r) (u : Fin v) (live : p.Live i t u)
    (z) : (p.parent i).f z = p.child i t u z := by
  rw [p.decompose i t]
  apply prod_single
  intro w ne
  by_cases h : p.child i t w z = G.one
  · exact h
  exact (ne (sparse i t w u ⟨z,h⟩ live)).elim

theorem into (sparse : p.Sparse) {i} (hx : p.block i x) : (p.parent i).range x := by
  obtain ⟨t,u,z,_,eq⟩ := hx
  change p.child i t u z = x at eq
  by_cases e : x = G.one
  · exact e.symm ▸ (p.parent i).group.1
  have live : p.Live i t u := ⟨z,fun h => e (eq.symm.trans h)⟩
  exact ⟨z,trivial,(collapse sparse i t u live z).trans eq⟩

theorem enough [DecidableEq α] (rig : Rigid G mods) (gen : CosetWords.SignedGenerates G Y)
    (ok : p.laws Y) (sparse : p.Sparse) : Faithful G mods := by
  apply generated rig p.parent _ ok.2.2
  intro H sub mem
  exact ok.1.generates gen H sub (fun i x h => mem i x (into sparse h))

/-- A nonidentity parent value requires a nonidentity entry
at every chosen position, by the decomposition equation. -/
theorem supported (p : Partition G mods α r v) (i : α) (t : Fin r) (x)
    (ne : (p.parent i).f x ≠ G.one) : ∃ y, p.block i y ∧ y ≠ G.one := by
  rcases casesOf (fun u => p.child i t u x ≠ G.one) with ⟨u,live⟩ | dead
  · exact ⟨_,⟨t,u,(p.part i t u).member x⟩,live⟩
  refine (ne ((p.decompose i t x).trans (prod_off _ ?_))).elim
  intro u
  by_cases eq : p.child i t u x = G.one
  · exact eq
  exact (dead u eq).elim

theorem unique_parent [DecidableEq α] (rig : Rigid G mods)
    (non : ¬Abelian G (Residual G mods)) (gen : CosetWords.SignedGenerates G Y)
    (ok : p.laws Y) (t : Fin r) {i j} {x y}
    (hx : (p.parent i).f x ≠ G.one) (hy : (p.parent j).f y ≠ G.one) : i = j := by
  obtain ⟨_,mx,nx⟩ := p.supported i t x hx
  obtain ⟨_,my,ny⟩ := p.supported j t y hy
  exact single rig non (ok.1.generates gen) ok.2.1 mx nx my ny

end Partition

end

section
variable {α : Type} {Y : Fin a → Fin n}

/-! ## The two ways to force at most one active refinement -/

namespace Partition
variable {p : Partition G mods α r v}

def Links (p : Partition G mods α r v) (t : Fin r)
    (q : Partition G mods (α × Fin v) r v) :=
  ∀ i u x, (p.part i t u).range x → (q.parent (i,u)).range x

/-- For the partition by a single position, use the very same
cell names as in the refinements of the whole model. -/
theorem nonabelian [DecidableEq α] (rig : Rigid G mods)
    (non : ¬Abelian G (Residual G mods)) (gen : CosetWords.SignedGenerates G Y)
    (link : ∀ t, ∃ q : Partition G mods (α × Fin v) r v, q.laws Y ∧ p.Links t q) :
    p.Sparse := by
  rintro i t u w ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨q,valid,same⟩ := link t
  obtain ⟨s,_,e⟩ := same i u _ ((p.part i t u).member x)
  obtain ⟨z,_,f⟩ := same i w _ ((p.part i t w).member y)
  have live : (q.parent (i,u)).f s ≠ G.one := fun eq => hx (e.symm.trans eq)
  have live' : (q.parent (i,w)).f z ≠ G.one := fun eq => hy (f.symm.trans eq)
  exact congrArg Prod.snd (unique_parent rig non gen valid t live live')

variable {xs : Fin l → Candidate n}

def Hit (p : Partition G mods α r v) (c : Candidate n) (i : α) (t : Fin r) (u : Fin v) :=
  ∃ x, c.proj (p.child i t u x) ≠ c.model.group.one

theorem seen (ab : Abelian G (Residual G mods)) (test : Tests G mods xs Whole)
    (i : α) (t : Fin r) (u : Fin v) (live : p.Live i t u) :
    ∃ j, p.Hit (xs j) i t u := by
  let _ : DecidablePred (fun j => p.Hit (xs j) i t u) :=
    fun j => existsDec (fun x => (xs j).proj (p.child i t u x) ≠ (xs j).model.group.one)
  rcases casesOf (fun j => p.Hit (xs j) i t u) with some | no
  · exact some
  have sub (z) (hz : (p.part i t u).range z) : Residual G mods z := by
    obtain ⟨x,_,rfl⟩ := hz
    refine test.2 _ trivial ?_
    intro j
    by_cases hit : (xs j).proj (p.child i t u x) = (xs j).model.group.one
    · exact hit
    exact (no j ⟨x,hit⟩).elim
  obtain ⟨x,hx⟩ := live
  exact (hx ((p.part i t u).central sub ab ((p.part i t u).member x))).elim

end Partition

end

section
variable {R : Fin f → Fin n}

/-! ## Relation differences and the normal closure of the finite relator list -/

def ConjugateOf (G : FinGroup n) (R : Fin f → Fin n) (x) :=
  ∃ i g, conjugate G g (R i) = x

instance conjDec (G : FinGroup n) (R : Fin f → Fin n) : DecidablePred (ConjugateOf G R) :=
  fun x =>
    let _ : DecidablePred (fun i => ∃ g, conjugate G g (R i) = x) :=
      fun i => existsDec (fun g => conjugate G g (R i) = x)
    existsDec (fun i => ∃ g, conjugate G g (R i) = x)

def alphabet (G : FinGroup n) (R : Fin f → Fin n) (x) :=
  if ConjugateOf G R x then x else G.one

theorem normal_words (G : FinGroup n) (R : Fin f → Fin n) (x) :
    Compression.Closure G R x ↔ Powers.Span G (alphabet G R) x := by
  constructor
  · intro h
    refine h _ (Powers.span_subgroup G _) ?_
    intro i g
    have e := Powers.in_span G (alphabet G R) (conjugate G g (R i))
    rw [alphabet,ite_eq_left (show ConjugateOf G R _ from ⟨i,g,rfl⟩)] at e
    exact e
  rintro ⟨w,rfl⟩
  apply Powers.word_in (Compression.closure_subgroup G R) _ w
  intro x
  unfold alphabet
  split
  next mem =>
    obtain ⟨i,g,rfl⟩ := mem
    exact Compression.conjugates G R i g
  exact (Compression.closure_subgroup G R).1

@[instance_reducible] def closureDec (G : FinGroup n) (R : Fin f → Fin n) : DecidablePred (Compression.Closure G R) :=
  fun x => if h : Powers.Span G (alphabet G R) x then isTrue ((normal_words G R x).mpr h)
    else isFalse (fun e => h ((normal_words G R x).mp e))

structure Quot (G : FinGroup n) (R : Fin f → Fin n) (T : FinGroup m)
    (π : Fin n → Fin m) : Prop where
  epi : Epi G T π
  kills : ∀ i, π (R i) = T.one

theorem Quot.follow (p : Quot G R T π) {J : FinGroup l} {ψ : Fin m → Fin l}
    (ep : Epi T J ψ) : Quot G R J (fun x => ψ (π x)) := by
  refine ⟨⟨fun x y => ?_,?_⟩,?_⟩
  · rw [p.epi.map_mul,ep.map_mul]
  · intro z
    obtain ⟨y,rfl⟩ := ep.onto z
    obtain ⟨x,rfl⟩ := p.epi.onto y
    exact ⟨x,rfl⟩
  intro i
  exact (congrArg ψ (p.kills i)).trans ep.one

theorem complete (valid : ∀ i, Residual G mods (R i))
    (all : ∀ m, ∀ (T : FinGroup m) π, Quot G R T π → Faithful T mods) (x) :
    Compression.Closure G R x ↔ Residual G mods x := by
  refine ⟨Compression.least (residual_normal _ _) valid x,?_⟩
  intro hx
  let _ := closureDec G R
  obtain ⟨m,T,π,ep,ker⟩ := Subnormal.quotient (Compression.normal G R)
  have p : Quot G R T π := ⟨ep,fun i => (ker _).mpr (Compression.relators G R i)⟩
  exact (ker _).mp (all m T π p _ ((Schedule.whole ep).simple_into hx))

/-- Induction only calls a smaller quotient of the same joint image.
The relator values are never replaced by a new presentation. -/
theorem descend (step : ∀ m, ∀ (T : FinGroup m) π, Quot G R T π → Rigid T mods →
    Faithful T mods) (m) (T : FinGroup m) (π : Fin n → Fin m) (p : Quot G R T π) :
    Faithful T mods := by
  suffices h : ∀ l, ∀ j ≤ l, ∀ (J : FinGroup j) ψ, Quot G R J ψ → Faithful J mods from
    h m _ (Nat.le_refl _) _ _ p
  intro l
  induction l with
  | zero =>
    intro j le J _ _
    exact (Nat.not_lt_of_ge le (Nat.lt_of_le_of_lt (Nat.zero_le _) J.one.isLt)).elim
  | succ l ih =>
    intro j le J ψ q
    apply step j J ψ q
    apply Smaller.rigid
    intro i lt U g ep
    exact ih i (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt le)) U _ (q.follow ep)

end

section
variable {α : Type} {Y : Fin a → Fin n}
variable {R : Fin f → Fin n}
open SWP.Signature (Vec)
open SWP.DyadicCalendar (ceilLog)
variable {model : Fin s → Vec (ceilLog s)}

/-! ## Lemma 7.15, completeness of cell relations in a joint image -/

/-- The numeric limit in 7.16 after padding the two assignments. -/
def trials (k : Nat) := 8*k^2*(2*k^2+1)*(4*k^2+1)

theorem limit (le : c ≤ 2^(4*k^2)) (near : 2^t < 2*c) :
    8*k^2*(2*k^2+1)*(1+t) ≤ trials k := by
  have lt := Nat.lt_of_lt_of_le near (Nat.mul_le_mul_left 2 le)
  have fit : t ≤ 4*k^2 := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_not_le
    intro h
    have high := Nat.pow_le_pow_right (show 0 < 2 from by decide) h
    rw [Nat.pow_succ,Nat.mul_comm] at high
    exact Nat.not_lt_of_le high lt
  rw [Nat.add_comm 1 t]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ fit)

open SWP.Compression (Evaluation Trial)

/-- The same ordered subproducts with the same short conjugators
generate the indicated normal closure for every pair, diagonals included.
The domain of pairs may be empty. -/
theorem compress (big : 2 ≤ k) (alphabet : a ≤ k^b) (pairs : c ≤ 2^(4*k^2))
    (F : Fin c → Evaluation a f (2*k^2)) :
    ∃ xs : List (Trial a f), xs.length ≤ trials k ∧
      (∀ x ∈ xs, x ∈ Compression.trials a f (2*k^2) ∧ x.1.1.length < k^(b+26)) ∧
      ∀ i g, (F i).span xs g ↔ Compression.Closure (F i).G (F i).R g := by
  rcases Nat.eq_zero_or_pos c with zero | pos
  · subst c
    exact ⟨[],Nat.zero_le _,(fun _ h => nomatch h),fun i => Fin.elim0 i⟩
  obtain ⟨t,_,near,xs,len,ok,all⟩ := Compression.compression big alphabet pos F
  exact ⟨xs,Nat.le_trans (Nat.le_of_eq len) (limit pairs near),ok,all⟩

end

end SWP.CellProof
