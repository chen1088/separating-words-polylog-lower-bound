import SWP.S06FactorActions.Orbits.PrimitiveLayers
import SWP.S07OrbitRouting.Tags.SeriesProduct

/-! # Selecting independent coordinates for a simple direct power -/

namespace SWP.OrbitSeries
open SWP.PositiveWalk SWP.Counting SWP.Subnormal SWP.Section
open SWP.CosetWords (Whole whole_subgroup)
variable {n m l b k t s r w : Nat} {G : FinGroup n} {T : FinGroup m} {V : FinGroup l}
  {H K L : Fin n → Prop} {f : Fin n → Fin m} {π : Fin b → Fin l → Fin n}

section

def Joint (π : Fin b → Fin l → Fin n) :=
  ∀ u : Fin b → Fin n, ∃ x, ∀ i, π i x = u i

variable {p : Fin l → Fin n}

theorem correct (h : ∀ i, Projection V G (π i)) (proj : Projection V G p)
    (simple : Powers.Simple G) (live : ∃ x, Kernel G π x ∧ p x ≠ G.one) (z) :
    ∃ y, Kernel G π y ∧ p y = z := by
  have norm := joint_normal h
  have a : NormalIn V Whole (Kernel G π) :=
    ⟨norm.1,fun _ _ => trivial,fun g _ x => (norm.2 g x).mpr⟩
  have ch := proj.chain.step (map_normal (whole_subgroup _) a
    (show Hom V Whole G p from fun x y _ _ => proj.hom x y))
  obtain ⟨x,hx,e⟩ := live
  exact ch.full simple ⟨_,⟨x,hx,rfl⟩,e⟩ z

theorem extend (h : ∀ i, Projection V G (π i)) (proj : Projection V G p)
    (simple : Powers.Simple G) (live : ∃ x, Kernel G π x ∧ p x ≠ G.one)
    (joint : Joint π) : Joint (Coord.extend π p) := by
  intro u
  obtain ⟨x,hx⟩ := joint fun i => u i.castSucc
  obtain ⟨y,hy,e⟩ := correct h proj simple live (G.mul (u (Fin.last b)) (G.inv (p x)))
  refine ⟨V.mul y x,?_⟩
  intro i
  rcases Coord.split i with rfl|⟨j,rfl⟩
  · rw [Coord.extend_last,proj.hom,e,G.mul_assoc,G.inv_mul,G.mul_one]
  rw [Coord.extend_old,(h j).hom,hy j,G.one_mul,hx j]

theorem extend_proj (h : ∀ i, Projection V G (π i)) (proj : Projection V G p)
    (i) : Projection V G (Coord.extend π p i) := by
  rcases Coord.split i with rfl|⟨j,rfl⟩
  · rw [Coord.extend_last]; exact proj
  rw [Coord.extend_old]; exact h j

theorem kernel_extend (π : Fin b → Fin l → Fin n) (p : Fin l → Fin n) (x : Fin l) :
    Kernel G (Coord.extend π p) x ↔ Kernel G π x ∧ p x = G.one := by
  constructor
  · intro hx
    constructor
    · intro i
      rw [← Coord.extend_old π p i]
      exact hx _
    rw [← Coord.extend_last π p]
    exact hx _
  intro hx i
  rcases Coord.split i with rfl|⟨j,rfl⟩
  · rw [Coord.extend_last]; exact hx.2
  rw [Coord.extend_old]; exact hx.1 j

/-- Keep an extra coordinate exactly when it can still change on the
current common kernel. The argument also covers cyclic simple groups. -/
theorem independent (h : ∀ i, Projection V G (π i)) (simple : Powers.Simple G) :
    ∃ t, t ≤ b ∧ ∃ ρ : Fin t → Fin l → Fin n, (∀ i, Projection V G (ρ i)) ∧
      Joint ρ ∧ ∀ x, Kernel G ρ x ↔ Kernel G π x := by
  induction b with
  | zero => exact ⟨0,Nat.le_refl _,π,h,fun _ => ⟨V.one,fun i => i.elim0⟩,fun _ => Iff.rfl⟩
  | succ b ih =>
    let p := π (Fin.last b)
    obtain ⟨t,le,ρ,w,joint,eq⟩ := ih (π:=fun i => π i.castSucc) (fun _ => h _)
    have key (x) : Kernel G π x ↔ Kernel G ρ x ∧ p x = G.one := by
      constructor
      · exact fun hx => ⟨(eq x).mpr (fun _ => hx _),hx _⟩
      intro hx i
      rcases Coord.split i with rfl|⟨j,rfl⟩
      · exact hx.2
      exact (eq x).mp hx.1 j
    rcases casesOf (fun x => Kernel G ρ x ∧ p x ≠ G.one) with live|none
    · exact ⟨t+1,Nat.succ_le_succ le,Coord.extend ρ p,extend_proj w (h _),
        extend w (h _) simple live joint,fun x => (kernel_extend _ _ _).trans (key x).symm⟩
    refine ⟨t,Nat.le_succ_of_le le,ρ,w,joint,fun x => ⟨fun hx => (key x).mpr ⟨hx,?_⟩,
      fun hx => ((key x).mp hx).1⟩⟩
    exact (Decidable.em _).elim id fun no => (none x ⟨hx,no⟩).elim

end

section

/-! ## A subnormal series with homogeneous sections -/

/-- The tuple map on H is onto the full power and its kernel in H
is exactly K. The case b = 0 allows a repeated term. -/
structure Direct (G : FinGroup n) (H K : Fin n → Prop) (T : FinGroup m)
    (ρ : Fin b → Fin n → Fin m) : Prop where
  proj : ∀ i, Hom G H T (ρ i)
  joint : ∀ z : Fin b → Fin m, ∃ x, H x ∧ ∀ i, ρ i x = z i
  ker : ∀ x, K x ↔ H x ∧ Kernel T ρ x

variable {ρ : Fin b → Fin n → Fin m}

theorem Direct.onto (a : Direct G H K T ρ) (i) : Onto G H T (ρ i) := by
  refine ⟨a.proj i,?_⟩
  intro z
  obtain ⟨x,hx,e⟩ := a.joint (fun _ => z)
  exact ⟨x,hx,e i⟩

theorem Direct.normal (a : Direct G H K T ρ) (h : FiniteSubgroup G H) :
    NormalIn G H K := by
  have c (i) := (a.proj i).normal h
  refine ⟨⟨(a.ker _).mpr ⟨h.1,fun i => (a.proj i).one h⟩,?_,?_⟩,
    fun x hx => ((a.ker x).mp hx).1,?_⟩
  · intro x y hx hy
    obtain ⟨u,v⟩ := (a.ker x).mp hx
    obtain ⟨s,t⟩ := (a.ker y).mp hy
    exact (a.ker _).mpr ⟨h.2.1 _ _ u s,fun i =>
      ((c i).group.2.1 _ _ ⟨u,v i⟩ ⟨s,t i⟩).2⟩
  · intro x hx
    obtain ⟨u,v⟩ := (a.ker x).mp hx
    exact (a.ker _).mpr ⟨h.2.2 _ u,fun i => ((c i).group.2.2 _ ⟨u,v i⟩).2⟩
  intro g hg x hx
  obtain ⟨u,v⟩ := (a.ker x).mp hx
  exact (a.ker _).mpr ⟨(normal_self h).stable _ hg _ u,fun i =>
    ((c i).stable _ hg _ ⟨u,v i⟩).2⟩

/-- The last index multiplies the minimum degrees, once per section,
with repeats across sections. -/
inductive Tower (G : FinGroup n) : (Fin n → Prop) → (Fin n → Prop) → Nat → Prop
  | same {H K : Fin n → Prop} (eq : ∀ x, K x ↔ H x) : Tower G H K 1
  | layer {H K : Fin n → Prop} {m b d : Nat} {T : FinGroup m} {ρ : Fin b → Fin n → Fin m}
      (hs : Powers.Simple T) (live : ∃ x, x ≠ T.one) (min : Series.Minimum T d)
      (a : Direct G H K T ρ) : Tower G H K d
  | join {H K L : Fin n → Prop} {s t : Nat} [DecidablePred K] (up : Tower G H K s) (low : Tower G K L t) :
      Tower G H L (s*t)

theorem Tower.chain (p : Tower G H K s) (h : FiniteSubgroup G H) : Chain G H K := by
  induction p with
  | same e => exact .step .top (Subnormal.same h e)
  | layer _ _ _ a => exact .step .top (a.normal h)
  | join _ _ left right =>
    have t := left h
    exact t.trans (right (t.group h))

/-- A series constructed on a numbered group can start at any H
mapping onto it and ends at the kernel of that map. -/
def Lift (V : FinGroup l) (s : Nat) :=
  ∀ {n : Nat} {G : FinGroup n} {H K : Fin n → Prop} [DecidablePred H]
    {f : Fin n → Fin l}, FiniteSubgroup G H → Onto G H V f →
    (∀ x, K x ↔ H x ∧ f x = V.one) → Tower G H K s

theorem Lift.realize (a : Lift G s) : Tower G Whole (fun x => x = G.one) s :=
  a (f:=id) (whole_subgroup G) ⟨fun _ _ _ _ => rfl,fun x => ⟨x,trivial,rfl⟩⟩
    (fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩)

theorem Lift.unit (all : ∀ x, x = V.one) : Lift V 1 := by
  intro n G H K _ f _ _ eq
  exact .same (fun x => ⟨fun hx => ((eq x).mp hx).1,fun hx => (eq x).mpr ⟨hx,all _⟩⟩)

end

/-! ## Lifting a series through an exact sequence -/

theorem Lift.combine {a : Fin l → Fin n} {d : Fin n → Fin l}
    (ex : Exact G T V f a d) (up : Lift T s) (low : Lift V t) : Lift G (s*t) := by
  intro j D U R _ g h p eq
  let B := fiber U (fun x => f (g x)) T.one
  have q : Onto D U T (fun x => f (g x)) := by
    constructor
    · intro x y hx hy
      rw [p.mul _ _ hx hy,ex.epi.map_mul]
    intro z
    obtain ⟨x,rfl⟩ := ex.epi.onto z
    obtain ⟨y,hy,rfl⟩ := p.surj x
    exact ⟨_,hy,rfl⟩
  have first : Tower D U B s := up h q (fun _ => Iff.rfl)
  have hb := (first.chain h).group h
  have r : Onto D B V (fun x => d (g x)) := by
    constructor
    · intro x y hx hy
      rw [p.mul _ _ hx.1 hy.1,ex.inverse.mul _ _ hx.2 hy.2]
    intro z
    obtain ⟨x,hx,e⟩ := p.surj (a z)
    exact ⟨x,⟨hx,(congrArg f e).trans (ex.num.valid _)⟩,by rw [e]; exact ex.num.encode _⟩
  refine first.join (low hb r ?_)
  intro x
  refine (eq x).trans ⟨?_,?_⟩
  · rintro ⟨hx,u⟩
    exact ⟨⟨hx,(congrArg f u).trans ex.epi.one⟩,by rw [u,← ex.inc.one]; exact ex.num.encode _⟩
  rintro ⟨⟨hx,u⟩,e⟩
  exact ⟨hx,(ex.num.decode _ u).symm.trans ((congrArg a e).trans ex.inc.one)⟩

theorem Lift.simple (p : Power V G π) (hs : Powers.Simple G) (live : ∃ x, x ≠ G.one)
    (μ : Series.Minimum G s) : Lift V s := by
  obtain ⟨t,_,ρ,w,joint,eq⟩ := independent p.proj hs
  intro j D U R _ g h ep ker
  apply Tower.layer (ρ:=fun i x => ρ i (g x)) hs live μ
  constructor
  · intro i x y hx hy
    exact (congrArg (ρ i) (ep.mul _ _ hx hy)).trans ((w i).hom _ _)
  · intro z
    obtain ⟨x,hx⟩ := joint z
    obtain ⟨y,hy,rfl⟩ := ep.surj x
    exact ⟨_,hy,hx⟩
  intro x
  refine (ker x).trans ⟨?_,?_⟩
  · rintro ⟨hx,u⟩
    exact ⟨hx,fun i => (congrArg (ρ i) u).trans (w i).hom.one⟩
  exact fun hx => ⟨hx.1,p.sep _ ((eq _).mp hx.2)⟩

/-! ## Inducing a series on subnormal projections -/

def Induces (G : FinGroup n) (s : Nat) :=
  ∀ {l b} {V : FinGroup l} {π : Fin b → Fin l → Fin n}, Power V G π → Lift V s

theorem exact_step {D : FinGroup k} {a : Fin k → Fin n} {d : Fin n → Fin k}
    (ex : Exact G T D f a d) (up : Induces T s) (low : Induces D t) :
    Induces G (s*t) := by
  intro l b V π pow
  let ρ := fun i x => f (π i x)
  have proj (i) : Projection V T (ρ i) := (pow.proj i).quotient ex.epi
  obtain ⟨m',k',Q,K,p,u,v,node,ker,σ,upper⟩ := joint_image proj
  apply Lift.combine node (up upper)
  let β := fun i x => π i (u x)
  have inner : Power K G β := pow.restrict node.epi.ker node.inc node.num.inj node.range
  have mem (i x) : f (β i x) = T.one := (ker _).mp (node.num.valid x) i
  apply low (π:=fun i x => d (β i x))
  refine ⟨fun i => (inner.proj i).post ex.epi.ker.1 (mem i) ex.inverse,?_⟩
  intro x hx
  apply inner.sep
  intro i
  have eq : d (β i x) = D.one := hx i
  exact (ex.num.decode _ (mem i x)).symm.trans ((congrArg a eq).trans ex.inc.one)

theorem induce (h : Series.Factors G k s) : Induces G s := by
  induction h with
  | unit all =>
    intro l b V π pow
    exact Lift.unit fun x => pow.sep x (fun _ => all _)
  | simple hs live μ =>
    intro l b V π pow
    exact Lift.simple pow hs live μ
  | step ex _ _ up low => exact exact_step ex up low

theorem primitive (input : Series.ProductInput) {A : Support.Action G r}
    (big : 2 ≤ r) (faith : Faithful A Whole) (tr : Blocks.Transitive A)
    (prim : Split.Primitive A) : ∃ s, s < r^5 ∧ Induces G s := by
  obtain ⟨k,q⟩ := Series.length_exists G
  obtain ⟨s,factors,e⟩ := input A big faith tr prim k q
  exact ⟨s,e,induce factors⟩

section
open SWP.Support (Action)
open SWP.Blocks (Map)
variable {a d : Nat} {U : Action G r} {A : Action G a} {B : Action G d} {q : Map U A}
  {vs ds : List Nat}

/-! ## One primitive product bound per refinement -/

/-- The same bound works for every number of subnormal projections.
Using the whole primitive table permits zero powers and avoids
choosing an identification of successive composition factors. -/
theorem by_blocks (input : Series.ProductInput) (tr : Blocks.Transitive U)
    (faith : Faithful U Whole) (h : Blocks.Chain U q vs ds) :
    ∃ s, s ≤ (Blocks.prod vs)^5 ∧ ∀ {l b} {V : FinGroup l} {π : Fin b → Fin l → Fin n},
      Power V G π → Layers.Fixes A π → Lift V s := by
  induction h with
  | discrete =>
    refine ⟨1,Nat.le_refl _,?_⟩
    intro l b V π pow fix
    exact Lift.unit (fun x => pow.sep x (fun i => faith _ trivial (fix i x)))
  | @step a d A B f vs ds labels prev p z proper adj record ih =>
    have big := Blocks.strict_step (f.transitive tr) p z proper
    have prim := Blocks.primitive_step tr adj z
    obtain ⟨m,T,C,ψ,mod⟩ := Layers.model p z
    obtain ⟨s,le,first⟩ := primitive input big mod.faith (mod.transitive prim) (mod.primitive prim)
    obtain ⟨t,lt,rest⟩ := ih
    refine ⟨s*t,?_,?_⟩
    · change _ ≤ (p.size z * Blocks.prod vs)^5
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul (Nat.le_of_lt le) lt
    intro l b V π pow fix
    obtain ⟨ρ,proj,finer⟩ := Layers.transport ((f.thenMap p).transitive tr) mod pow fix
    obtain ⟨m',k,Q,D,g,u,v,ex,ker,τ,upper⟩ := joint_image proj
    have inner := pow.restrict ex.epi.ker ex.inc ex.num.inj ex.range
    have a : Lift Q s := first upper
    have c : Lift D t := rest inner (fun i x => finer _ ((ker _).mp (ex.num.valid x)) i)
    intro j W H K _ q h ep e
    exact Lift.combine ex a c h ep e

theorem uniform (input : Series.ProductInput) (tr : Blocks.Transitive U)
    (faith : Faithful U Whole) (pos : 0 < r) : ∃ s, s ≤ r^5 ∧ Induces G s := by
  obtain ⟨B,q,vs,h⟩ := Layers.chain_exists tr pos
  obtain ⟨s,le,p⟩ := by_blocks input tr faith h
  rw [Blocks.block_product tr h] at le
  refine ⟨s,le,?_⟩
  intro l b V π pow
  exact p pow (fun _ _ _ => (show ∀ x y : Fin 1, x = y by decide) _ _)

end

/-! ## Lemma 6.3, a short list of simple factors -/

theorem diagonal (G : FinGroup n) : Power G G (fun (_ : Fin 1) => id) := by
  refine ⟨fun _ => ⟨fun _ _ => rfl,?_⟩,fun _ hx => hx ⟨0,by decide⟩⟩
  exact Chain.top.change (whole_subgroup _) (fun y =>
    ⟨fun _ => trivial,fun _ => ⟨y,trivial,rfl⟩⟩)

theorem series (input : Series.ProductInput) {U : Support.Action G r}
    (tr : Blocks.Transitive U) (faith : Faithful U Whole) (pos : 0 < r) :
    ∃ s, s ≤ r^5 ∧ Tower G Whole (fun x => x = G.one) s := by
  obtain ⟨s,le,p⟩ := uniform input tr faith pos
  exact ⟨s,le,Lift.realize (p (diagonal G))⟩

end SWP.OrbitSeries
