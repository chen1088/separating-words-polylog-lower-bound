import SWP.S07OrbitRouting.Relations.RootRelationCore

/-! # Reading a bounded table as a homomorphism in every quotient -/

namespace SWP.RootRelations.Context

section
open SWP.PositiveWalk
open SWP.Section (Hom)
open SWP.RootSchreier (Presentation Checks)
open SWP.CellProof (prod)
open SWP.CosetWords (Whole whole_subgroup)
variable {X : Context} {n m k r v L M U : Nat} {G : FinGroup n} {T : FinGroup m} {F : FinGroup k}
  {letters : Fin v → Fin n} {other : Fin v → Fin k}

def Comm (T : FinGroup m) (f : Fin n → Fin m) (g : Fin k → Fin m) :=
  ∀ a b, T.mul (f a) (g b) = T.mul (g b) (f a)

theorem commute_prod (g : Fin r → Fin m) (a)
    (h : ∀ j, T.mul a (g j) = T.mul (g j) a) :
    T.mul a (prod T r g) = T.mul (prod T r g) a := by
  induction r with
  | zero => exact (T.mul_one _).trans (T.one_mul _).symm
  | succ r ih =>
    rw [prod,← T.mul_assoc,ih _ (fun j => h j.castSucc),T.mul_assoc,h,← T.mul_assoc]

theorem prod_hom (g : Fin r → Fin n → Fin m) (hom : ∀ j, Hom G Whole T (g j))
    (sep : ∀ i j, i ≠ j → Comm T (g i) (g j)) :
    Hom G Whole T (fun x => prod T r (fun i => g i x)) := by
  induction r with
  | zero => exact fun _ _ _ _ => (T.one_mul _).symm
  | succ r ih =>
    have prev := ih (fun j => g j.castSucc) (fun j => hom j.castSucc)
      (fun i j ne => sep _ _ (fun e => ne (Fin.castSucc_injective _ e)))
    intro x y _ _
    have commute := commute_prod (T:=T) (fun j : Fin r => g j.castSucc y)
      (g (Fin.last r) x) (fun j => sep _ _ (Ne.symm (Fin.castSucc_ne_last j)) x y)
    have pair := prev x y trivial trivial
    dsimp only at pair ⊢
    rw [prod,prod,prod,pair,hom _ _ _ trivial trivial]
    simp only [T.mul_assoc]
    rw [← T.mul_assoc (g (Fin.last r) x),commute,T.mul_assoc]

set_option genInjectivity false in
structure Name (X : Context) (p : Presentation G letters U) (L : Nat) where
  raw : ∀ x : X.View, Fin n → Fin x.m
  real : ∀ a, X.Real L (fun x => raw x a)
  valid : X.Valid (fun x => Hom G Whole x.T (raw x))

namespace Name
variable {p : Presentation G letters U} {q : Presentation F other U} (a : Name X p L)
  (b : Name X q L)

def Matches (x : X.View) (f : Fin n → Fin x.m) :=
  (∀ z ∈ p.B, f z = a.raw x z) ∧ ∀ i, f (letters i) = a.raw x (letters i)

theorem selection (x : X.View) :
    ∃ f, Hom G Whole x.T f ∧ (Checks G x.T (a.raw x) p.R → a.Matches x f) := by
  by_cases h : Checks G x.T (a.raw x) p.R
  · obtain ⟨f,hom,eq⟩ := p.extend x.T (a.raw x) h
    exact ⟨f,hom,fun _ => eq⟩
  exact ⟨fun _ => x.T.one,fun _ _ _ _ => (x.T.one_mul _).symm,fun ok => (h ok).elim⟩

noncomputable def out (x : X.View) := Classical.choose (a.selection x)

theorem hom (x : X.View) : Hom G Whole x.T (a.out x) :=
  (Classical.choose_spec (a.selection x)).1

theorem table (space : 4*L ≤ M) : X.Force M (U*1) (fun x => a.Matches x (a.out x)) := by
  have rules (z : Fin n × Fin n) : X.Force M 1 (fun x =>
      a.raw x (G.mul z.1 z.2) = x.T.mul (a.raw x z.1) (a.raw x z.2)) := by
    apply (a.real _).equation ((a.real z.1).mul (a.real z.2)) (by omega)
    exact fun i π h => a.valid i π h _ _ trivial trivial
  have all := Force.over p.cost (fun z _ => rules z)
  exact all.map fun x eq => (Classical.choose_spec (a.selection x)).2
    (fun z w h => eq (z,w) h)

theorem commuting (space : 4*L ≤ M)
    (valid : X.Valid (fun x => Comm x.T (a.raw x) (b.raw x))) :
    X.Force M (U*(U*1)) (fun x =>
      a.Matches x (a.out x) → b.Matches x (b.out x) → Comm x.T (a.out x) (b.out x)) := by
  have rules (z w) : X.Force M 1 (fun x =>
      x.T.mul (a.raw x z) (b.raw x w) = x.T.mul (b.raw x w) (a.raw x z)) := by
    apply ((a.real z).mul (b.real w)).equation ((b.real w).mul (a.real z)) (by omega)
    exact fun i π h => valid i π h z w
  have all := Force.over p.size (fun z _ => Force.over q.size (fun w _ => rules z w))
  apply all.map
  intro x eq left right
  apply p.central q (a.hom x) (b.hom x)
  intro z hz w hw
  rw [left.1 _ hz,right.1 _ hw]
  exact eq z hz w hw

theorem decomposition (g : Fin r → Name X p L) (space : L+r*L ≤ M)
    (valid : X.Valid (fun x => ∀ z, a.raw x z = prod x.T r (fun i => (g i).raw x z))) :
    X.Force M (U*1) (fun x => a.Matches x (a.out x) →
      (∀ i, (g i).Matches x ((g i).out x)) →
      (∀ i j, i ≠ j → Comm x.T ((g i).out x) ((g j).out x)) →
      ∀ z, a.out x z = prod x.T r (fun i => (g i).out x z)) := by
  have rules (z) : X.Force M 1 (fun x =>
      a.raw x z = prod x.T r (fun i => (g i).raw x z)) :=
    (a.real z).equation (Real.prod (fun i => (g i).real z)) space (fun i π h => valid i π h z)
  apply (Force.over p.size (fun z _ => rules z)).map
  intro x eq base child comm
  apply p.agree (a.hom x) (prod_hom _ (fun i => (g i).hom x) comm)
  intro z hz
  rw [base.1 z hz,eq _ hz]
  exact congrArg (prod x.T r) (funext fun i => ((child i).1 z hz).symm)

end Name

end

section
open SWP.PositiveWalk
open SWP.Section (Hom)
open SWP.RootSchreier (Presentation)
open SWP.LevelNames (Short)
open SWP.CellProof (Partition prod)
open SWP.CosetWords (Whole)
variable {X : Context} {a r v L M U : Nat} {I : Type}

/-! ## Cell maps and their position refinements -/

set_option genInjectivity false in
/-- A normalized coordinate sees one letter at each position.
The ordered positions of each original generator spell its value. -/
structure Data (X : Context) (a r v U L : Nat) where
  Y : Fin a → SignedWord X.b
  small : ∀ i, Short X.G X.S X.H L (Y i)
  letters : ∀ j, Fin v → Fin (X.D j).size
  pres : ∀ j, Presentation (X.D j).group (letters j) U
  pos : ∀ j, (Fin X.n → Fin (X.D j).size) → Fin r → Fin v
  len : Nat
  slot : Fin a → Fin len → Fin r
  spells : ∀ j π, X.valid j π → ∀ w,
    π (evalWord X.G X.S (Y w)) =
    prod (X.D j).group len (fun i => letters j (pos j π (slot w i)))

abbrev Flag (X : Context) := ∀ j, (Fin X.n → Fin (X.D j).size) → Prop

namespace Data
variable (D : Data X a r v U L)

def Marks (j) (P : X.Flag) (f : Name X (D.pres j) L) :=
  (∀ π h, P j π → ∀ z, f.raw (X.probe j π h) z = z) ∧
  ∀ i π h, ¬P i π → ∀ z, f.raw (X.probe i π h) z = (X.D i).group.one

theorem marks_commute {j k} {f : Name X (D.pres j) L} {g : Name X (D.pres k) L}
    {P Q : X.Flag} (p : D.Marks j P f) (q : D.Marks k Q g)
    (disjoint : ∀ i π, X.valid i π → P i π → Q i π → False) :
    X.Valid (fun x => Comm x.T (f.raw x) (g.raw x)) := by
  intro i π h x y
  by_cases hp : P i π
  · rw [q.2 _ _ h (disjoint _ _ h hp)]
    exact ((X.D i).group.mul_one _).trans ((X.D i).group.one_mul _).symm
  rw [p.2 _ _ h hp]
  exact ((X.D i).group.one_mul _).trans ((X.D i).group.mul_one _).symm

set_option genInjectivity false in
structure Cells (I : Type) where
  model : I → Fin X.s
  loc : ∀ j, (Fin X.n → Fin (X.D j).size) → I
  index : ∀ j π, X.valid j π → model (loc j π) = j
  parent : ∀ i, Name X (D.pres (model i)) L
  child : ∀ i, Fin r → Fin v → Name X (D.pres (model i)) L
  whole : ∀ i, D.Marks (model i) (fun j π => loc j π = i) (parent i)
  part : ∀ i t u, D.Marks (model i) (fun j π => loc j π = i ∧ D.pos j π t = u)
    (child i t u)

namespace Cells
variable {D} (C : D.Cells I)

theorem commute {i j} (ne : i ≠ j) : X.Valid
    (fun x => Comm x.T ((C.parent i).raw x) ((C.parent j).raw x)) :=
  D.marks_commute (C.whole i) (C.whole j)
    (fun _ _ _ l r => ne (l.symm.trans r))

theorem disjoint {i j} (ne : i ≠ j) (t u t' u') : X.Valid
    (fun x => Comm x.T ((C.child i t u).raw x) ((C.child j t' u').raw x)) :=
  D.marks_commute (C.part i t u) (C.part j t' u')
    (fun _ _ _ l r => ne (l.1.symm.trans r.1))

theorem separate (i t) {u w} (ne : u ≠ w) : X.Valid
    (fun x => Comm x.T ((C.child i t u).raw x) ((C.child i t w).raw x)) :=
  D.marks_commute (C.part i t u) (C.part i t w)
    (fun _ _ _ l r => ne (l.2.symm.trans r.2))

theorem decomposition (i t) : X.Valid (fun x => ∀ z, (C.parent i).raw x z =
    prod x.T v (fun u => (C.child i t u).raw x z)) := by
  intro j π h z
  by_cases e : C.loc j π = i
  · have at_i : C.model i = j := e ▸ C.index j π h
    subst j
    rw [CellProof.prod_single _ (D.pos _ π t), (C.whole i).1 _ h e,
      (C.part i t _).1 _ h ⟨e,rfl⟩]
    exact fun u ne => (C.part i t u).2 _ _ h (fun l => ne l.2.symm) _
  rw [(C.whole i).2 _ _ h e]
  exact (CellProof.prod_off _ (fun u => (C.part i t u).2 _ _ h (fun l => e l.1) z)).symm

structure Sound (x : X.View) : Prop where
  parent : ∀ i, (C.parent i).Matches x ((C.parent i).out x)
  child : ∀ i t u, (C.child i t u).Matches x ((C.child i t u).out x)
  commute : ∀ i j, i ≠ j → Comm x.T ((C.parent i).out x) ((C.parent j).out x)
  disjoint : ∀ i j, i ≠ j → ∀ t u t' u',
    Comm x.T ((C.child i t u).out x) ((C.child j t' u').out x)
  positions : ∀ i t z, (C.parent i).out x z =
    prod x.T v (fun u => (C.child i t u).out x z)

variable {C} {x : X.View}

noncomputable def Sound.partition (s : C.Sound x) : Partition x.T X.mods I r v where
  parent i := ⟨_,X.allowed (C.model i),(C.parent i).out x,(C.parent i).hom x⟩
  child i t u := (C.child i t u).out x
  hom i t u := (C.child i t u).hom x
  decompose := s.positions

theorem Sound.disjoint_parts (s : C.Sound x) : CellProof.Disjoint x.T s.partition.block := by
  rintro i j ne _ ⟨t,u,b,_,rfl⟩ _ ⟨t',u',c,_,rfl⟩
  exact (Counting.commuting _ _ _).mpr (s.disjoint i j ne t u t' u' b c)

theorem Sound.disjoint_parents (s : C.Sound x) :
    CellProof.Disjoint x.T (fun i => (s.partition.parent i).range) := by
  rintro i j ne _ ⟨b,_,rfl⟩ _ ⟨c,_,rfl⟩
  exact (Counting.commuting _ _ _).mpr (s.commute i j ne b c)

end Cells
end Data

end

section
variable {X : Context} {a r v L M U : Nat} {I : Type}

/-! ## Simultaneous cell equations and their sizes -/

theorem Force.guard {P : X.View → Prop} {e : Prop} (p : e → X.Force M a P) :
    X.Force M a (fun x => e → P x) := by
  by_cases h : e
  · exact (p h).map (fun _ hx _ => hx)
  exact Force.plain (fun _ hx => (h hx).elim)

namespace Data.Cells

def cost (c r v U : Nat) :=
  let table := U*1
  let pair := U*(U*1)
  c*table + c*(r*(v*table)) + c*(c*pair) +
  c*(c*(r*(v*(r*(v*pair))))) + c*(r*(v*(v*pair))) + c*(r*table)

variable {D : Data X a r v U L} (C : D.Cells I) [Fintype I]

theorem force (small : 4*L ≤ M) (parts : L+v*L ≤ M) :
    X.Force M (cost (Fintype.card I) r v U) C.Sound := by
  have parents := Force.all (fun i => (C.parent i).table small)
  have children := Force.all (fun i => Force.fin (fun t => Force.fin (fun u =>
    (C.child i t u).table small)))
  have parent_comm := Force.all (fun i => Force.all (fun j => Force.guard
    (fun ne : i ≠ j => (C.parent i).commuting (C.parent j) small (C.commute ne))))
  have child_comm := Force.all (fun i => Force.all (fun j => Force.guard
    (fun ne : i ≠ j => Force.fin (fun t => Force.fin (fun u => Force.fin (fun t' =>
      Force.fin (fun u' => (C.child i t u).commuting (C.child j t' u') small
        (C.disjoint ne t u t' u'))))))))
  have distinct := Force.all (fun i => Force.fin (fun t => Force.fin (fun u =>
    Force.fin (fun w => Force.guard (fun ne : u ≠ w =>
      (C.child i t u).commuting (C.child i t w) small (C.separate i t ne))))))
  have positions := Force.all (fun i => Force.fin (fun t =>
    (C.parent i).decomposition (C.child i t) parts (C.decomposition i t)))
  apply (((((parents.pair children).pair parent_comm).pair child_comm).pair distinct).pair positions).map
  intro x h
  obtain ⟨⟨⟨⟨⟨p,q⟩,pc⟩,qc⟩,off⟩,sum⟩ := h
  refine ⟨p,q,fun i j ne => pc i j ne (p i) (p j),
    fun i j ne t u l w => qc i j ne t u l w (q i t u) (q j l w),?_⟩
  exact fun i t => sum i t (p i) (q i t)
    (fun u w ne => off i t u w ne (q i t u) (q i t w))

end Data.Cells

end

section
open SWP.PositiveWalk
open SWP.CellProof (Partition prod prod_single prod_off)
open SWP.Coord (extend extend_old extend_last)
variable {n a r v L M U : Nat} {I : Type} {X : Context} {T : FinGroup n} {J : Fin n → Prop}
  {y z : Fin n}

/-! ## Reconstruction from occupied positions of the cells -/

def ProductOf (T : FinGroup n) (J : Fin n → Prop) (x : Fin n) :=
  ∃ d, ∃ f : Fin d → Fin n, x = prod T d f ∧ ∀ i, J (f i)

namespace ProductOf

theorem one (T : FinGroup n) (J) : ProductOf T J T.one :=
  ⟨0,Fin.elim0,rfl,fun i => Fin.elim0 i⟩

theorem push (p : ProductOf T J y) (hz : J z) : ProductOf T J (T.mul y z) := by
  obtain ⟨d,f,rfl,all⟩ := p
  refine ⟨d+1,extend f z,?_,?_⟩
  · simp only [prod,extend_old,extend_last]
  intro i
  rcases Coord.split i with rfl | ⟨j,rfl⟩
  · rwa [extend_last]
  rw [extend_old]
  exact all _

theorem atom (T : FinGroup n) (hz : J z) : ProductOf T J z := by
  simpa only [T.one_mul] using (one T J).push hz

theorem mul (p : ProductOf T J y) (q : ProductOf T J z) : ProductOf T J (T.mul y z) := by
  obtain ⟨d,f,rfl,all⟩ := q
  induction d with
  | zero => rw [prod,T.mul_one]; exact p
  | succ d ih =>
    rw [prod,← T.mul_assoc]
    exact (ih _ (fun i => all i.castSucc)).push (all _)

theorem fold {f : Fin r → Fin n} (h : ∀ i, ProductOf T J (f i)) :
    ProductOf T J (prod T r f) := by
  induction r with
  | zero => exact one _ _
  | succ r ih => exact (ih (f:=fun i => f i.castSucc) (fun i => h i.castSucc)).mul (h _)

end ProductOf

namespace Data
variable (D : Data X a r v U L)
def tuple (x : X.View) := fun j => x.val (D.Y j)

namespace Cells
variable {D} (C : D.Cells I)

def piece (x : X.View) (t : Fin r) (i : I) :=
  prod x.T v (fun u => (C.child i t u).raw x (D.letters (C.model i) u))

theorem off (j π) (h : X.valid j π) (t i) (ne : C.loc j π ≠ i) :
    C.piece (X.probe j π h) t i = (X.D j).group.one :=
  prod_off _ (fun u => (C.part i t u).2 _ _ h (fun a => ne a.1) _)

theorem on (j π) (h : X.valid j π) (t i) (hit : C.loc j π = i) :
    C.piece (X.probe j π h) t i = D.letters j (D.pos j π t) := by
  have e : C.model i = j := hit ▸ C.index j π h
  subst j
  rw [piece,prod_single _ (D.pos _ π t)]
  · exact (C.part i t _).1 _ h ⟨hit,rfl⟩ _
  exact fun u ne => (C.part i t u).2 _ _ h (fun l => ne l.2.symm) _

variable [Fintype I]

noncomputable def column (x : X.View) (t : Fin r) :=
  prod x.T (Fintype.card I) (fun j => C.piece x t ((Fintype.equivFin I).symm j))

theorem column_at (j π) (h : X.valid j π) (t) :
    C.column (X.probe j π h) t = D.letters j (D.pos j π t) := by
  let e := Fintype.equivFin I
  rw [column,prod_single _ (e (C.loc j π))]
  · exact C.on _ _ h t _ (e.symm_apply_apply _).symm
  intro i ne
  apply C.off
  intro eq
  exact ne ((e.apply_symm_apply i).symm.trans (congrArg e eq.symm))

noncomputable def rebuilt (x : X.View) (w : Fin a) :=
  prod x.T D.len (fun z => C.column x (D.slot w z))

theorem reconstruct (space : L+D.len*(Fintype.card I*(v*L)) ≤ M) :
    X.Force M (a*1) (fun x => ∀ w, D.tuple x w = C.rebuilt x w) := by
  apply Force.fin
  intro w
  have real (t) (i) : X.Real (v*L) (fun x => C.piece x t i) :=
    Real.prod (fun u => (C.child i t u).real (D.letters _ u))
  have col (t) : X.Real (Fintype.card I*(v*L)) (fun x => C.column x t) :=
    Real.prod (fun j => real t ((Fintype.equivFin I).symm j))
  apply (Real.atom (X:=X) (D.small w)).equation
    (Real.prod (fun z => col (D.slot w z))) space
  intro j π h
  exact (D.spells j π h w).trans
    (congrArg (prod (X.D j).group D.len) (funext fun z => (C.column_at j π h (D.slot w z)).symm))

variable {C} {x : X.View}

theorem Sound.laws (h : C.Sound x) (rebuild : ∀ w, D.tuple x w = C.rebuilt x w) :
    h.partition.laws (D.tuple x) := by
  refine ⟨?_,h.disjoint_parts,h.disjoint_parents⟩
  intro w
  change ProductOf x.T (fun z => ∃ i, h.partition.block i z) (D.tuple x w)
  rw [rebuild,rebuilt]
  apply ProductOf.fold
  intro z
  unfold column
  apply ProductOf.fold
  intro j
  unfold piece
  apply ProductOf.fold
  intro u
  let i := (Fintype.equivFin I).symm j
  apply ProductOf.atom
  exact ⟨i,D.slot w z,u,D.letters (C.model i) u,trivial,(h.child i (D.slot w z) u).2 u⟩

def Fits (C : D.Cells I) (x : X.View) := ∃ h : C.Sound x, h.partition.laws (D.tuple x)

theorem fit (C : D.Cells I) (small : 4*L ≤ M) (parts : L+v*L ≤ M)
    (space : L+D.len*(Fintype.card I*(v*L)) ≤ M) :
    X.Force M (cost (Fintype.card I) r v U+a*1) C.Fits :=
  ((C.force small parts).pair (C.reconstruct space)).map
    fun _ h => ⟨h.1,h.1.laws h.2⟩

end Cells
end Data

end

section
open SWP.PositiveWalk
open SWP.Section (Hom)
open SWP.Schedule (Candidate Maps)
open SWP.CellProof (Partition Residual Eligible Rigid Abelian)
open SWP.CosetWords (Whole SignedGenerates whole_subgroup)
variable {X : Context} {a r v L M U n f d K : Nat} {I : Type}

/-! ## Completeness of position partitions

Only the vector of position values has to be hashed. In a rigid quotient
with abelian residual subgroup, one matrix separates those vectors for
all its detecting projections. The model index is kept separately.
-/

def View.Onto (x : X.View) := Maps X.G X.H x.T Whole x.π

set_option genInjectivity false in
structure Hashes (r v K f d : Nat) where
  tag : Fin f → (Fin r → Fin v) → Fin d
  separates : ∀ {l}, l ≤ 2*K^2 → ∀ z : Fin l → Fin r → Fin v,
    ∃ h, ∀ i j, tag h (z i) = tag h (z j) → ∀ t, z i t = z j t

namespace Data
variable {D : Data X a r v U L} {C : D.Cells I} {x : X.View}

/-- The chosen homomorphisms agree with their raw spellings on a
generating set. Hence a projection hitting a child must see the label
of its own normalized probe, even when the model is very large. -/
theorem Cells.Sound.support (s : C.Sound x)
    {c : Candidate x.m} (e : Eligible x.T X.mods c)
    (j π) (h : X.valid j π)
    (ker : ∀ z, X.H z → (π z = (X.D j).group.one ↔ c.proj (x.π z) = c.model.group.one))
    (i t u) (hit : s.partition.Hit c i t u) :
    C.loc j π = i ∧ D.pos j π t = u := by
  apply Classical.byContradiction
  intro miss
  let N := C.child i t u
  let g := fun z => c.proj (N.out x z)
  have hom : Hom (X.D (C.model i)).group Whole c.model.group g := by
    intro y z _ _
    unfold g
    rw [N.hom _ _ _ trivial trivial,e.2.mul _ _ trivial trivial]
  have agree (z) (hz : z ∈ (D.pres (C.model i)).B) : g z = c.model.group.one := by
    obtain ⟨w,mem,val⟩ := N.real z
    have off : N.raw (X.probe j π h) z = (X.D j).group.one := (C.part i t u).2 _ _ h miss z
    have eq : N.out x z = N.raw x z := (s.child i t u).1 z hz
    unfold g
    dsimp only at val
    rw [eq,← val]
    exact (ker _ mem.1).mp ((val _).trans off)
  obtain ⟨z,ne⟩ := hit
  exact ne ((D.pres _).agree hom
    (g:=fun _ => c.model.group.one) (fun _ _ _ _ => (c.model.group.one_mul _).symm)
    agree z)

set_option genInjectivity false in
structure Family (D : Data X a r v U L) (B : Hashes r v K f d) where
  base : D.Cells (Fin X.s)
  split : Fin r → D.Cells (Fin X.s × Fin v)
  hashed : Fin f → D.Cells (Fin X.s × Fin d)
  linked : ∀ t x (p : base.Sound x) (q : (split t).Sound x),
    p.partition.Links t q.partition
  codes : ∀ h j π, X.valid j π → ((hashed h).loc j π).2 = B.tag h (D.pos j π)

namespace Family
variable {B : Hashes r v K f d} (F : D.Family B)

def Fits (x : X.View) :=
  F.base.Fits x ∧ (∀ t, (F.split t).Fits x) ∧ ∀ h, (F.hashed h).Fits x

theorem abelian (ok : F.Fits x) (onto : x.Onto) (bound : x.m ≤ 2^(2*K^2))
    (gen : SignedGenerates x.T (D.tuple x)) (rig : Rigid x.T X.mods)
    (ab : Abelian x.T (Residual x.T X.mods)) : CellProof.Faithful x.T X.mods := by
  obtain ⟨l,le,c,tests⟩ := CellProof.factors x.T X.mods bound
  have each (i) : ∃ z : Fin r → Fin v, ∀ h (s : (F.hashed h).Sound x) k t u,
      s.partition.Hit (c i) k t u → k.2 = B.tag h z ∧ z t = u := by
    have ep := tests.1 i
    obtain ⟨j,π,h,ker⟩ := X.covers _ ep.1 _ (Schedule.Maps.pull onto ep.2)
    refine ⟨D.pos j π,?_⟩
    intro a s k t u hit
    obtain ⟨p,q⟩ := s.support ep j π h ker k t u hit
    exact ⟨(congrArg Prod.snd p.symm).trans (F.codes a j π h),q⟩
  obtain ⟨z,read⟩ := Classical.axiomOfChoice each
  obtain ⟨h,sep⟩ := B.separates le z
  obtain ⟨s,laws⟩ := ok.2.2 h
  apply Partition.enough rig gen laws
  intro k t u w left right
  obtain ⟨i,hi⟩ := Partition.seen ab tests k t u left
  obtain ⟨j,hj⟩ := Partition.seen ab tests k t w right
  obtain ⟨a,b⟩ := read i h s k t u hi
  obtain ⟨p,q⟩ := read j h s k t w hj
  exact b.symm.trans ((sep i j (a.symm.trans p) t).trans q)

theorem faithful (ok : F.Fits x) (onto : x.Onto) (bound : x.m ≤ 2^(2*K^2))
    (gen : SignedGenerates x.T (D.tuple x)) (rig : Rigid x.T X.mods) :
    CellProof.Faithful x.T X.mods := by
  rcases CellProof.split x.T X.mods with ab | non
  · exact F.abelian ok onto bound gen rig ab
  obtain ⟨s,laws⟩ := ok.1
  apply Partition.enough rig gen laws
  apply Partition.nonabelian rig non gen
  intro t
  obtain ⟨w,h⟩ := ok.2.1 t
  exact ⟨w.partition,h,F.linked t x s w⟩

theorem complete {W : Fin n → SignedWord X.b}
    (live : ∀ i, X.Rel (W i))
    (all : ∀ y : X.View, (∀ i, y.val (W i) = y.T.one) → F.Fits y)
    (onto : x.Onto) (bound : x.m ≤ 2^(2*K^2))
    (gen : SignedGenerates x.T (D.tuple x)) (z) :
    Compression.Closure x.T (fun i => x.val (W i)) z ↔ Residual x.T X.mods z := by
  apply CellProof.complete (fun i => Schedule.Maps.simple_into onto (live i))
  apply CellProof.descend
  intro m T π q rig
  let y : X.View := ⟨m,T,fun a => π (x.π a),fun a b ha hb => by
    dsimp only
    rw [x.hom _ _ ha hb,q.epi.map_mul]⟩
  have surj : y.Onto := by
    refine ⟨X.sub,whole_subgroup _,y.hom,fun _ _ => trivial,?_⟩
    intro u _
    obtain ⟨v,rfl⟩ := q.epi.onto u
    obtain ⟨w,hw,rfl⟩ := Schedule.Maps.onto onto v trivial
    exact ⟨w,hw,rfl⟩
  have lifted := CellProof.Generators.map (Y:=D.tuple x) gen q.epi
  exact F.faithful (all y q.kills) surj (Nat.le_trans (CellProof.bounded q.epi) bound)
    lifted rig

end Family
end Data

end

end SWP.RootRelations.Context
