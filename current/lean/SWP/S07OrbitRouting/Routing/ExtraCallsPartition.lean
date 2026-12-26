import SWP.S07OrbitRouting.Tags.EarlierInversion

/-! # A prime power in an induced tag is attained by an actual prerequisite -/

namespace SWP.ExtraCalls
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step term)
open SWP.OrbitBudget (entry)
open SWP.Earlier (Orbit Prior Catalogue Lcm Induced)
open SWP.SimpleQuotients (Epi)
variable {a b c d e f h i j k m n q r s t u v w C K M Q : Nat} {G : FinGroup n} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {F D : Fin r → Nat} {x y z : Fin r} {g : Fin n}
  {p : Nat}

theorem remove (hp : Periods.Prime p) (hit : p^(a+1) ∣ p*m) (div : t ∣ p*m)
    (avoid : ¬p^(a+1) ∣ t) : t ∣ m := by
  obtain ⟨y,e⟩ := div
  by_cases h : p ∣ y
  · obtain ⟨w,rfl⟩ := h
    rw [Nat.mul_left_comm] at e
    exact ⟨w,Nat.eq_of_mul_eq_mul_left hp.pos e⟩
  rw [e,Nat.mul_comm] at hit
  exact (avoid (hp.power_cancel h hit)).elim

theorem attained (hp : Periods.Prime p) (hit : p^(a+1) ∣ D x) (tag : Lcm (Induced O F x) (D x))
    (dec : ∀ y, Prior O y x ∨ ¬Prior O y x) :
    ∃ y, Prior O y x ∧ p^(a+1) ∣ F y := by
  have test (y) : (Prior O y x ∧ p^(a+1) ∣ F y) ∨ ¬(Prior O y x ∧ p^(a+1) ∣ F y) := by
    rcases dec y with yes | no
    · exact (Decidable.em (p^(a+1) ∣ F y)).imp (fun h => ⟨yes,h⟩) (fun h d => h d.2)
    exact .inr (fun h => no h.1)
  rcases Coord.finite_cases _ test with found | none
  · exact found
  have dv : p ∣ D x :=
    Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) hit
  obtain ⟨m,e⟩ := dv
  rw [e] at hit
  have least : D x ∣ m := by
    apply tag.least
    rintro _ ⟨y,h,rfl⟩
    have mul := tag.multiple _ ⟨y,h,rfl⟩
    rw [e] at mul
    exact remove hp hit mul (fun d => none y ⟨h,d⟩)
  have pos := tag.pos
  rw [e] at pos
  have pm : 0 < m := Periods.dvd_positive pos (Nat.dvd_mul_left _ _)
  have lt := Nat.mul_lt_mul_of_pos_right hp.1 pm
  rw [Nat.one_mul,← e] at lt
  exact (Nat.not_le_of_lt lt (Nat.le_of_dvd pm least)).elim

section

/-! ## Grouping actual simple and auxiliary tests and taking their downward closure -/

def AuxAt (O : Fin r → Orbit G steps) (x : Fin r) (i : Nat) :=
  i < (O x).level ∧ entry steps i = some .derived

set_option genInjectivity false in
structure Keys (O : Fin r → Orbit G steps) (q : Nat) where
  key : Fin r → Fin q
  aux : Fin r → Nat → Fin q
  level : Fin q → Nat
  atKey : ∀ x, level (key x) = (O x).level
  atAux : ∀ x i, AuxAt O x i → level (aux x i) = i
  separate : ∀ x y i, AuxAt O x i → aux x i ≠ key y

variable (Z : Keys O q) {u₀ u₁ u₂ : Fin q}

def Parent (z : Fin q) (x : Fin r) :=
  z = Z.key x ∨ ∃ i, AuxAt O x i ∧ z = Z.aux x i

def Edge (a b : Fin q) :=
  Z.level a < Z.level b ∧ ∃ x, Parent Z b x ∧
    ((∃ y, Prior O y x ∧ a = Z.key y) ∨ (∃ i, AuxAt O x i ∧ a = Z.aux x i))

inductive Path (Z : Keys O q) : Fin q → Fin q → Prop
  | one {a b : Fin q} (p : Edge Z a b) : Path Z a b
  | step {a b c : Fin q} (p : Path Z a b) (r : Edge Z b c) : Path Z a c

variable {Z}

theorem Path.lt (p : Path Z u₀ u₁) : Z.level u₀ < Z.level u₁ := by
  induction p with
  | one e => exact e.1
  | step _ e ih => exact Nat.lt_trans ih e.1

theorem Path.trans (p : Path Z u₀ u₁) (v : Path Z u₁ u₂) : Path Z u₀ u₂ := by
  induction v with
  | one e => exact .step p e
  | step _ e ih => exact .step ih e

theorem simple (Z : Keys O q) (p : Prior O x y) : Path Z (Z.key x) (Z.key y) :=
  .one ⟨by rw [Z.atKey,Z.atKey]; exact p.lt,y,.inl rfl,.inl ⟨x,p,rfl⟩⟩

theorem auxiliary (Z : Keys O q) (p : AuxAt O x i) : Path Z (Z.aux x i) (Z.key x) :=
  .one ⟨by rw [Z.atKey,Z.atAux _ _ p]; exact p.1,x,.inl rfl,.inr ⟨i,p,rfl⟩⟩

structure Weights (Z : Keys O q) (F D : Fin r → Nat) (attr tag : Fin q → Nat) : Prop where
  data : ∀ x, Lcm (Induced O F x) (D x)
  value : ∀ x, attr (Z.key x) = F x
  given : ∀ x, tag (Z.key x) = D x
  unit : ∀ x i, AuxAt O x i → attr (Z.aux x i) = 1
  inheritTag : ∀ x i, AuxAt O x i → tag (Z.aux x i) = D x

variable {attr tag : Fin q → Nat}

theorem Weights.parent (w : Weights Z F D attr tag) (p : Parent Z u₁ x) : tag u₁ = D x := by
  rcases p with rfl | ⟨i,e,rfl⟩
  · exact w.given _
  exact w.inheritTag _ _ e

theorem Weights.edge (w : Weights Z F D attr tag) (p : Edge Z u₀ u₁) :
    attr u₀ ∣ tag u₁ ∧ tag u₀ ∣ tag u₁ := by
  obtain ⟨_,x,up,lo⟩ := p
  rw [w.parent up]
  rcases lo with ⟨y,pr,rfl⟩ | ⟨i,h,rfl⟩
  · rw [w.value,w.given]
    refine ⟨(w.data x).multiple _ ⟨y,pr,rfl⟩,(w.data y).least _ ?_⟩
    rintro _ ⟨z,r,rfl⟩
    exact (w.data x).multiple _ ⟨z,r.trans pr,rfl⟩
  rw [w.unit _ _ h,w.inheritTag _ _ h]
  exact ⟨Nat.one_dvd _,Nat.dvd_refl _⟩

theorem Weights.path (w : Weights Z F D attr tag) (p : Path Z u₀ u₁) :
    attr u₀ ∣ tag u₁ ∧ tag u₀ ∣ tag u₁ := by
  induction p with
  | one e => exact w.edge e
  | step _ e ih =>
    exact ⟨Nat.dvd_trans ih.1 (w.edge e).2,Nat.dvd_trans ih.2 (w.edge e).2⟩

end

section

/-! ## Locating witnesses before and after grouping by key -/

def Hits (T : Fin s → Nat) (d : Nat) := ∃ i, T i ∣ d

theorem hits_cases (T : Fin s → Nat) (d : Nat) : Hits T d ∨ ¬Hits T d := by
  rcases Coord.finite_cases (fun i => T i ∣ d)
      (fun i => Decidable.em (T i ∣ d)) with h | no
  · exact .inl h
  exact .inr (fun ⟨i,p⟩ => no i p)

set_option genInjectivity false in
structure Split (O : Fin r → Orbit G steps) (q s : Nat) where
  Z : Keys O q
  active : Fin r → Prop
  F : Fin r → Nat
  D : Fin r → Nat
  attr : Fin q → Nat
  tag : Fin q → Nat
  weights : Weights Z F D attr tag
  T : Fin s → Nat
  valid : ∀ i, ∃ p a, Periods.Prime p ∧ T i = p^(a+1)
  decideActive : ∀ x, active x ∨ ¬active x
  decidePrior : ∀ x y, Prior O x y ∨ ¬Prior O x y

variable {Z : Keys O q} {u₀ u₁ u₂ : Fin q} {T : Fin s → Nat} {B₀ : Split O q s}

def Split.R (B₀ : Split O q s) (x) := B₀.active x ∧ Hits B₀.T (B₀.D x)
def Split.Sside (B₀ : Split O q s) (x) := B₀.active x ∧ ¬Hits B₀.T (B₀.D x)
def Witness (B₀ : Split O q s) (x y) :=
  B₀.R y ∧ Prior O x y ∧ Hits B₀.T (B₀.F x)

theorem locate (p : B₀.R y) : ∃ x, Witness B₀ x y := by
  obtain ⟨i,hit⟩ := p.2
  obtain ⟨t,a,hp,e⟩ := B₀.valid i
  rw [e] at hit
  obtain ⟨x,pr,dv⟩ := attained hp hit (B₀.weights.data y) (fun x => B₀.decidePrior x y)
  exact ⟨x,p,pr,i,by rw [e]; exact dv⟩

theorem Witness.outside (p : Witness B₀ x y) (h : B₀.Sside z) :
    ¬Path B₀.Z (B₀.Z.key x) (B₀.Z.key z) := by
  intro path
  obtain ⟨i,hit⟩ := p.2.2
  have dv := (B₀.weights.path path).1
  rw [B₀.weights.value,B₀.weights.given] at dv
  exact h.2 ⟨i,Nat.dvd_trans hit dv⟩

def Mark (B₀ : Split O q s) (j : Nat) (u₀ : Fin q) :=
  ∃ x y, Witness B₀ x y ∧ (O x).level = j ∧ u₀ = B₀.Z.key x

def Call (B₀ : Split O q s) (j : Nat) (u : Fin q) :=
  Mark B₀ j u ∨ (∃ v, Mark B₀ j v ∧ Path B₀.Z u v) ∨
    ∃ x, B₀.Sside x ∧ Path B₀.Z u (B₀.Z.key x)

def Maximal (Z : Keys O q) (C : Fin q → Prop) (u) :=
  C u ∧ ∀ v, C v → ¬Path Z u v

theorem Mark.level (p : Mark B₀ j u₀) : B₀.Z.level u₀ = j := by
  obtain ⟨x,_,_,e,rfl⟩ := p
  exact (B₀.Z.atKey x).trans e

theorem Mark.apart (p : Mark B₀ j u₀) (h : B₀.Sside z) :
    ¬Path B₀.Z u₀ (B₀.Z.key z) := by
  obtain ⟨x,_,w,_,rfl⟩ := p
  exact w.outside h

theorem Mark.free (p : Mark B₀ j u₀) (e : Mark B₀ j u₁) : ¬Path B₀.Z u₀ u₁ := by
  intro path
  have lt := path.lt
  rw [p.level,e.level] at lt
  exact Nat.lt_irrefl _ lt

theorem Mark.maximal (p : Mark B₀ j u₀) : Maximal B₀.Z (Call B₀ j) u₀ := by
  refine ⟨.inl p,?_⟩
  intro v h path
  rcases h with m | ⟨u,m,k⟩ | ⟨x,a,k⟩
  · exact p.free m path
  · exact p.free m (path.trans k)
  exact p.apart a (path.trans k)

theorem Call.closed (p : Call B₀ j u₁) (h : Path B₀.Z u₀ u₁) : Call B₀ j u₀ := by
  rcases p with m | ⟨u,m,k⟩ | ⟨x,a,k⟩
  · exact .inr (.inl ⟨_,m,h⟩)
  · exact .inr (.inl ⟨_,m,h.trans k⟩)
  exact .inr (.inr ⟨_,a,h.trans k⟩)

end

section
variable {Z : Keys O q} {u₀ u₁ u₂ : Fin q} {T : Fin s → Nat} {B₀ : Split O q s}

/-! ## Auxiliary domains, descent and the quotient obstruction at a point -/

def Passed (O : Fin r → Orbit G steps) (x : Fin r) (g : Fin n) :=
  (∀ y, Prior O y x → (O y).ψ g = (O y).A.one) ∧
  (∀ i, AuxAt O x i → OrbitTests.Auxiliary (O x).A (O x).ψ steps i g)

theorem Passed.before (cat : Catalogue O) (p : Passed O x g) :
    OrbitTests.Before G (O x).A (O x).ψ steps (O x).level g := by
  refine ⟨fun i lt e => p.2 i ⟨lt,e⟩,?_⟩
  intro i lt ms e M mem f onto y hy
  have on := (OrbitPull.maps (O x).node.action steps i).pull onto
  obtain ⟨z,eq,att⟩ := cat i M _ ⟨ms,e,mem⟩ on
  have pr : Prior O z x := by
    unfold Prior
    rw [eq]
    exact ⟨M,_,.first lt ⟨ms,e,mem⟩ ⟨f,onto,fun _ _ => rfl⟩,att⟩
  exact att.fixed (p.1 z pr) on y hy

theorem Passed.image (cat : Catalogue O) (p : Passed O x g) :
    SimpleQuotients.Image (O x).ψ (term G steps (O x).level) ((O x).ψ g) :=
  OrbitTests.reached (O x).node.action (O x).upto (p.before cat)

theorem Passed.fixed (cat : Catalogue O) (p : Passed O x g) : (O x).θ g = (O x).P.one := by
  obtain ⟨y,hy,e⟩ := p.image cat
  have same : (O x).ψ (G.mul g (G.inv y)) = (O x).A.one := by
    rw [(O x).node.action.map_mul,(O x).node.action.inv,e,(O x).A.mul_inv]
  have unit := (O x).node.point_kernel same
  have hit := ((O x).node.fixed y).mpr ((O x).node.inside hy)
  rw [(O x).node.point.map_mul,(O x).node.point.inv] at unit
  exact ((SimpleQuotients.ratio_one _ _ _).mp unit).trans hit

theorem detects (sch : Projective.Schreier) (pr : Prior O x y)
    (h : (O x).ψ g ≠ (O x).A.one) : (O y).θ g ≠ (O y).P.one := by
  obtain ⟨_,_,prior,attached⟩ := pr
  exact fun eq => h (attached.kill (O y).node.point
    ((OrbitPull.strict_iff (O y).node sch).mp prior).2.2 eq)

set_option genInjectivity false in
structure Pin (o : Orbit G steps) where
  row : Fin o.node.b
  z : Fin o.node.d
  nontrivial : z ≠ o.node.T.one
  involution : o.node.T.mul z z = o.node.T.one
  lift : Fin n
  level : term G steps o.level lift
  value : o.node.π row lift = z
  other : ∀ i, i ≠ row → o.node.π i lift = o.node.T.one

variable {o : Orbit G steps}

theorem Pin.live (h : Pin o) : o.ψ h.lift ≠ o.A.one := by
  intro eq
  apply h.nontrivial
  rw [← h.value]
  apply Mixed.center o.node.coord.simple
  intro z
  obtain ⟨y,hy,rfl⟩ := (o.node.coord.onto h.row).surj z
  have hom : Hom G (term G steps o.level) o.node.T (o.node.π h.row) :=
    (o.node.coord.onto _).mul
  rw [← hom.conj o.node.coord.normal.group h.level hy]
  exact (o.node.kernel _).mp eq _ y hy

end

section
open AltInvert (Dictionary expand)
open SWP.WordMerge (count weight copies)
open SWP.Probability (sumFin sumFin_congr sumFin_add sumFin_const sumFin_delta)
variable {U : Dictionary 2 b} {P Q₀ : PositiveWord b}

/-! ## Positive variants, their binary lengths and their differences -/

def Balanced (P Q : PositiveWord b) := ∀ i, count i P = count i Q

def Variant (U : Dictionary 2 b) (P Q : PositiveWord b) :=
  Balanced P Q ∧ expand U P ≠ expand U Q

theorem weight_sum (f : Fin b → Nat) (P : PositiveWord b) :
    weight f P = sumFin b (fun i => count i P*f i) := by
  induction P with
  | nil =>
    have e : sumFin b (fun i => count i []*f i) = sumFin b (fun _ => 0) :=
      sumFin_congr (fun i => Nat.zero_mul (f i))
    rw [e,sumFin_const,Nat.mul_zero]
    rfl
  | cons j p ih =>
    rw [weight,ih]
    have e (i) : count i (j::p)*f i = (if j = i then f j else 0)+count i p*f i := by
      change ((if j = i then 1 else 0)+count i p)*f i = _
      rw [Nat.add_mul]
      by_cases h : j = i
      · rw [h,ite_eq_left rfl,ite_eq_left rfl,Nat.one_mul]
      rw [ite_eq_right h,ite_eq_right h,Nat.zero_mul]
    rw [sumFin_congr e,sumFin_add,sumFin_delta]

theorem Balanced.weight (h : Balanced P Q₀) (f : Fin b → Nat) :
    WordMerge.weight f P = WordMerge.weight f Q₀ := by
  rw [weight_sum,weight_sum]
  exact sumFin_congr (fun i => congrArg (fun x => x*f i) (h i))

theorem Balanced.length (h : Balanced P Q₀) : P.length = Q₀.length := by
  rw [← WordMerge.weight_one,← WordMerge.weight_one Q₀]
  exact h.weight _

theorem expanded (U : Dictionary a b) (P : PositiveWord b) :
    (expand U P).length = weight (fun i => (U i).length) P := by
  induction P with
  | nil => rfl
  | cons j p ih => rw [expand,List.length_append,ih,weight]

theorem Balanced.width (h : Balanced P Q₀) (U : Dictionary a b) :
    (expand U P).length = (expand U Q₀).length := by
  rw [expanded,expanded]; exact h.weight _

def diff (G : FinGroup n) (S : Fin b → Fin n) (P Q : PositiveWord b) :=
  G.mul (evalPositive G S P) (G.inv (evalPositive G S Q))

theorem passed {T : FinGroup m} {π : Fin n → Fin m} (ep : Epi G T π) :
    π (diff G S P Q₀) = T.one ↔ π (evalPositive G S P) = π (evalPositive G S Q₀) := by
  rw [diff,ep.map_mul,ep.inv]; exact SimpleQuotients.ratio_one _ _ _

end

section
variable {Z : Keys O q} {u₀ u₁ u₂ : Fin q} {T : Fin s → Nat} {B₀ : Split O q s}

/-! ## Finite selection of the marked key set and the levels requiring calls -/

theorem either {R : Fin d → Prop} (a : ∀ i, R i ∨ ¬R i) :
    (∃ i, R i) ∨ ¬∃ i, R i :=
  (Coord.finite_cases R a).imp id (fun no ⟨i,p⟩ => no i p)

theorem both {P Q : Prop} (a : P ∨ ¬P) (b : Q ∨ ¬Q) :
    (P ∧ Q) ∨ ¬(P ∧ Q) :=
  a.elim (fun p => b.imp (fun q => ⟨p,q⟩) (fun no h => no h.2))
    (fun no => .inr (fun h => no h.1))

theorem witnesses (B₀ : Split O q s) (x y) : Witness B₀ x y ∨ ¬Witness B₀ x y :=
  both (both (B₀.decideActive y) (hits_cases _ _))
    (both (B₀.decidePrior x y) (hits_cases _ _))

theorem selected (B₀ : Split O q s) (j) (u) : Mark B₀ j u ∨ ¬Mark B₀ j u := by
  unfold Mark
  apply either
  intro x
  apply either
  intro y
  exact both (witnesses _ _ _) (both (Decidable.em _) (Decidable.em _))

def Needed (B₀ : Split O q s) (j) := ∃ u, Mark B₀ j u

theorem needed (B₀ : Split O q s) (j) : Needed B₀ j ∨ ¬Needed B₀ j :=
  either (selected _ _)

theorem Mark.bound (p : Mark B₀ j u₀) : j < steps.length := by
  obtain ⟨x,y,w,rfl,_⟩ := p
  exact Nat.lt_of_lt_of_le w.2.1.lt (O y).upto

theorem Mark.simple (p : Mark B₀ j u₀) : ∃ x, u₀ = B₀.Z.key x := by
  obtain ⟨x,_,_,_,e⟩ := p
  exact ⟨x,e⟩

theorem Mark.trace (p : Mark B₀ j u₀) :
    ∃ y, B₀.R y ∧ Path B₀.Z u₀ (B₀.Z.key y) := by
  obtain ⟨x,y,w,_,rfl⟩ := p
  exact ⟨y,w.1,ExtraCalls.simple B₀.Z w.2.1⟩

theorem Call.trace (p : Call B₀ j u₀) :
    ∃ y, B₀.active y ∧ Path B₀.Z u₀ (B₀.Z.key y) := by
  rcases p with m | ⟨u,m,k⟩ | ⟨x,a,k⟩
  · obtain ⟨y,h,path⟩ := m.trace
    exact ⟨y,h.1,path⟩
  · obtain ⟨y,h,path⟩ := m.trace
    exact ⟨y,h.1,k.trans path⟩
  exact ⟨x,a.1,k⟩

end

section
variable {Z : Keys O q} {u₀ u₁ u₂ : Fin q} {T : Fin s → Nat} {B₀ : Split O q s}
open AltInvert (Dictionary expand)
open SWP.WordMerge (count weight copies)
open SWP.Probability (sumFin sumFin_congr sumFin_add sumFin_const sumFin_delta)
variable {U : Dictionary 2 b} {P Q₀ : PositiveWord b}
variable {pins : ∀ x, Pin (O x)} {C₀ sel : Fin q → Prop}

/-! ## Restricting prepared variants to the designated constituents -/

structure Selection (Z : Keys O q) (C₀ sel : Fin q → Prop) : Prop where
  cases : ∀ u, sel u ∨ ¬sel u
  simple : ∀ u, sel u → ∃ x, u = Z.key x
  maximal : ∀ u, sel u → Maximal Z C₀ u

theorem selection (B₀ : Split O q s) (j) :
    Selection B₀.Z (Call B₀ j) (Mark B₀ j) :=
  ⟨selected B₀ j,fun _ m => m.simple,fun _ m => m.maximal⟩

structure Prescribed (Z : Keys O q) (C₀ sel : Fin q → Prop)
    (pins : ∀ x, Pin (O x)) (g : Fin n) : Prop where
  request : ∀ x, sel (Z.key x) → (O x).ψ g = (O x).ψ (pins x).lift
  other : ∀ x, C₀ (Z.key x) → ¬sel (Z.key x) → (O x).ψ g = (O x).A.one
  auxiliary : ∀ x i, AuxAt O x i → C₀ (Z.aux x i) →
    OrbitTests.Auxiliary (O x).A (O x).ψ steps i g

/-- A special case of the preparation of controls, with the positive reference
    power chosen before the selection. -/
def Prepared (S : Fin b → Fin n) (U : Dictionary 2 b) (Z : Keys O q)
    (C₀ : Fin q → Prop) (pins : ∀ x, Pin (O x)) (Q : PositiveWord b) (K : Nat) :=
  ∃ m, m ≤ K ∧ ∀ sel, Selection Z C₀ sel → ∃ P, Variant U P (copies Q m) ∧
    Prescribed Z C₀ sel pins (diff G S P (copies Q m))

theorem Prescribed.active (p : Prescribed Z C₀ sel pins g) (m : sel (Z.key x)) :
    (O x).ψ g ≠ (O x).A.one := fun eq => (pins x).live ((p.request _ m).symm.trans eq)

theorem Prescribed.down (p : Prescribed Z C₀ sel pins g)
    (below : ∀ u, Path Z u (Z.key x) → C₀ u ∧ ¬sel u) : Passed O x g := by
  constructor
  · intro y pr
    have e := below _ (simple Z pr)
    exact p.other _ e.1 e.2
  exact fun i h => p.auxiliary _ _ h (below _ (ExtraCalls.auxiliary Z h)).1

theorem Prescribed.quiet (p : Prescribed B₀.Z (Call B₀ j) (Mark B₀ j) pins g)
    (h : B₀.Sside x) : Passed O x g :=
  p.down (fun _ path => ⟨.inr (.inr ⟨_,h,path⟩),fun m => m.apart h path⟩)

theorem Prescribed.separates (sch : Projective.Schreier)
    (p : Prescribed B₀.Z (Call B₀ j) (Mark B₀ j) pins g)
    (w : Witness B₀ x y) (lev : (O x).level = j) : (O y).θ g ≠ (O y).P.one :=
  detects sch w.2.1 (p.active ⟨x,y,w,lev,rfl⟩)

end

end SWP.ExtraCalls
