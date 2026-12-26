import SWP.S07OrbitRouting.Tags.ThirdBound

/-! # Refinement of both kinds of keys with one fixed third tag -/

namespace SWP.LastTree
open SWP.PositiveWalk SWP.Counting
open SWP.Earlier (Orbit Prior Order)
open SWP.ExtraCalls (Keys AuxAt Parent Edge Path Maximal)
open SWP.Periods (Test Tree PeriodTree Admissible EndsAt)
open SWP.Schedule (Step)
open SWP.TwoLeaves (Closed Visit Next Indexed Simple OddPart)
open SWP.AltInvert (Dictionary)
open SWP.Affine (gp)
variable {a b c d e f h i j m n q r s t u v w B K M N Q R : Nat} {G : FinGroup n}
  {S : Fin b → Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {F : Fin r → Nat}
  {Z : Keys O q} {Y : Keys O Q} {tag : Fin q → Nat} {x y : Fin r} {A A₀ A₁ : Fin q → Prop}
  {u₀ u₁ : Fin q} {side : Bool} {I : Dictionary b b} {test : Test} {tr : Tree}

set_option genInjectivity false in
structure Refinement (Z : Keys O q) (Y : Keys O Q) (F : Fin r → Nat) (R : Nat) where
  forget : Fin Q → Fin q
  slot : Fin Q → Fin R
  inj : ∀ u v, forget u = forget v → slot u = slot v → u = v
  key : ∀ x, forget (Y.key x) = Z.key x
  aux : ∀ x i, forget (Y.aux x i) = Z.aux x i
  level : ∀ v, Z.level (forget v) = Y.level v
  read : ∀ v x, Parent Y v x → 0 < F x → F x ≤ R → (slot v).val+1 = F x

def index (p : 0 < R) (u : Nat) : Fin R :=
  if h : u-1 < R then ⟨u-1,h⟩ else ⟨0,p⟩

theorem index_ok (p : 0 < R) (pos : 0 < u) (le : u ≤ R) : (index p u).val+1 = u := by
  obtain ⟨t,h⟩ := SWP.gap pos
  rw [Nat.add_comm] at h
  rw [← h] at le ⊢
  unfold index
  rw [dite_eq_left (show t+1-1 < R from le)]
  exact congrArg Nat.succ (Nat.succ_sub_one t)

theorem refine_keys (Z : Keys O q) (F : Fin r → Nat) (p : 0 < R) :
    ∃ Y : Keys O (q*R), Nonempty (Refinement Z Y F R) := by
  obtain ⟨B⟩ := Gain.pairs q R
  let K (x) := Extract.pack (Z.key x) (index p (F x))
  let T (x i) := Extract.pack (Z.aux x i) (index p (F x))
  have first (x) : B.left (K x) = Z.key x := B.fst _ _
  have second (x i) : B.left (T x i) = Z.aux x i := B.fst _ _
  let Y : Keys O (q*R) :=
    ⟨K,T,fun v => Z.level (B.left v),fun x => (congrArg Z.level (first x)).trans (Z.atKey x),
      fun x i h => (congrArg Z.level (second x i)).trans (Z.atAux _ _ h),
      fun x y i h e => Z.separate x y i h ((second x i).symm.trans
        ((congrArg B.left e).trans (first y)))⟩
  refine ⟨Y,⟨⟨B.left,B.right,fun _ _ => B.inj,first,second,fun _ => rfl,?_⟩⟩⟩
  intro v x h pos le
  rcases h with rfl | ⟨i,_,rfl⟩
  · change (B.right (Extract.pack _ _)).val+1 = _
    rw [B.snd]
    exact index_ok p pos le
  change (B.right (Extract.pack _ _)).val+1 = _
  rw [B.snd]
  exact index_ok p pos le

section
variable {X : Refinement Z Y F R} {v₀ v₁ : Fin Q}

/-! ## Forgetting the field preserves edges and pulls back a closed family -/

namespace Refinement
variable (X)

def Back (A : Fin q → Prop) (v : Fin Q) :=
  A (X.forget v) ∧ ∃ x, Parent Y v x

theorem parent (p : Parent Y v₀ x) : Parent Z (X.forget v₀) x := by
  rcases p with rfl | ⟨i,a,rfl⟩
  · exact .inl (X.key x)
  exact .inr ⟨i,a,X.aux x i⟩

theorem edge (p : Edge Y v₀ v₁) : Edge Z (X.forget v₀) (X.forget v₁) := by
  obtain ⟨lt,x,pr,lo⟩ := p
  refine ⟨by rw [X.level,X.level]; exact lt,x,X.parent pr,?_⟩
  rcases lo with ⟨y,e,rfl⟩ | ⟨i,a,rfl⟩
  · exact .inl ⟨y,e,X.key y⟩
  exact .inr ⟨i,a,X.aux x i⟩

theorem path (p : Path Y v₀ v₁) : Path Z (X.forget v₀) (X.forget v₁) := by
  induction p with
  | one e => exact .one (X.edge e)
  | step _ e ih => exact .step ih (X.edge e)

theorem indexed (A) : Indexed Y (X.Back A) := fun _ h => h.2

theorem closed (h : Closed Z A) : Closed Y (X.Back A) :=
  fun a p => ⟨h a.1 (X.path p),TwoLeaves.first p⟩

theorem maximal (h : Maximal Z A (X.forget v₀)) (p : Parent Y v₀ x) :
    Maximal Y (X.Back A) v₀ :=
  ⟨⟨h.1,_,p⟩,fun _ a path => h.2 _ a.1 (X.path path)⟩

theorem key_back (x) : X.Back A (Y.key x) ↔ A (Z.key x) := by
  unfold Back
  rw [X.key]
  exact ⟨fun a => a.1,fun a => ⟨a,x,.inl rfl⟩⟩

theorem aux_back (e : AuxAt O x i) : X.Back A (Y.aux x i) ↔ A (Z.aux x i) := by
  unfold Back
  rw [X.aux]
  exact ⟨fun a => a.1,fun a => ⟨a,x,.inr ⟨_,e,rfl⟩⟩⟩

end Refinement

end

section
variable {X : Refinement Z Y F R} {v₀ v₁ : Fin Q}
open ExtraCalls (Selection either both)

/-! ## Lifting the old key selection without activating any new maximum -/

namespace Refinement
variable (X)

def Lift (B : Fin q → Prop) (v : Fin Q) := Simple Y v ∧ B (X.forget v)

theorem lift_key (x) : X.Lift A (Y.key x) ↔ A (Z.key x) := by
  unfold Lift
  rw [X.key]
  exact ⟨fun h => h.2,fun a => ⟨⟨x,rfl⟩,a⟩⟩

theorem selection (h : Selection Z A A₀) : Selection Y (X.Back A) (X.Lift A₀) := by
  refine ⟨fun v => both (either (fun i => Decidable.em (v = Y.key i)))
    (h.cases (X.forget v)),fun _ p => p.1,?_⟩
  rintro v ⟨⟨x,e⟩,m⟩
  exact X.maximal (h.maximal _ m) (.inl e)

end Refinement

def Top (Z : Keys O q) (A : Fin q → Prop) (v) := Simple Z v ∧ Maximal Z A v

theorem top (closed : Closed Z A) (idx : Indexed Z A)
    (ac : ∀ i, A i ∨ ¬A i) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y) :
    Selection Z A (Top Z A) := by
  have front := TwoLeaves.frontier closed idx ac pr
  refine ⟨?_,fun _ p => p.1,fun _ p => p.2⟩
  intro v
  apply both (either (fun i => Decidable.em (v = Z.key i)))
  rcases ac v with a | no
  · rcases front.compare _ a with m | ⟨w,h,p⟩
    · exact .inl m
    exact .inr (fun m => m.2 w h p)
  exact .inr (fun m => no m.1)

end

section
variable {X : Refinement Z Y F R} {v₀ v₁ : Fin Q}
open ExtraCalls (Selection Variant diff)
open SWP.WordMerge (copies)
variable {U : Dictionary 2 b} {P V : PositiveWord b} {req : Fin N → ∀ x, Fin (O x).m} {g : Fin n}

/-! ## Returning to the old family with one positive reference for every request -/

structure Response (Z : Keys O q) (A B : Fin q → Prop)
    (want : ∀ x, Fin (O x).m) (g : Fin n) : Prop where
  selected : ∀ x, B (Z.key x) → (O x).ψ g = want x
  rest : ∀ x, A (Z.key x) → ¬B (Z.key x) → (O x).ψ g = (O x).A.one
  auxiliary : ∀ x i, AuxAt O x i → A (Z.aux x i) →
    OrbitTests.Auxiliary (O x).A (O x).ψ steps i g

def Serve (S : Fin b → Fin n) (U : Dictionary 2 b)
    (Z : Keys O q) (A B : Fin q → Prop) (req : Fin N → ∀ x, Fin (O x).m)
    (V : PositiveWord b) :=
  ∀ i, ∃ P, Variant U P V ∧ Response Z A B (req i) (diff G S P V)

abbrev Solution (S : Fin b → Fin n) (U : Dictionary 2 b)
    (Z : Keys O q) (A : Fin q → Prop) (req : Fin N → ∀ x, Fin (O x).m) (V : PositiveWord b) :=
  Serve S U Z A (Top Z A) req V

def Restrict (S : Fin b → Fin n) (U : Dictionary 2 b)
    (Z : Keys O q) (A : Fin q → Prop) (req : Fin N → ∀ x, Fin (O x).m)
    (V : PositiveWord b) (K : Nat) :=
  ∀ B, Selection Z A B → ∃ m, m ≤ K ∧ Serve S U Z A B req (copies V m)

theorem Response.forget {want : ∀ x, Fin (O x).m}
    (h : Response Y (X.Back A) (X.Lift A₀) want g) : Response Z A A₀ want g :=
  ⟨fun x m => h.selected _ ((X.lift_key x).mpr m),
    fun x a no => h.rest _ ((X.key_back x).mpr a) (fun m => no ((X.lift_key _).mp m)),
    fun x i p a => h.auxiliary x i p ((X.aux_back p).mpr a)⟩

theorem forget (X : Refinement Z Y F R) (closed : Closed Z A) (idx : Indexed Z A)
    (ac : ∀ i, A i ∨ ¬A i) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (keyControl : Solution S U Y (X.Back A) req V → Restrict S U Y (X.Back A) req V K)
    (sol : Solution S U Y (X.Back A) req V) :
    ∃ W : PositiveWord b, W.length ≤ K*V.length ∧ Solution S U Z A req W := by
  obtain ⟨m,le,p⟩ := keyControl sol _ (X.selection (top closed idx ac pr))
  refine ⟨copies V m,by rw [WordMerge.copies_length]; exact Nat.mul_le_mul_right _ le,?_⟩
  intro i
  obtain ⟨P,v,w⟩ := p i
  exact ⟨P,v,w.forget⟩

end

section
variable {X : Refinement Z Y F R} {v₀ v₁ : Fin Q}
variable {pt : ∀ x, RecordRead.Point (O x) K} {gen : EdgeRead.Generated G S}
open RecordRead (Third)

/-! ## The fixed final errors give divisibility along actual prerequisites -/

theorem returned (gen : EdgeRead.Generated G S) (point : RecordRead.Point (O x) K)
    (w : PositiveWord b) (u) :
    gp (O x).P (((point.model gen).word w)) u =
      (O x).θ (gp G (evalPositive G S w) u) := by
  change gp (O x).P (evalPositive (O x).P (fun i => (O x).θ (S i)) w) u = _
  rw [point.positive gen]
  exact (ThirdBound.map_gp (CosetWords.whole_subgroup _)
    (show Section.Hom G CosetWords.Whole (O x).P (O x).θ from fun a b _ _ =>
      (O x).node.point.map_mul a b) (show CosetWords.Whole (evalPositive G S w) from trivial) _).symm

def Final (gen : EdgeRead.Generated G S) (pt : ∀ x, RecordRead.Point (O x) K)
    (I : Dictionary b b) (F : Fin r → Nat) :=
  ∀ x, Third ((pt x).model gen) I (F x)

theorem Final.odd (p : Final gen pt I F) (x) : ¬2 ∣ F x := by
  apply TwoLeaves.odd_lcm (p x)
  rintro _ ⟨i,_,ord⟩
  exact TwoLeaves.odd_order ord

theorem Final.below (p : Final gen pt I F) (sch : Projective.Schreier)
    (pr : Prior O x y) : F x ∣ F y := by
  apply (RecordRead.residual (p x) _).mp
  intro i
  have h := (RecordRead.residual (p y) _).mpr (Nat.dvd_refl _) i
  change gp (O y).P (((pt y).model gen).word (Loops.err I i)) _ = (O y).P.one at h
  change gp (O x).P (((pt x).model gen).word (Loops.err I i)) _ = (O x).P.one
  rw [returned gen (pt y)] at h
  rw [returned gen (pt x)]
  obtain ⟨_,_,prior,att⟩ := pr
  apply (O x).node.point_kernel
  exact att.kill (O y).node.point ((OrbitPull.strict_iff (O y).node sch).mp prior).2.2 h

/-! ## Third-tag readings and divisibility on the closed refined family -/

def Recorded (Z : Keys O q) (F : Fin r → Nat) (A : Fin q → Prop) (tag : Fin q → Nat) :=
  ∀ u, A u → ∀ x, Parent Z u x → tag u = F x

def Refinement.color (X : Refinement Z Y F R) (v) := (X.slot v).val+1

theorem Refinement.recorded (X : Refinement Z Y F R)
    (pos : ∀ x, 0 < F x) (cap : ∀ u, A u → ∀ x, Parent Z u x → F x ≤ R) :
    Recorded Y F (X.Back A) X.color :=
  fun v a x p => X.read v x p (pos x) (cap _ a.1 _ (X.parent p))

theorem Refinement.admissible (X : Refinement Z Y F R)
    (read : Recorded Y F (X.Back A) X.color) (odd : ∀ x, ¬2 ∣ F x) :
    ∀ v, X.Back A v → Admissible R (X.color v) := by
  intro v h
  obtain ⟨x,p⟩ := h.2
  refine ⟨Nat.succ_pos _,(X.slot v).isLt,?_⟩
  rw [read v h x p]
  exact odd x

def Down (Z : Keys O q) (A : Fin q → Prop) (tag : Fin q → Nat) :=
  ∀ u v, A v → Path Z u v → tag u ∣ tag v

theorem edge (closed : Closed Z A) (read : Recorded Z F A tag)
    (sch : Projective.Schreier) (final : Final gen pt I F)
    (h : A u₁) (e : Edge Z u₀ u₁) : tag u₀ ∣ tag u₁ := by
  have below := closed h (.one e)
  obtain ⟨_,x,up,lo⟩ := e
  rw [read _ h _ up]
  rcases lo with ⟨y,p,rfl⟩ | ⟨i,a,rfl⟩
  · rw [read _ below y (.inl rfl)]
    exact final.below sch p
  rw [read _ below x (.inr ⟨_,a,rfl⟩)]

theorem down (closed : Closed Z A) (read : Recorded Z F A tag)
    (sch : Projective.Schreier) (final : Final gen pt I F) : Down Z A tag := by
  intro u v h path
  induction path with
  | one e => exact edge closed read sch final h e
  | step _ e ih => exact Nat.dvd_trans (ih (closed h (.one e))) (edge closed read sch final h e)

end

/-! ## Ordinary calls for the third tag within the closed family -/

def Inside (A B : Fin q → Prop) := ∀ u, A u → B u

theorem nextInside (c : Closed Z A) (a : Inside A₀ A)
    (p : Next Z tag A₀ test side A₁) : Inside A₁ A := by
  intro u h
  rcases p _ h with ⟨b,_⟩ | ⟨_,b,path⟩
  · exact a _ b
  exact c (a _ b) path

theorem inside (c : Closed Z A) (a : Inside A₀ A)
    (p : Visit Z tag tr A₀ A₁ M) : Inside A₁ A := by
  induction p with
  | leaf => exact a
  | left m _ ih => exact ih (nextInside c a m)
  | right m _ ih => exact ih (nextInside c a m)

theorem parent (c : Closed Z A) (w : Down Z A tag)
    (pos : ∀ u, A u → 0 < tag u) (a₀ : Inside A₀ A)
    (p : Next Z tag A₀ test side A₁) (h : A₁ u₀) :
    ∃ v, A₀ v ∧ ∀ e, Z.level v ≤ e →
      ∃ f, Z.level u₀ ≤ f ∧ Periods.Step test side (tag v,e) (tag u₀,f) := by
  rcases p _ h with ⟨a,e⟩ | ⟨v,a,path⟩
  · exact ⟨_,a,fun _ le => ⟨_,le,.inl ⟨rfl,e⟩⟩⟩
  refine ⟨v,a,?_⟩
  intro e le
  have lt := Nat.lt_of_lt_of_le path.lt le
  cases e with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ e =>
    exact ⟨e,Nat.le_of_lt_succ lt,.inr ⟨rfl,pos _ (c (a₀ _ a) path),w _ _ (a₀ _ a) path⟩⟩

theorem trace (c : Closed Z A) (w : Down Z A tag)
    (pos : ∀ u, A u → 0 < tag u) (a₀ : Inside A₀ A)
    (p : Visit Z tag tr A₀ A₁ M) (h : A₁ u₀) :
    ∃ v, A₀ v ∧ ∀ e, Z.level v ≤ e →
      ∃ f, Z.level u₀ ≤ f ∧ EndsAt tr (tag v,e) (tag u₀,f) M := by
  induction p with
  | leaf => exact ⟨_,h,fun _ le => ⟨_,le,.here⟩⟩
  | left m _ ih =>
    obtain ⟨u,child,run⟩ := ih (nextInside c a₀ m) h
    obtain ⟨v,parent,step⟩ := parent c w pos a₀ m child
    refine ⟨v,parent,?_⟩
    intro e le
    obtain ⟨f,lf,r⟩ := step e le
    obtain ⟨g,lg,p⟩ := run f lf
    exact ⟨g,lg,.left r p⟩
  | right m _ ih =>
    obtain ⟨u,child,run⟩ := ih (nextInside c a₀ m) h
    obtain ⟨v,parent,step⟩ := parent c w pos a₀ m child
    refine ⟨v,parent,?_⟩
    intro e le
    obtain ⟨f,lf,r⟩ := step e le
    obtain ⟨g,lg,p⟩ := run f lf
    exact ⟨g,lg,.right r p⟩

theorem leaf (c : Closed Z A) (w : Down Z A tag) (idx : Indexed Z A)
    (valid : ∀ u, A u → Admissible R (tag u))
    (tree : PeriodTree R steps.length tr) (p : Visit Z tag tr A A₁ d) :
    ∃ M, OddPart d M ∧ TwoLeaves.Multiple tag A₁ R M := by
  have bound := p.bound tree.1
  obtain ⟨M,h⟩ := TwoLeaves.extract bound.1
  refine ⟨M,h,⟨h.pos,Nat.le_trans (h.bound bound.1) bound.2,h.odd⟩,?_⟩
  intro u a
  apply h.retain (valid _ (inside c (fun _ h => h) p _ a)).2.2
  obtain ⟨v,b,run⟩ := trace c w (fun _ hu => (valid _ hu).1) (fun _ h => h) p a
  obtain ⟨f,_,path⟩ := run _ (idx.level _ b)
  exact tree.2 _ (valid _ b) _ _ path

section
open Valuation (vp vp_exact vp_size pow_divides)
open Periods (dvd_mul_left)
variable {x₀ : Fin n} {act : Support.Action G d} {pt : ∀ x, RecordRead.Point (O x) K}
  {gen : EdgeRead.Generated G S}

/-! ## The common exponent with the exact dyadic factor -/

/-- (2^s) is the largest power of two allowed by the point degree bound. -/
structure Floor (K s : Nat) : Prop where
  fits : 2^s ≤ K^2
  top : ∀ j, 2^j ≤ K^2 → j ≤ s

theorem floor (pos : 0 < K) : ∃ s, Floor K s := by
  obtain ⟨m,h,min⟩ := Affine.least (fun j => K^2 < 2^j) (i:=K^2) Nat.lt_two_pow_self
  cases m with
  | zero => exact (Nat.not_lt_of_ge (Nat.pow_pos pos) h).elim
  | succ s =>
    refine ⟨s,Nat.le_of_not_lt (fun bad => (Nat.lt_irrefl s) (min s bad)),?_⟩
    intro j p
    exact Nat.le_of_not_lt (fun bad => (Nat.not_lt_of_ge p)
      (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) bad)))

theorem Floor.cycle (a : Floor K s) (pos : 0 < e) (dv : j ∣ e) (fit : j ≤ K^2)
    (eq : e = 2^(vp 2 e)*u) (mult : u ∣ M) : j ∣ 2^s*M := by
  have pj := Periods.dvd_positive pos dv
  obtain ⟨v,f,_⟩ := vp_exact (by decide : 1 < 2) pj
  have le := a.top _ (Nat.le_trans (vp_size (by decide : 1 < 2) pj) fit)
  have odd := Nat.dvd_trans (Segment.odd_factor pos dv eq f) mult
  have two := dvd_mul_left (pow_divides 2 le) v
  rw [Nat.mul_comm v (2^_),← f,Nat.mul_comm v] at two
  exact Nat.dvd_trans two (dvd_mul_left odd _)

theorem Floor.kill (a : Floor K s) (point : OrderAttr.Point act K)
    (ord : Order G x₀ u) (dv : u ∣ M) : gp G x₀ (2^s*M) = G.one := by
  obtain ⟨e,p,h,_,eq⟩ := ord
  apply point.faithful _ trivial
  intro i
  obtain ⟨r,c⟩ := Clique.period act x₀ i
  have div := Successive.cycle_dvd c (e:=e) (by rw [h,act.one])
  have fit := Nat.le_trans (Nat.le_of_lt_succ r.isLt) point.few
  exact Segment.repeat_fix (A:=act) (g:=x₀) c.close (a.cycle p div fit eq dv)

theorem Final.point (p : Final gen pt I F) (a : Floor K s) (dv : F x ∣ M) :
    FinalUpdate.Point (2^s*M) S I (O x).node := by
  intro i
  obtain ⟨u,ord⟩ := Earlier.order (O x).P (((pt x).model gen).word (Loops.err I i))
  have sub := (p x).multiple u ⟨i,Catalog.point i,ord⟩
  have e := a.kill (pt x).small ord (Nat.dvd_trans sub dv)
  change gp (O x).P (evalPositive (O x).P (fun i => (O x).θ (S i)) _) _ = _ at e
  rw [(pt x).positive gen] at e
  exact e

end

end SWP.LastTree
