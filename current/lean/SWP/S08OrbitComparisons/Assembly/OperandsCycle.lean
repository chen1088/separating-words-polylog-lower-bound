import SWP.S08OrbitComparisons.Assembly.AuxiliarySums

/-! # Conjugating an actual single-coordinate element in an orbit action -/

namespace SWP.Operands
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step Model)
open SWP.Earlier (Orbit Prior)
open SWP.ReadingShift (singleton)
open SWP.Prepare (Presents)
open SWP.ClassicalData (Invariant)
open SWP.Affine (gp gp_add gp_mul)
open SWP.SimpleQuotients (Epi)
variable {a b d e f h i j k l m n p q r t u v w M : Nat} {G : FinGroup n} {T : FinGroup m}
  {x y g z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {o : Orbit G steps}
  {S : Fin b → Fin n} {U : Fin o.node.b} {D : Fin a → Fin o.node.d} {lab : Nat → Model → Nat}
  {X Y : Fin o.m} {Z : Fin o.node.d}

def Entry (o : Orbit G steps) (u : Fin o.node.b) (z : Fin o.node.d) (x : Fin o.m) :=
  Presents o (ReadingShift.singleton o.node.T u z) x

theorem Entry.unique (p : Entry o U Z X) (q : Entry o U Z Y) : X = Y :=
  (Prepare.Presents.equivalent p q).mpr (fun _ => rfl)

theorem Entry.unit (p : Entry o U Z X) : X = o.A.one ↔ Z = o.node.T.one := by
  have a := Prepare.Presents.trivial p
  constructor
  · intro e
    have t := a.mp e U
    rw [ReadingShift.singleton,ite_eq_left rfl] at t
    exact t
  intro e
  apply a.mpr
  intro i
  unfold ReadingShift.singleton
  split
  · exact e
  rfl

theorem Entry.transport (p : Entry o U Z X) (g : Fin n) :
    Entry o (o.node.F.act g U) (o.node.σ g U Z) (conjugate o.A (o.ψ g) X) := by
  obtain ⟨x,hx,rfl,val⟩ := p
  refine ⟨conjugate G g x,(o.node.coord.conj g).into _ hx,o.node.action.conj _ _,?_⟩
  intro i
  let j := o.node.F.act (G.inv g) i
  have eq : o.node.F.act g j = i := o.node.F.redo _ _
  have law := o.node.law g j x hx
  rw [eq,val] at law
  rw [← law]
  by_cases e : j = U
  · rw [← eq,e,ReadingShift.singleton,ReadingShift.singleton,ite_eq_left rfl,ite_eq_left rfl]
  have ne : i ≠ o.node.F.act g U := fun h => e (o.node.F.inj _ _ _ (eq.trans h))
  have auto := o.node.wreath.auto g j
  have ep : Epi o.node.T o.node.T (o.node.σ g j) := ⟨auto.mul,auto.onto⟩
  rw [ReadingShift.singleton,ReadingShift.singleton,ite_eq_right e,ite_eq_right ne,ep.one]

theorem Entry.orbit {ξ : Fin a} (p : Entry o U (D ξ) X) (inv : Invariant o.node.T D) (g) :
    ∃ u i, Entry o u (D i) (conjugate o.A g X) := by
  obtain ⟨y,rfl⟩ := o.node.action.onto g
  obtain ⟨i,eq⟩ := inv _ (o.node.wreath.auto y U) ξ
  exact ⟨_,i,eq.symm ▸ p.transport y⟩

/-! ## Cycle length of a singleton under the reference -/

def Fixes (G : FinGroup n) (g x : Fin n) (i : Nat) :=
  conjugate G (gp G g i) x = x

instance : Decidable (Fixes G g x i) := inferInstanceAs
  (Decidable (conjugate G (gp G g i) x = x))

theorem Fixes.inv (h : Fixes G g x i) : Fixes G g (G.inv x) i :=
  (conjugate_inverse G _ x).trans (congrArg _ h)

theorem Fixes.mul (h : Fixes G g x i) (k) : Fixes G g x (i*k) := by
  induction k with
  | zero => exact conjugate_one _ _
  | succ k ih =>
    unfold Fixes at *
    rw [Nat.mul_succ,gp_add,conjugate_mul,h,ih]

theorem Fixes.power (h : Fixes G g x i) (k) : Fixes G (gp G g k) x i := by
  unfold Fixes
  rw [← gp_mul,Nat.mul_comm k]
  exact h.mul k

theorem Fixes.mod (h : Fixes G g x i) (a b) :
    Fixes G g x (i*a+b) ↔ Fixes G g x b := by
  unfold Fixes
  rw [Nat.add_comm,gp_add,conjugate_mul,show conjugate G (gp G g (i*a)) x = x from h.mul a]

theorem path (G : FinGroup n) (g x i) :
    Readings.path (conjugate G g) x i = conjugate G (gp G g i) x := by
  induction i with
  | zero => exact (conjugate_one _ _).symm
  | succ i ih =>
    rw [Readings.path,ih,Nat.add_comm i 1,gp_add,Affine.gp_one,conjugate_mul]

theorem single {ξ : Fin a} (p : Entry o U (D ξ) X)
    (inv : Invariant o.node.T D) (g) :
    ∃ i, 0 < i ∧ i ≤ o.node.b*a ∧ Fixes o.A g X i ∧
      ∀ j, Fixes o.A g X j → i ∣ j := by
  have inj (x y) (e : conjugate o.A g x = conjugate o.A g y) : x = y := by
    have w := congrArg (conjugate o.A (o.A.inv g)) e
    rw [← conjugate_mul,← conjugate_mul,o.A.inv_mul,conjugate_one,conjugate_one] at w
    exact w
  obtain ⟨i,pos,_,ret,distinct⟩ := Readings.cycle inj X
  rw [path] at ret
  have h : Fixes o.A g X i := ret
  have value (j : Fin i) :
      ∃ u z, Entry o u (D z) (Readings.path (conjugate o.A g) X j.val) := by
    rw [path]
    exact p.orbit inv _
  obtain ⟨row,rows⟩ := CosetWords.finite_selection
    (fun j : Fin i => fun u => ∃ z, Entry o u (D z) (Readings.path (conjugate o.A g) X j.val))
    value
  obtain ⟨idx,good⟩ := CosetWords.finite_selection _ rows
  refine ⟨i,pos,SimultaneousLinear.count (fun j => Extract.pack (row j) (idx j)) ?_,h,?_⟩
  · intro j k e
    obtain ⟨eq,eq'⟩ := Extract.unpack e
    apply distinct
    have a := good j
    rw [eq,eq'] at a
    exact a.unique (good k)
  intro j e
  obtain ⟨k,l,rfl,lt⟩ := Affine.remainder pos j
  have same := (h.mod k l).mp e
  have zero : (⟨l,lt⟩ : Fin i) = ⟨0,pos⟩ := distinct _ _ ((path _ _ _ _).trans same)
  exact ⟨k,by rw [show l = 0 from congrArg Fin.val zero,Nat.add_zero]⟩

/-! ## The least common return with the polynomial cutoff -/

structure Joint (G : FinGroup n) (g x y : Fin n) (e : Nat) : Prop where
  pos : 1 ≤ e
  left : Fixes G g x e
  right : Fixes G g y e
  least : ∀ i, 1 ≤ i → Fixes G g x i → Fixes G g y i → e ≤ i

theorem Joint.unique (p : Joint G g x y e) (q : Joint G g x y i) : e = i :=
  Nat.le_antisymm (p.least _ q.pos q.left q.right) (q.least _ p.pos p.left p.right)

theorem Joint.four (p : Joint G g x y e) (m t) :
    Fixes G (gp G g m) x (e*t) ∧ Fixes G (gp G g m) y (e*t) ∧
    Fixes G (gp G g m) (G.inv x) (e*t) ∧ Fixes G (gp G g m) (G.inv y) (e*t) :=
  ⟨(p.left.power m).mul t,(p.right.power m).mul t,
    ((p.left.power m).mul t).inv,((p.right.power m).mul t).inv⟩

theorem joint {ξ η : Fin a} (p : Entry o U (D ξ) X) (q : Entry o U (D η) Y)
    (inv : Invariant o.node.T D) (g) :
    ∃ e, Joint o.A g X Y e ∧ e ≤ (o.node.b*a)^2 := by
  obtain ⟨i,pi,li,hx,_⟩ := single p inv g
  obtain ⟨j,pj,lj,hy,_⟩ := single q inv g
  have a : Fixes o.A g Y (i*j) := by rw [Nat.mul_comm]; exact hy.mul _
  obtain ⟨e,⟨pos,left,right⟩,least⟩ := Affine.least
    (fun e => 0 < e ∧ Fixes o.A g X e ∧ Fixes o.A g Y e)
    (show 0 < i*j ∧ _ from ⟨Nat.mul_pos pi pj,hx.mul j,a⟩)
  refine ⟨e,⟨pos,left,right,fun t l u v => least t ⟨l,u,v⟩⟩,?_⟩
  rw [Nat.pow_two]
  exact Nat.le_trans (least _ ⟨Nat.mul_pos pi pj,hx.mul j,a⟩) (Nat.mul_le_mul li lj)

section
open SWP.ExtraCalls (Keys AuxAt Path Selection)
open SWP.LastTree (Family Top Response)
open SWP.TwoLeaves (Rest)
open SWP.OrbitTests (Domain)
variable {J : Keys O q} {A : Fin q → Prop} {κ κ₁ : Fin q} {u₀ v₀ : Fin r} {want : ∀ u, Fin (O u).m}

/-! ## A reduced response reaches the domain of each removed test -/

theorem selection (fam : Family J A) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y) :
    Selection J (Rest J A) (Top J A) :=
  ⟨(LastTree.top fam.closed fam.idx fam.cases pr).cases,
    fun _ h => h.1,fun _ h => (TwoLeaves.stays h.2 h.1).2⟩

theorem retained (fam : Family J A) (h : A κ₁) (p : Path J κ κ₁) :
    Rest J A κ ∧ ¬Top J A κ :=
  ⟨⟨fam.closed h p,TwoLeaves.below h p⟩,fun m => m.2.2 _ h p⟩

theorem earlier_aux (a : AuxAt O u₀ i) (l : j < i)
    (e : OrbitBudget.entry steps j = some .derived) :
    Path J (J.aux u₀ j) (J.aux u₀ i) := by
  have b : AuxAt O u₀ j := ⟨Nat.lt_trans l a.1,e⟩
  exact .one ⟨by rw [J.atAux _ _ b,J.atAux _ _ a];exact l,
    u₀,.inr ⟨i,a,rfl⟩,.inr ⟨j,b,rfl⟩⟩

theorem earlier_key (a : AuxAt O u₀ i) (l : (O v₀).level < i) (p : Prior O v₀ u₀) :
    Path J (J.key v₀) (J.aux u₀ i) :=
  .one ⟨by rw [J.atKey,J.atAux _ _ a];exact l,u₀,.inr ⟨i,a,rfl⟩,.inl ⟨v₀,p,rfl⟩⟩

theorem before (cat : Earlier.Catalogue O) (fam : Family J A)
    (resp : Response J (Rest J A) (Top J A) want g)
    (a : AuxAt O u₀ i) (h : A (J.aux u₀ i)) :
    OrbitTests.Before G (O u₀).A (O u₀).ψ steps i g := by
  constructor
  · intro j lt e
    exact resp.auxiliary _ _ ⟨Nat.lt_trans lt a.1,e⟩ (retained fam h (earlier_aux a lt e)).1
  intro j lt ms eq M mem f onto y hy
  have on := (OrbitPull.maps (O u₀).node.action steps j).pull onto
  obtain ⟨v,lev,att⟩ := cat j M _ ⟨ms,eq,mem⟩ on
  have pr : Prior O v u₀ := by
    unfold Prior
    rw [lev]
    exact ⟨M,_,.first (Nat.lt_trans lt a.1) ⟨ms,eq,mem⟩ ⟨f,onto,fun _ _ => rfl⟩,att⟩
  have p := retained fam h (earlier_key a (by rw [lev];exact lt) pr)
  exact att.fixed (resp.rest _ p.1 p.2) on y hy

theorem domain (cat : Earlier.Catalogue O) (fam : Family J A)
    (resp : Response J (Rest J A) (Top J A) want g)
    (a : AuxAt O u₀ i) (h : A (J.aux u₀ i)) :
    Domain (O u₀).A (O u₀).ψ steps i g :=
  OrbitTests.descent (O u₀).node.action
    (Nat.le_trans (Nat.le_of_lt a.1) (O u₀).upto) (before cat fam resp a h)

end

section
open SWP.ExtraCalls (Keys AuxAt Path Selection)
open SWP.LastTree (Family Top Response)
open SWP.TwoLeaves (Rest)
open SWP.OrbitTests (Domain)
variable {J : Keys O q} {A : Fin q → Prop} {κ κ₁ : Fin q} {u₀ v₀ : Fin r} {want : ∀ u, Fin (O u).m}
open SWP.ControlGate (Place)
variable {Y₀ : Fin a → Fin m} {place : Place O T} {ξ η : Fin a} {y₀ z₀ : Fin m}

/-! ## Transport of the probe list through a model isomorphism -/

theorem invariant {π : Fin m → Fin n} (w : Readout.Iso T G π) (inv : Invariant T Y₀) :
    Invariant G (fun i => π (Y₀ i)) := by
  intro θ act i
  obtain ⟨f,h⟩ := CosetWords.finite_selection (fun x y => π y = θ (π x)) (fun x => w.1.onto _)
  have auto : Outer.Auto T f := by
    refine ⟨?_,fun x y e => w.2 _ _ (act.inj _ _ ?_),?_⟩
    · intro x y
      apply w.2
      rw [h,w.1.map_mul,act.mul,w.1.map_mul,h,h]
    · rw [← h,← h,e]
    intro z
    obtain ⟨v,b⟩ := act.onto (π z)
    obtain ⟨x,rfl⟩ := w.1.onto v
    exact ⟨x,w.2 _ _ ((h _).trans b)⟩
  obtain ⟨j,e⟩ := inv _ auto i
  exact ⟨j,(congrArg _ e).trans (h _)⟩

theorem place_bound (p : Place O T) (inv : Invariant T Y₀) (ξ η : Fin a)
    (row : (O u₀).node.b ≤ k^2) (big : 2 ≤ k) (g) :
    ∃ e, Joint (O u₀).A g (p.put u₀ (Y₀ ξ)) (p.put u₀ (Y₀ η)) e ∧ e ≤ (k^2*a)^2 := by
  rcases p.point u₀ with blank | ⟨π,iso,u,w⟩
  · rw [blank _ trivial,blank _ trivial]
    have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
    exact ⟨1,⟨Nat.le_refl _,conjugate_identity _ _,conjugate_identity _ _,fun _ l _ _ => l⟩,
      Nat.pow_pos (Nat.mul_pos (Nat.pow_pos pos) (Nat.zero_lt_of_lt ξ.isLt))⟩
  obtain ⟨e,h,le⟩ := joint (o:=O u₀) (U:=u) (ξ:=ξ) (η:=η)
    (D:=fun i => π (Y₀ i)) (w (Y₀ ξ) trivial) (w (Y₀ η) trivial) (invariant iso inv) g
  exact ⟨e,h,Nat.le_trans le (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ row) _)⟩

theorem finite {S : Fin 2 → Fin n} (h : Reduce.Separating G S k)
    (cat : Catalogue.Ready lab O) (big : 2 ≤ k)
    (p : Place O T) (inv : Invariant T Y₀) (ξ η : Fin a) (g) :
    ∃ e : Fin r → Nat, ∀ x, Joint (O x).A ((O x).ψ g) (p.put x (Y₀ ξ)) (p.put x (Y₀ η)) (e x) ∧
      e x ≤ (k^2*a)^2 :=
  CosetWords.finite_selection _ (fun x => place_bound p inv ξ η (OrbitPoint.count h (cat.valid x))
    big ((O x).ψ g))

/-! ## Detecting the return by a reading at the original point -/

theorem Entry.read (p : Entry o U Z X) (g : Fin o.m)
    {v : Prepare.Tuple o} (q : Presents o v (conjugate o.A g X)) :
    conjugate o.A g X = X ↔ v U = Z := by
  constructor
  · intro h
    have a := (q.equivalent p).mp h U
    rw [ReadingShift.singleton,ite_eq_left rfl] at a
    exact a
  intro a
  by_cases h : Z = o.node.T.one
  · rw [p.unit.mpr h,conjugate_identity]
  obtain ⟨t,rfl⟩ := o.node.action.onto g
  have z := p.transport t
  have eq := (q.equivalent z).mp rfl U
  rw [a,ReadingShift.singleton] at eq
  by_cases e : U = o.node.F.act t U
  · rw [ite_eq_left e] at eq
    rw [← e,← eq] at z
    exact z.unique p
  rw [ite_eq_right e] at eq
  exact (h eq).elim

/-- A value read at the original point in the chosen model. The inactive
case returns its input, agreeing with the trivial change at every time. -/
def Reading (T : FinGroup m) (o : Orbit G steps) (f : Fin m → Fin o.m)
    (g : Fin o.m) (z y : Fin m) :=
  (f z = o.A.one ∧ y = z) ∨
    ∃ π, Readout.Iso T o.node.T π ∧ ∃ u, Entry o u (π z) (f z) ∧
      ∃ v, Presents o v (conjugate o.A g (f z)) ∧ v u = π y

theorem Reading.iff {f : Fin m → Fin o.m} {g : Fin o.m} (p : Reading T o f g z₀ y₀) :
    conjugate o.A g (f z₀) = f z₀ ↔ y₀ = z₀ := by
  rcases p with ⟨e,h⟩|⟨π,iso,u,p,v,w,a⟩
  · exact ⟨fun _ => h,fun _ => by rw [e,conjugate_identity]⟩
  exact ⟨fun b => iso.2 _ _ (a.symm.trans ((p.read g w).mp b)),
    fun e => (p.read g w).mpr (a.trans (congrArg π e))⟩

end

section
open SWP.ExtraCalls (Keys AuxAt Path Selection)
open SWP.LastTree (Family Top Response)
open SWP.TwoLeaves (Rest)
open SWP.OrbitTests (Domain)
variable {J : Keys O q} {A : Fin q → Prop} {κ κ₁ : Fin q} {u₀ v₀ : Fin r} {want : ∀ u, Fin (O u).m}
open SWP.ControlGate (Place)
variable {Y₀ : Fin a → Fin m} {place : Place O T} {ξ η : Fin a} {y₀ z₀ : Fin m}
open SWP.CosetReader (Wire)
open SWP.DyadicCalendar (ceilLog)
variable {ι : Type} {I : Fin r → ι → Bool} {slots : Nat}

/-! ## Balanced tests for the least of all trial return times -/

def Trial (p : Place O T) (g : Fin n) (z : Fin m) (e : Nat) (x : Fin r) :=
  Fixes (O x).A ((O x).ψ g) (p.put x z) e

def Success (p : Place O T) (g : Fin n) (z w : Fin m) (e : Nat) (x : Fin r) :=
  Joint (O x).A ((O x).ψ g) (p.put x z) (p.put x w) e

def Returns (p : Place O T) (g : Fin n) (z : Fin m) (slots : Nat)
    (I : Fin r → ι → Bool) (h : Nat) :=
  ∀ j : Fin slots, Wire I h (Trial p g z (j.val+1))

theorem success_iff {j : Fin slots} (p : Place O T) (g z w x) :
    Success p g z w (j.val+1) x ↔
      (Trial p g z (j.val+1) x ∧ Trial p g w (j.val+1) x) ∧
      ∀ i : Fin slots, i.val < j.val →
        ¬ (Trial p g z (i.val+1) x ∧ Trial p g w (i.val+1) x) := by
  constructor
  · intro q
    exact ⟨⟨q.left,q.right⟩,fun i l u =>
      Nat.not_le_of_gt (Nat.succ_lt_succ l) (q.least _ (Nat.succ_pos _) u.1 u.2)⟩
  rintro ⟨⟨a,b⟩,no⟩
  refine ⟨Nat.succ_pos _,a,b,?_⟩
  intro t pos h₁ h₂
  cases t with
  | zero => exact False.elim (Nat.not_succ_le_zero _ pos)
  | succ t =>
    apply Nat.succ_le_succ
    exact Nat.le_of_not_gt (fun l => no ⟨t,Nat.lt_trans l j.isLt⟩ l ⟨h₁,h₂⟩)

def checkDepth (h slots : Nat) := h+1+1+ceilLog slots+1

theorem chosen (a : Returns place g z₀ slots I h) (b : Returns place g y₀ slots I h)
    (j : Fin slots) : Wire I (checkDepth h slots) (Success place g z₀ y₀ (j.val+1)) := by
  let F := fun (i : Fin slots) (x : Fin r) =>
    Trial place g z₀ (i.val+1) x ∧ Trial place g y₀ (i.val+1) x
  have bit (i) : Wire I (h+1) (F i) := (a i).both (b i)
  have less (i : Fin slots) : Wire I (h+1+1) (fun x => i.val < j.val → ¬ F i x) := by
    by_cases l : i.val < j.val
    · exact (bit i).neg.congr (fun _ => ⟨fun f _ => f,fun f => f l⟩)
    exact (Wire.constant _ _ True).congr (fun _ => ⟨fun _ a => (l a).elim,fun _ => trivial⟩)
  have no := CosetReader.all (F:=fun i x => i.val < j.val → ¬ F i x)
    (DyadicCalendar.ceilLog_spec slots).1 less
  have le := Nat.le_trans (Nat.le_succ (h+1)) (Nat.le_add_right _ (ceilLog slots))
  exact (((bit j).mono le).both no).congr (fun _ => (success_iff (j:=j) _ _ _ _ _).symm)

end

end SWP.Operands
