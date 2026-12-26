import SWP.S07OrbitRouting.Routing.ExtraCalls
import SWP.S07OrbitRouting.Tags.OrderAttrOdd

/-! # Maximal auxiliary nodes, the remaining frontier and ordinary children -/

namespace SWP.TwoLeaves
open SWP.PositiveWalk SWP.Counting
open SWP.Earlier (Orbit Prior Tags Lcm)
open SWP.ExtraCalls (Keys AuxAt Parent Edge Path Maximal Weights Split Call)
open SWP.Periods (Test Tree PeriodTree Admissible EndsAt)
open SWP.Schedule (Step)
variable {a b c d e f h i j k l m n q r s t u v w B C L M N Q R H : Nat} {G : FinGroup n}
  {S : Fin b → Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {F D E : Fin r → Nat}
  {Z : Keys O q} {attr tag : Fin q → Nat} {x y : Fin r} {A A₀ A₁ A₂ : Fin q → Prop} {u₀ u₁ : Fin q}
  {side : Bool} {test : Test} {tr tr₀ tr₁ : Tree}

def Simple (Z : Keys O q) (u) := ∃ x, u = Z.key x
def Auxiliary (Z : Keys O q) (u) := ∃ x i, AuxAt O x i ∧ u = Z.aux x i
def Removed (Z : Keys O q) (A : Fin q → Prop) (u) := Maximal Z A u ∧ Auxiliary Z u
def Rest (Z : Keys O q) (A : Fin q → Prop) (u) := A u ∧ ¬Removed Z A u
def Active (Z : Keys O q) (A : Fin q → Prop) (u) :=
  Simple Z u ∧ Maximal Z (Rest Z A) u

def Ordinary (Z : Keys O q) (tag : Fin q → Nat) (A : Fin q → Prop)
    (test : Test) (side : Bool) (u) :=
  Rest Z A u ∧ (Active Z A u → test.answer (tag u) = side)

def Closed (Z : Keys O q) (A : Fin q → Prop) :=
  ∀ {u v}, A v → Path Z u v → A u

theorem Simple.disjoint (p : Simple Z u₀) : ¬Auxiliary Z u₀ := by
  obtain ⟨y,rfl⟩ := p
  rintro ⟨x,i,h,e⟩
  exact Z.separate x y i h e.symm

theorem stays (p : Maximal Z A u₀) (simple : Simple Z u₀) : Active Z A u₀ :=
  ⟨simple,⟨p.1,fun m => simple.disjoint m.2⟩,fun _ e => p.2 _ e.1⟩

theorem below (a : A u₁) (e : Path Z u₀ u₁) : ¬Removed Z A u₀ :=
  fun m => m.1.2 _ a e

theorem ordinary_closed (closed : Closed Z A) : Closed Z (Ordinary Z tag A test side) := by
  intro u v h p
  exact ⟨⟨closed h.1.1 p,below h.1.1 p⟩,fun act => (act.2.2 _ h.1 p).elim⟩

theorem shared (closed : Closed Z A) (a : Active Z A u₁) (e : Path Z u₀ u₁) (tag test side) :
    Ordinary Z tag A test side u₀ :=
  ⟨⟨closed a.2.1.1 e,below a.2.1.1 e⟩,fun act => (act.2.2 _ a.2.1 e).elim⟩

structure Frontier (Z : Keys O q) (A : Fin q → Prop) : Prop where
  nodes : ∀ u, A u → ∃ x, Parent Z u x
  compare : ∀ u, A u → Maximal Z A u ∨ ∃ v, A v ∧ Path Z u v

def Next (Z : Keys O q) (tag : Fin q → Nat) (A : Fin q → Prop) (test : Test)
    (side : Bool) (A₁ : Fin q → Prop) :=
  ∀ u, A₁ u → (A u ∧ test.answer (tag u) = side) ∨ ∃ v, A v ∧ Path Z u v

theorem ordinary (f : Frontier Z A) : Next Z tag A test side (Ordinary Z tag A test side) := by
  intro u h
  rcases f.compare u h.1.1 with max | higher
  · obtain ⟨x,p⟩ := f.nodes u h.1.1
    rcases p with e | ⟨i,a,e⟩
    · exact .inl ⟨h.1.1,h.2 (stays max ⟨x,e⟩)⟩
    exact (h.1.2 ⟨max,x,i,a,e⟩).elim
  exact .inr higher

theorem extra {p : Split O q s} (active : ∀ x, p.active x → Active p.Z A (p.Z.key x)) (j) :
    Next p.Z tag A test false (Call p j) := by
  intro u h
  obtain ⟨y,a,r⟩ := h.trace
  exact .inr ⟨_,(active y a).2.1.1,r⟩

section
open ExtraCalls (either both)

/-! ## Constructive frontier decisions on the finite grouped graph -/

theorem choice {P Q : Prop} (p : P ∨ ¬P) (q : Q ∨ ¬Q) : P ∨ Q ∨ ¬(P ∨ Q) := by
  rcases p with p | np
  · exact .inl p
  exact .inr (q.imp id (fun nq h => h.elim np nq))

theorem either_of {P Q : Prop} (p : P ∨ ¬P) (q : Q ∨ ¬Q) : (P ∨ Q) ∨ ¬(P ∨ Q) :=
  (choice p q).elim (fun h => .inl (.inl h)) (fun r => r.imp Or.inr id)

theorem aux_case (O : Fin r → Orbit G steps) (x j) : AuxAt O x j ∨ ¬AuxAt O x j := by
  apply both (Decidable.em _)
  cases e : OrbitBudget.entry steps j with
  | none => exact .inr (fun h => nomatch h)
  | some s =>
    cases s with
    | derived => exact .inl rfl
    | simple ms => exact .inr (fun h => nomatch h)

theorem aux (Z : Keys O q) (u x) :
    (∃ i, AuxAt O x i ∧ u = Z.aux x i) ∨ ¬(∃ i, AuxAt O x i ∧ u = Z.aux x i) := by
  rcases both (aux_case O x (Z.level u)) (Decidable.em (u = Z.aux x (Z.level u))) with h | no
  · exact .inl ⟨_,h⟩
  apply Or.inr
  rintro ⟨i,h,rfl⟩
  apply no
  rw [Z.atAux _ _ h]
  exact ⟨h,rfl⟩

theorem compareEdge (Z : Keys O q) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (u v) : Edge Z u v ∨ ¬Edge Z u v := by
  unfold Edge
  apply both (Decidable.em _)
  apply either
  intro x
  apply both (either_of (Decidable.em _) (aux Z v x))
  exact either_of (either (fun y => both (pr y x) (Decidable.em _))) (aux Z u x)

theorem frontier (closed : Closed Z A) (nodes : ∀ u, A u → ∃ x, Parent Z u x)
    (ac : ∀ u, A u ∨ ¬A u) (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y) :
    Frontier Z A := by
  refine ⟨nodes,?_⟩
  intro u h
  rcases either (fun v => both (ac v) (compareEdge Z pr u v)) with ⟨v,m,e⟩ | no
  · exact .inr ⟨v,m,.one e⟩
  refine .inl ⟨h,?_⟩
  intro v a p
  induction p with
  | one e => exact no ⟨_,a,e⟩
  | step _ e ih => exact ih (closed a (.one e))

end

section
variable {T U : Tree} {p : Periods.Pair} {other : Fin q → Nat}

/-! ## Tracing every survivor through ordinary or extra calls with the same period-tree branch -/

inductive Visit (Z : Keys O q) (tag : Fin q → Nat) :
    Tree → (Fin q → Prop) → (Fin q → Prop) → Nat → Prop where
  | leaf {D : Nat} {A : Fin q → Prop} : Visit Z tag (.leaf D) A A D
  | left {T U : Tree} {A C B : Fin q → Prop} {D : Nat} {test : Test} (move : Next Z tag A test false C)
      (rest : Visit Z tag T C B D) : Visit Z tag (.fork test T U) A B D
  | right {T U : Tree} {A C B : Fin q → Prop} {D : Nat} {test : Test} (move : Next Z tag A test true C)
      (rest : Visit Z tag U C B D) : Visit Z tag (.fork test T U) A B D

theorem Visit.bound (p : Visit Z tag tr A₀ A₁ M) (h : tr.WellFormed R) :
    0 < M ∧ M ≤ R^8 := by
  induction p with
  | leaf => exact h
  | left _ _ ih => exact ih h.2.1
  | right _ _ ih => exact ih h.2.2

theorem Next.inheritDvd (p : Next Z tag A test side A₁)
    (w : Weights Z F D attr other) (pay : ∀ u, A u → other u ∣ M) : ∀ u, A₁ u → other u ∣ M := by
  intro u a
  rcases p u a with ⟨e,_⟩ | ⟨v,e,path⟩
  · exact pay _ e
  exact Nat.dvd_trans (w.path path).2 (pay _ e)

theorem Visit.inheritDvd (p : Visit Z tag tr A₀ A₁ L)
    (w : Weights Z F D attr other) (pay : ∀ u, A₀ u → other u ∣ M) :
    ∀ u, A₁ u → other u ∣ M := by
  induction p with
  | leaf => exact pay
  | left m _ ih => exact ih (m.inheritDvd w pay)
  | right m _ ih => exact ih (m.inheritDvd w pay)

theorem positive (w : Weights Z F D attr tag) (p : Path Z u₀ u₁) : 0 < tag u₀ := by
  induction p with
  | one e =>
    obtain ⟨x,up,_⟩ := e.2
    apply Periods.dvd_positive _ (w.edge e).2
    rw [w.parent up]
    exact (w.data _).pos
  | step _ _ ih => exact ih

theorem Next.parent (p : Next Z tag A test side A₁) (w : Weights Z F D attr tag)
    (h : A₁ u₀) :
    ∃ v, A v ∧ ∀ e, Z.level v ≤ e →
      ∃ f, Z.level u₀ ≤ f ∧ Periods.Step test side (tag v,e) (tag u₀,f) := by
  rcases p _ h with ⟨a,e⟩ | ⟨v,a,path⟩
  · exact ⟨_,a,fun _ le => ⟨_,le,.inl ⟨rfl,e⟩⟩⟩
  refine ⟨v,a,?_⟩
  intro e le
  have lt := Nat.lt_of_lt_of_le path.lt le
  cases e with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ e => exact ⟨e,Nat.le_of_lt_succ lt,.inr ⟨rfl,positive w path,(w.path path).2⟩⟩

theorem trace (w : Weights Z F D attr tag)
    (p : Visit Z tag tr A₀ A₁ M) (h : A₁ u₀) :
    ∃ v, A₀ v ∧ ∀ e, Z.level v ≤ e →
      ∃ f, Z.level u₀ ≤ f ∧ EndsAt tr (tag v,e) (tag u₀,f) M := by
  induction p with
  | leaf => exact ⟨_,h,fun _ le => ⟨_,le,.here⟩⟩
  | left m _ ih =>
    obtain ⟨u,child,run⟩ := ih h
    obtain ⟨v,parent,step⟩ := m.parent w child
    refine ⟨v,parent,?_⟩
    intro e le
    obtain ⟨f,lf,r⟩ := step e le
    obtain ⟨g,lg,p⟩ := run f lf
    exact ⟨g,lg,.left r p⟩
  | right m _ ih =>
    obtain ⟨u,child,run⟩ := ih h
    obtain ⟨v,parent,step⟩ := m.parent w child
    refine ⟨v,parent,?_⟩
    intro e le
    obtain ⟨f,lf,r⟩ := step e le
    obtain ⟨g,lg,p⟩ := run f lf
    exact ⟨g,lg,.right r p⟩

theorem divides (w : Weights Z F D attr tag)
    (tree : PeriodTree R e tr) (level : ∀ u, A₀ u → Z.level u ≤ e)
    (valid : ∀ u, A₀ u → Admissible R (tag u))
    (p : Visit Z tag tr A₀ A₁ M) : ∀ u, A₁ u → tag u ∣ M := by
  intro u a
  obtain ⟨v,b,run⟩ := trace w p a
  obtain ⟨f,_,path⟩ := run e (level _ b)
  exact tree.2 _ (valid _ b) _ _ path

end

section

/-! ## Odd parts of attributes, tags and leaf labels -/

theorem odd_lcm {P : Nat → Prop} (h : Lcm P u) (odd : ∀ n, P n → ¬2 ∣ n) : ¬2 ∣ u := by
  rintro ⟨m,e⟩
  have dv : u ∣ m := by
    apply h.least
    intro n p
    have a := h.multiple n p
    rw [e] at a
    apply OrderAttr.odd_cancel (odd n p) (L:=1)
    rw [Nat.pow_one]
    exact a
  have pos := h.pos
  rw [e] at pos
  have pm : 0 < m := Periods.dvd_positive pos (Nat.dvd_mul_left _ _)
  have lt := Nat.mul_lt_mul_of_pos_right (by decide : 1 < 2) pm
  rw [Nat.one_mul,← e] at lt
  exact Nat.not_le_of_lt lt (Nat.le_of_dvd pm dv)

theorem odd_order {y : Fin n} (h : Earlier.Order G y u) : ¬2 ∣ u := by
  obtain ⟨e,p,_,_,a⟩ := h
  obtain ⟨v,d,o⟩ := Valuation.vp_exact (show 1 < 2 from by decide) p
  have b := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) (a.symm.trans d)
  rw [b]
  exact o

variable {xs : List (PositiveWord b)}

theorem odd_type (h : Tags L S O xs D E F) (labels : ∀ x, ¬2 ∣ (O x).ell)
    (x) : ¬2 ∣ D x := by
  apply odd_lcm (h.first x)
  rintro _ ⟨y,_,rfl⟩
  change ¬2 ∣ (O y).label L
  unfold Orbit.label
  split
  · exact fun e => (by decide : (2 : Nat) ≠ 1) (Periods.dvd_bound e)
  exact labels y

theorem odd_attr (h : Tags L S O xs D E F) (x) : ¬2 ∣ F x := by
  apply odd_lcm (h.attr x)
  rintro _ ⟨_,_,_,ord⟩
  exact odd_order ord

theorem odd_tag (h : Tags L S O xs D E F) (x) : ¬2 ∣ E x := by
  apply odd_lcm (h.second x)
  rintro _ ⟨y,_,rfl⟩
  exact odd_attr h y

structure OddPart (D M : Nat) : Prop where
  factor : D = 2^(Valuation.vp 2 D)*M
  odd : ¬2 ∣ M
  pos : 0 < M

theorem extract (h : 0 < d) : ∃ m, OddPart d m := by
  obtain ⟨m,e,o⟩ := Valuation.vp_exact (show 1 < 2 from by decide) h
  exact ⟨m,e,o,Periods.dvd_positive h ⟨_,e.trans (Nat.mul_comm _ _)⟩⟩

theorem OddPart.bound (p : OddPart d m) (h : 0 < d) : m ≤ d :=
  Nat.le_of_dvd h ⟨_,p.factor.trans (Nat.mul_comm _ _)⟩

theorem OddPart.retain (p : OddPart d m) (odd : ¬2 ∣ u) (dv : u ∣ d) : u ∣ m :=
  OrderAttr.odd_cancel odd (L:=Valuation.vp 2 d) (by rw [← p.factor]; exact dv)

end

/-! ## A common odd multiple, including auxiliary nodes -/

def Indexed (Z : Keys O q) (A : Fin q → Prop) := ∀ u, A u → ∃ x, Parent Z u x

theorem first (p : Path Z u₀ u₁) : ∃ x, Parent Z u₀ x := by
  induction p with
  | one e =>
    obtain ⟨x,_,lo⟩ := e.2
    rcases lo with ⟨y,_,h⟩ | ⟨j,h,e⟩
    · exact ⟨y,.inl h⟩
    exact ⟨x,.inr ⟨j,h,e⟩⟩
  | step _ _ ih => exact ih

theorem Next.indexed (p : Next Z tag A test side A₁) (idx : Indexed Z A) : Indexed Z A₁ := by
  intro u hu
  rcases p _ hu with h | ⟨_,_,path⟩
  · exact idx _ h.1
  exact first path

theorem Visit.indexed (p : Visit Z tag tr A A₁ d) (idx : Indexed Z A) : Indexed Z A₁ := by
  induction p with
  | leaf => exact idx
  | left m _ ih => exact ih (m.indexed idx)
  | right m _ ih => exact ih (m.indexed idx)

theorem Indexed.level (idx : Indexed Z A) : ∀ u, A u → Z.level u ≤ steps.length := by
  intro u h
  obtain ⟨x,p⟩ := idx _ h
  rcases p with rfl | ⟨i,e,rfl⟩
  · rw [Z.atKey]; exact (O x).upto
  rw [Z.atAux _ _ e]; exact Nat.le_trans (Nat.le_of_lt e.1) (O x).upto

theorem Indexed.valid (idx : Indexed Z A) (weights : Weights Z F D attr tag)
    (cap : ∀ x, D x ≤ R) (odd : ∀ x, ¬2 ∣ D x) : ∀ u, A u → Admissible R (tag u) := by
  intro u h
  obtain ⟨x,p⟩ := idx _ h
  rw [weights.parent p]
  exact ⟨(weights.data x).pos,cap _,odd _⟩

structure Multiple (tag : Fin q → Nat) (A : Fin q → Prop) (R M : Nat) : Prop where
  ok : Admissible (R^8) M
  all : ∀ u, A u → tag u ∣ M

theorem leaf (w : Weights Z F D attr tag) (idx : Indexed Z A₀)
    (cap : ∀ x, D x ≤ R) (odd : ∀ x, ¬2 ∣ D x)
    (tree : PeriodTree R steps.length tr) (p : Visit Z tag tr A₀ A₁ d) :
    ∃ M, OddPart d M ∧ Multiple tag A₁ R M := by
  have bound := p.bound tree.1
  obtain ⟨M,h⟩ := extract bound.1
  refine ⟨M,h,⟨h.pos,Nat.le_trans (h.bound bound.1) bound.2,h.odd⟩,?_⟩
  intro u a
  exact h.retain ((p.indexed idx).valid w cap odd _ a).2.2
    (divides w tree idx.level (idx.valid w cap odd) p u a)

theorem Multiple.persists {other : Fin q → Nat} (h : Multiple tag A₀ R M)
    (w : Weights Z F D attr tag) (p : Visit Z other tr A₀ A₁ d) : Multiple tag A₁ R M :=
  ⟨h.ok,p.inheritDvd w h.all⟩

section
variable {R₁ R₂ : Nat} {P Q₀ : Fin N → Nat}

/-! ## A finite grid of permissible runs shared by all leaves -/

structure Runs (R₁ R₂ : Nat) (P Q : Fin N → Nat) : Prop where
  ok : ∀ i, Admissible (R₁^8) (P i) ∧ Admissible (R₂^8) (Q i)
  cover : ∀ M H, Admissible (R₁^8) M → Admissible (R₂^8) H → ∃ i, P i = M ∧ Q i = H

def oddIndex (i : Fin n) := if Periods.divides 2 (i.val+1) then 1 else i.val+1

theorem index_ok (i : Fin n) : Admissible n (oddIndex i) := by
  unfold oddIndex
  split
  · exact ⟨Nat.succ_pos _,Nat.le_trans (Nat.succ_pos _) i.isLt,
      fun e => (by decide : (2 : Nat) ≠ 1) (Periods.dvd_bound e)⟩
  next h => exact ⟨Nat.succ_pos _,i.isLt,fun d => h ((Periods.divides_iff _ _).mpr d)⟩

theorem index_of (p : Admissible n u) : ∃ i : Fin n, oddIndex i = u := by
  obtain ⟨i,e⟩ := SWP.gap p.1
  rw [Nat.add_comm] at e
  have lt := p.2.1
  rw [← e] at lt
  refine ⟨⟨i,lt⟩,?_⟩
  change (if Periods.divides 2 (i+1) then 1 else i+1) = u
  rw [e,ite_eq_right (fun h => p.2.2 ((Periods.divides_iff _ _).mp h))]

theorem grid (R₁ R₂ : Nat) :
    ∃ P Q : Fin (R₁^8*R₂^8) → Nat, Runs R₁ R₂ P Q := by
  obtain ⟨D⟩ := Gain.pairs (R₁^8) (R₂^8)
  refine ⟨fun i => oddIndex (D.left i),fun i => oddIndex (D.right i),
    fun i => ⟨index_ok _,index_ok _⟩,?_⟩
  intro M H a b
  obtain ⟨i,e⟩ := index_of a
  obtain ⟨j,f⟩ := index_of b
  refine ⟨Extract.pack i j,?_,?_⟩
  · rw [D.fst]; exact e
  rw [D.snd]; exact f

theorem Runs.find (runs : Runs R₁ R₂ P Q₀) (a : Multiple tag A R₁ M)
    {other : Fin q → Nat} (b : Multiple other A R₂ H) :
    ∃ i, Multiple tag A R₁ (P i) ∧ Multiple other A R₂ (Q₀ i) := by
  obtain ⟨i,eq,eq'⟩ := runs.cover M H a.ok b.ok
  exact ⟨i,by rw [eq]; exact a,by rw [eq']; exact b⟩

end

section
variable {R₁ R₂ : Nat} {P Q₀ : Fin N → Nat} {f₁ f₂ d₁ d₂ : Fin q → Nat}
  {xs : List (PositiveWord b)}

/-! ## The same odd run works on every surviving simple or auxiliary key -/

structure Data (Z : Keys O q) (S : Fin b → Fin n) (L R₁ R₂ : Nat)
    (xs : List (PositiveWord b)) (D E F : Fin r → Nat) (f₁ f₂ d₁ d₂ : Fin q → Nat) : Prop where
  tags : Tags L S O xs D E F
  first : Weights Z (fun x => (O x).label L) D f₁ d₁
  second : Weights Z F E f₂ d₂
  labels : ∀ x, ¬2 ∣ (O x).ell
  types : ∀ x, D x ≤ R₁
  orders : ∀ x, E x ≤ R₂

def Simultaneous (d₁ d₂ : Fin q → Nat) (A : Fin q → Prop) (P Q : Fin N → Nat) :=
  ∃ i, ∀ u, A u → d₁ u ∣ P i ∧ d₂ u ∣ Q i

theorem multiples (data : Data Z S L R₁ R₂ xs D E F f₁ f₂ d₁ d₂)
    (idx : Indexed Z A₀) (t₁ : PeriodTree R₁ steps.length tr₀)
    (t₂ : PeriodTree R₂ steps.length tr₁)
    (p : Visit Z d₁ tr₀ A₀ A₁ d) (r : Visit Z d₂ tr₁ A₁ A₂ e) :
    ∃ M H, OddPart d M ∧ OddPart e H ∧ Multiple d₁ A₂ R₁ M ∧ Multiple d₂ A₂ R₂ H := by
  obtain ⟨M,odd₁,a⟩ := leaf data.first idx data.types (odd_type data.tags data.labels) t₁ p
  obtain ⟨H,odd₂,b⟩ := leaf data.second (p.indexed idx) data.orders (odd_tag data.tags) t₂ r
  exact ⟨M,H,odd₁,odd₂,a.persists data.first r,b⟩

theorem run (data : Data Z S L R₁ R₂ xs D E F f₁ f₂ d₁ d₂)
    (runs : Runs R₁ R₂ P Q₀) (idx : Indexed Z A₀)
    (t₁ : PeriodTree R₁ steps.length tr₀) (t₂ : PeriodTree R₂ steps.length tr₁)
    (p : Visit Z d₁ tr₀ A₀ A₁ d) (r : Visit Z d₂ tr₁ A₁ A₂ e) :
    Simultaneous d₁ d₂ A₂ P Q₀ := by
  obtain ⟨_,_,_,_,a,b⟩ := multiples data idx t₁ t₂ p r
  obtain ⟨i,u,v⟩ := runs.find a b
  exact ⟨i,fun j a => ⟨u.all j a,v.all j a⟩⟩

theorem trees (data : Data Z S L R₁ R₂ xs D E F f₁ f₂ d₁ d₂)
    (pos₁ : 0 < R₁) (pos₂ : 0 < R₂) (le₁ : R₁ ≤ 2^k) (le₂ : R₂ ≤ 2^l) :
    ∃ P Q : Fin (R₁^8*R₂^8) → Nat, Runs R₁ R₂ P Q ∧
    ∃ t₁ t₂ : Tree, PeriodTree R₁ steps.length t₁ ∧ PeriodTree R₂ steps.length t₂ ∧
      t₁.depth ≤ 21*k + 58*steps.length + 1 ∧ t₂.depth ≤ 21*l + 58*steps.length + 1 ∧
      ∀ A₀ A₁ A₂ d e, Indexed Z A₀ → Visit Z d₁ t₁ A₀ A₁ d → Visit Z d₂ t₂ A₁ A₂ e →
        Simultaneous d₁ d₂ A₂ P Q := by
  obtain ⟨P,Q,runs⟩ := grid R₁ R₂
  obtain ⟨t,a,c⟩ := Periods.period_tree pos₁ le₁ steps.length
  obtain ⟨u,b,f⟩ := Periods.period_tree pos₂ le₂ steps.length
  exact ⟨P,Q,runs,t,u,a,b,c,f,fun _ _ _ _ _ idx => run data runs idx a b⟩

end

end SWP.TwoLeaves
