import SWP.S06FactorActions.Models.ModelListRoot

/-! # Orders of the two images of a scheduled coordinate orbit -/

namespace SWP.OrbitPoint
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step Model)
open SWP.OrbitPull (Node)
open SWP.Earlier (Orbit)
open SWP.Catalogue (Valid Ready)

section
open SWP.Reduce (atDegree)
open SWP.Support (Action)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi)
variable {a b c d e f i j k l m n r t u B : Nat} {G : FinGroup n} {A : FinGroup m} {P : FinGroup f}
  {Q : FinGroup l} {ψ : Fin n → Fin m} {θ : Fin n → Fin f} {p : Fin n → Fin l} {H : Fin n → Prop}
  {x y g : Fin n} {steps : List Step} {O : Fin b → Orbit G steps} {o : Orbit G steps}
  {S : Fin 2 → Fin n} {lab : Nat → Model → Nat}

theorem positive (v : Valid lab o) : 0 < o.node.b := by
  obtain ⟨_,D,p,_,ep,h,_⟩ := v
  obtain ⟨z,ne⟩ := Catalogue.live D.simple
  obtain ⟨x,hx,e⟩ := ep.surj z
  apply Nat.lt_of_not_ge
  intro zero
  have ker := (o.node.kernel x).mpr (fun i => False.elim
    ((Nat.not_lt_of_ge (Nat.le_trans zero (Nat.zero_le i.val))) i.isLt))
  exact ne (e.symm.trans (Catalogue.kills h hx ker))

theorem order_of_kernel (ep : Epi G A ψ) (eq : Epi G P θ)
    (ker : ∀ x, ψ x = A.one → θ x = P.one) : f ≤ m := by
  obtain ⟨r,h⟩ := CosetWords.finite_selection (fun z y => θ y = z) eq.onto
  have inj (x y) (e : ψ (r x) = ψ (r y)) : x = y := by
    have u := ker (G.mul (r x) (G.inv (r y))) (by rw [ep.map_mul,ep.inv,e,A.mul_inv])
    rw [eq.map_mul,eq.inv,h,h] at u
    have w := congrArg (fun z => P.mul z y) u
    change P.mul (P.mul x (P.inv y)) y = P.mul P.one y at w
    rw [P.mul_assoc,P.inv_mul,P.mul_one,P.one_mul] at w
    exact w
  have le := card_inj (H:=Whole) (B:=Whole) (fun z => ψ (r z))
    (fun _ _ => trivial) (fun x y _ _ => inj x y)
  rw [card_full (P:=Whole) (fun _ => trivial),card_full (P:=Whole) (fun _ => trivial)] at le
  exact le

theorem point_size (a : Node G H A ψ P θ) : f ≤ m :=
  order_of_kernel a.action a.point (fun _ => a.point_kernel)

theorem product [DecidablePred H] (a : Node G H A ψ P θ) : a.d^a.b ≤ m := by
  let D : Model := ⟨_,a.T,a.coord.simple⟩
  have ker (i) : OrbitAction.Kills H A ψ a.T (a.π i) :=
    fun _ hx e => Catalogue.kills (D:=D) (a.attached i) hx e
  obtain ⟨_,c,_⟩ := OrbitAction.quotient a.coord a.action ker
  let _ : DecidablePred (SimpleQuotients.Image ψ H) := fun y => existsDec (fun x => H x ∧ ψ x = y)
  exact c.size

end

section
open SWP.Reduce (atDegree)
open SWP.Support (Action)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi)
variable {a b c d e f i j k l m n r t u B : Nat} {G : FinGroup n} {A : FinGroup m} {P : FinGroup f}
  {Q : FinGroup l} {ψ : Fin n → Fin m} {θ : Fin n → Fin f} {p : Fin n → Fin l} {H : Fin n → Prop}
  {x y g : Fin n} {steps : List Step} {O : Fin b → Orbit G steps} {o : Orbit G steps}
  {S : Fin 2 → Fin n} {lab : Nat → Model → Nat}

/-! ## Detecting the entire action group with one permutation assignment -/

theorem projected [DecidablePred H] (j : Reduce.Separating G S k) (a : Node G H A ψ P θ)
    (pos : 0 < a.b) :
    ∃ l, ∃ Q : FinGroup l, ∃ F : Action Q k, ∃ p, Reduce.Transition G S (atDegree k) Q F p ∧
      ∀ x, p x = Q.one → ψ x = A.one := by
  let D : Model := ⟨_,a.T,a.coord.simple⟩
  obtain ⟨m',T,X,faith,b',Y,sep⟩ := ModelList.separate j
  obtain ⟨i,w⟩ := ModelList.coordinate (D:=D) sep a.coord.normal.group (a.coord.onto ⟨0,pos⟩)
  obtain ⟨l,Q,q,inc,onto,hom,inj,link⟩ := Reduce.image_group (sep.1 i)
  let F := Reduce.induced X hom
  let B := fun t => q (S t)
  have kill : OrbitAction.Kills H Q q a.T (a.π ⟨0,pos⟩) := by
    intro x hx e
    apply w x hx
    rw [← link,e,hom.one]
  obtain ⟨ρ,_,law⟩ := OrbitAction.quotient a.coord onto (OrbitAction.transport a.coord onto kill)
  refine ⟨l,Q,F,q,⟨onto,Reduce.restricted hom inj faith,Reduce.table F B,
    ⟨rfl,Reduce.table_perm _ _⟩,Reduce.table_action _ _⟩,?_⟩
  intro x e
  apply (a.kernel x).mpr
  intro t y hy
  rw [← law _ _ ((a.coord.conj x).into _ hy),onto.conj,e,conjugate_one,law _ _ hy]

theorem action_size [DecidablePred H] (j : Reduce.Separating G S k)
    (a : Node G H A ψ P θ) (pos : 0 < a.b) : m ≤ period k := by
  obtain ⟨_,_,_,_,t,h⟩ := projected j a pos
  exact Nat.le_trans (order_of_kernel t.onto a.action h) (Primitive.faith_order t.faithful)

theorem chain (j : Reduce.Separating G S k) (v : Valid lab o) :
    2^o.node.b ≤ o.node.d^o.node.b ∧ o.node.d^o.node.b ≤ o.m ∧
      o.m ≤ period k ∧ period k ≤ 2^(k^2) :=
  ⟨Nat.pow_le_pow_left (OrbitAction.at_least_two o.node.coord.simple) _,
    product o.node,action_size j o.node (positive v),OrbitAction.factorial k⟩

theorem count (j : Reduce.Separating G S k) (v : Valid lab o) : o.node.b ≤ k^2 := by
  obtain ⟨a,b,c,d⟩ := chain j v
  exact Outer.exp_cancel (Nat.le_trans a (Nat.le_trans b (Nat.le_trans c d)))

theorem degree (j : Reduce.Separating G S k) (v : Valid lab o) : o.degree ≤ k := by
  obtain ⟨_,D,p,_,ep,_,_,_,min,_⟩ := v
  exact ModelList.degree j (D:=D)
    ⟨_,p,.step .top (Schedule.term_normal _ _ _),ep⟩ min

theorem setup (j : Reduce.Separating G S k) (v : Valid lab o)
    (out : Outer.OuterDegreeInput o.node.T) : Earlier.Setup k o :=
  ⟨Nat.le_trans (count j v) (Nat.le_of_eq (Nat.pow_two _)),v.1.1,degree j v,out⟩

end

section
open SWP.Support (Action)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi)
variable {a b c d e f i j k l m n r t u B : Nat} {G : FinGroup n} {A : FinGroup m} {P : FinGroup f}
  {Q : FinGroup l} {ψ : Fin n → Fin m} {θ : Fin n → Fin f} {p : Fin n → Fin l} {H : Fin n → Prop}
  {x y g : Fin n} {steps : List Step} {O : Fin b → Orbit G steps} {o : Orbit G steps}
  {S : Fin 2 → Fin n} {lab : Nat → Model → Nat}

/-! ## The faithful transitive action of the induced point group -/

theorem moves (a : Node G H A ψ P θ) (g i) :
    OrbitAction.Sends G H a.T a.π g i (a.F.act g i) := by
  have u := a.wreath.auto g i
  have ep : Epi a.T a.T (a.σ g i) := ⟨u.mul,u.onto⟩
  intro x hx
  rw [← a.law _ _ _ hx]
  exact ⟨fun e => u.inj _ _ (e.trans ep.one.symm),fun e => (congrArg _ e).trans ep.one⟩

theorem transit (a : Node G H A ψ P θ) : Blocks.Transitive a.F := by
  intro i j
  obtain ⟨g,h⟩ := a.coord.orbit i j
  exact ⟨g,OrbitAction.Sends.unique a.coord (moves a g i) h⟩

theorem same (a : Node G H A ψ P θ) (e : θ x = θ y) (i) : a.F.act x i = a.F.act y i := by
  have h := (a.fixed (G.mul x (G.inv y))).mp (by
    rw [a.point.map_mul,a.point.inv,e,P.mul_inv]) (a.F.act y i)
  rw [a.F.mul,← a.F.mul (G.inv y),G.inv_mul,a.F.one] at h
  exact h

/-- The quotient action agrees on every lift, including the generators. -/
theorem induced (a : Node G H A ψ P θ) :
    ∃ F : Action P a.b, (∀ g i, F.act (θ g) i = a.F.act g i) ∧
      Blocks.Transitive F ∧ Faithful F Whole := by
  obtain ⟨r,h⟩ := CosetWords.finite_selection (fun z y => θ y = z) a.point.onto
  let act := fun z => a.F.act (r z)
  have law (g i) : act (θ g) i = a.F.act g i := same a (h _) i
  have one (i) : act P.one i = i := by rw [← a.point.one,law,a.F.one]
  have mul (x y i) : act (P.mul x y) i = act x (act y i) := by
    obtain ⟨g,rfl⟩ := a.point.onto x
    obtain ⟨u,rfl⟩ := a.point.onto y
    rw [← a.point.map_mul,law,a.F.mul,law,law]
  refine ⟨⟨act,one,mul⟩,law,?_,?_⟩
  · intro i j
    obtain ⟨g,e⟩ := transit a i j
    exact ⟨θ g,(law _ _).trans e⟩
  intro x _ hx
  obtain ⟨g,rfl⟩ := a.point.onto x
  exact (a.fixed _).mpr (fun i => (law g i).symm.trans (hx i))

theorem action_bound (j : Reduce.Separating G S k) (v : Valid lab o) :
    o.f ≤ 2^(k^2) := by
  obtain ⟨_,_,h,t⟩ := chain j v
  exact Nat.le_trans (point_size o.node) (Nat.le_trans h t)

theorem point (j : Reduce.Separating G S k) (v : Valid lab o) :
    ∃ F : Action o.P o.node.b, OrderAttr.Point F k ∧
      ∀ g i, F.act (o.θ g) i = o.node.F.act g i := by
  obtain ⟨F,e,t,h⟩ := induced o.node
  exact ⟨F,⟨t,h,positive v,count j v⟩,e⟩

/-! ## Point data for the record reader and the earlier-word construction -/

/-- Both the number of points and the lifted action agree with the orbit node. -/
def Matches (o : Orbit G steps) (pt : RecordRead.Point o k) :=
  ∃ h : o.node.b = pt.d, ∀ g i,
    pt.A.act (o.θ g) (Fin.cast h i) = Fin.cast h (o.node.F.act g i)

theorem record (j : Reduce.Separating G S k) (v : Valid lab o) :
    ∃ pt : RecordRead.Point o k, Matches o pt := by
  obtain ⟨F,p,e⟩ := point j v
  have le : o.f ≤ 2^(2*k^2) := Nat.le_trans (action_bound j v)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  exact ⟨⟨_,F,p,le⟩,rfl,e⟩

theorem records (j : Reduce.Separating G S k) (v : Ready lab O) :
    ∃ pt : ∀ y, RecordRead.Point (O y) k, ∀ y, Matches (O y) (pt y) :=
  Extract.choose _ (fun y => record j (v.valid y))

theorem all_setups (j : Reduce.Separating G S k) (v : Ready lab O)
    (out : Split.OuterInput) : ∀ y, Earlier.Setup k (O y) :=
  fun y => setup j (v.valid y) (out _)

end

end SWP.OrbitPoint
