import SWP.S02Identities.AllTables
import SWP.S06FactorActions.Models.ModelListExact

/-! # Identify the alternating family by the least degree -/

namespace SWP.ModelList
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Model)
open SWP.OrbitBudget (Fee Different)
open SWP.Subnormal (Chain)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (Epi)
variable {a b c d e f i j k l m n q r s t u B C K L M Δ : Nat} {G : FinGroup n} {T : FinGroup m}
  {Q : FinGroup l} {H J U : Fin n → Prop} {g x : Fin n} {D E : Model} {p : Fin n → Fin m}
variable {xs ys zs : List Fee} {u₀ v₀ : Fee}
open SWP.Support (Action)
open SWP.Pure (Alternating)
open SWP.ModelBounds (Second)

def Alt (D : Model) (d : Nat) := ∃ X : Action D.group d, Alternating X

def First (e : Fee) := 10 ≤ e.degree ∧ Alt e.model e.degree

theorem Equivalent.alt (e : Equivalent D E) (a : Alt E d) : Alt D d := by
  obtain ⟨Y,b⟩ := a
  obtain ⟨p,h⟩ := e
  let X := Pure.pullback Y (show KernelTests.Hom D.group E.group p from h.map_mul)
  refine ⟨X,⟨?_,fun i => b.even _,?_⟩⟩
  · intro x y eq
    have u : p x = p y := b.faithful _ _ eq
    apply (SimpleQuotients.ratio_one _ _ _).mp
    apply OrbitBudget.kernel_trivial D.simple.2 (Catalogue.live E.simple) h
    rw [h.map_mul,h.inv,u,E.group.mul_inv]
  intro f even
  obtain ⟨y,s⟩ := b.full f even
  obtain ⟨x,rfl⟩ := h.onto y
  exact ⟨x,s⟩

theorem alt_cases (D : Model) (big : 5 ≤ d) : Alt D d ∨ ¬Alt D d := by
  obtain ⟨T,X,a⟩ := Gain.alternating (Nat.le_trans (by decide : 2 ≤ 5) big)
  let E : Model := ⟨_,T,Factors.alternating_simple big a⟩
  rcases compare D E with h|no
  · exact .inl (h.alt ⟨X,a⟩)
  apply Or.inr
  rintro ⟨Y,c⟩
  obtain ⟨p,e,_⟩ := AllTables.identify c a
  exact no ⟨p,e⟩

theorem minimum (e : Fee) (big : 5 ≤ d) (a : Alt e.model d) : d = e.degree := by
  obtain ⟨X,h⟩ := a
  have ord := PowerHit.count (Nat.le_trans (by decide : 2 ≤ 5) big) h
  have faith : Faithful X Whole :=
    fun x _ eq => h.faithful _ _ (fun i => (eq i).trans (X.one i).symm)
  exact Nat.le_antisymm (ModelBounds.alt_degree big ord)
    ((ModelBounds.faithful e).2 _ X faith)

theorem other (e : Fee) : ¬First e ↔ Second Alt e.model := by
  refine ⟨?_,fun h p => h _ p.1 p.2⟩
  intro no d hd a
  have eq := minimum e (Nat.le_trans (by decide : 5 ≤ 10) hd) a
  subst d
  exact no ⟨hd,a⟩

theorem divide (e : Fee) : First e ∨ Second Alt e.model := by
  by_cases low : 10 ≤ e.degree
  · rcases alt_cases e.model (Nat.le_trans (by decide : 5 ≤ 10) low) with a|a
    · exact .inl ⟨low,a⟩
    exact .inr ((other e).mp (fun p => a p.2))
  exact .inr ((other e).mp (fun p => low p.1))

/-! ## Partition each list into the two required model families -/

structure Part (xs ys zs : List Fee) : Prop where
  first : ∀ e, e ∈ ys ↔ e ∈ xs ∧ First e
  second : ∀ e, e ∈ zs ↔ e ∈ xs ∧ Second Alt e.model
  sum : ys.length + zs.length = xs.length
  clean : Distinct xs → Distinct ys ∧ Distinct zs

theorem Part.complete (h : Part xs ys zs) (m : u₀ ∈ xs) : u₀ ∈ ys ∨ u₀ ∈ zs := by
  rcases divide u₀ with a|a
  · exact .inl ((h.first _).mpr ⟨m,a⟩)
  exact .inr ((h.second _).mpr ⟨m,a⟩)

theorem Part.apart (h : Part xs ys zs) (m : u₀ ∈ ys) (p : v₀ ∈ zs) :
    Different u₀.model v₀.model := by
  intro e
  have f := ((h.first _).mp m).2
  have a : Equivalent u₀.model v₀.model := e
  exact ((h.second _).mp p).2 _ f.1 (a.symm.alt f.2)

theorem cons_iff {P : Fee → Prop} (a : ∀ e, e ∈ ys ↔ e ∈ xs ∧ P e) (p : P u₀) (e : Fee) :
    e ∈ u₀::ys ↔ e ∈ u₀::xs ∧ P e := by
  constructor
  · intro m
    cases m with
    | head => exact ⟨.head _,p⟩
    | tail _ h =>
      obtain ⟨m,q⟩ := (a _).mp h
      exact ⟨.tail _ m,q⟩
  rintro ⟨m,q⟩
  cases m with
  | head => exact .head _
  | tail _ h => exact .tail _ ((a _).mpr ⟨h,q⟩)

theorem skip_iff {P : Fee → Prop} (a : ∀ e, e ∈ ys ↔ e ∈ xs ∧ P e) (p : ¬P u₀) (e : Fee) :
    e ∈ ys ↔ e ∈ u₀::xs ∧ P e := by
  refine ⟨fun m => ⟨.tail _ ((a _).mp m).1,((a _).mp m).2⟩,?_⟩
  rintro ⟨m,q⟩
  cases m with
  | head => exact (p q).elim
  | tail _ h => exact (a _).mpr ⟨h,q⟩

theorem Distinct.add (h : Distinct (u₀::xs)) (s : Distinct ys) (sub : ∀ e ∈ ys, e ∈ xs) :
    Distinct (u₀::ys) := by
  refine ⟨?_,s⟩
  rintro ⟨_,m,t⟩
  exact h.1 ⟨_,sub _ m,t⟩

theorem partition (xs : List Fee) : ∃ ys zs, Part xs ys zs := by
  induction xs with
  | nil =>
    exact ⟨[],[],fun _ => ⟨fun m => (List.not_mem_nil m).elim,And.left⟩,
      fun _ => ⟨fun m => (List.not_mem_nil m).elim,And.left⟩,rfl,fun h => ⟨h,h⟩⟩
  | cons x xs ih =>
    obtain ⟨ys,zs,p⟩ := ih
    rcases divide x with a|b
    · refine ⟨x::ys,zs,cons_iff p.first a,
        skip_iff (P:=fun e => Second Alt e.model) p.second (fun s => (other x).mpr s a),?_,?_⟩
      · rw [List.length_cons,List.length_cons,Nat.succ_add,p.sum]
      intro h
      obtain ⟨l,r⟩ := p.clean h.2
      exact ⟨h.add l (fun _ m => ((p.first _).mp m).1),r⟩
    refine ⟨ys,x::zs,skip_iff p.first ((other x).mpr b),
      cons_iff (P:=fun e => Second Alt e.model) p.second b,?_,?_⟩
    · exact congrArg Nat.succ p.sum
    intro h
    obtain ⟨l,r⟩ := p.clean h.2
    exact ⟨l,h.add r (fun _ m => ((p.second _).mp m).1)⟩

/-! ## Select the models of least degree at most the round bound -/

def cut (b : Nat) : List Fee → List Fee
  | [] => []
  | e::xs => if e.degree ≤ b then e :: cut b xs else cut b xs

theorem selected (b : Nat) (xs : List Fee) (e : Fee) :
    e ∈ cut b xs ↔ e ∈ xs ∧ e.degree ≤ b := by
  induction xs with
  | nil => exact ⟨fun h => (List.not_mem_nil h).elim,And.left⟩
  | cons y xs ih =>
    rw [cut]
    by_cases h : y.degree ≤ b
    · rw [ite_eq_left h]
      constructor
      · intro m
        cases m with
        | head => exact ⟨.head _,h⟩
        | tail _ a => exact ⟨.tail _ (ih.mp a).1,(ih.mp a).2⟩
      rintro ⟨m,a⟩
      cases m with
      | head => exact .head _
      | tail _ c => exact .tail _ (ih.mpr ⟨c,a⟩)
    rw [ite_eq_right h]
    refine ⟨fun m => ⟨.tail _ (ih.mp m).1,(ih.mp m).2⟩,?_⟩
    rintro ⟨m,a⟩
    cases m with
    | head => exact (h a).elim
    | tail _ c => exact ih.mpr ⟨c,a⟩

theorem Distinct.cut_at (h : Distinct xs) (b : Nat) : Distinct (cut b xs) := by
  induction xs with
  | nil => exact trivial
  | cons e xs ih =>
    rw [cut]
    split
    · exact h.add (ih h.2) (fun _ m => ((selected _ _ _).mp m).1)
    exact ih h.2

def limit (k t : Nat) := 2^(DyadicCalendar.scale k t)

def list (xs : List Fee) (k t : Nat) := (cut (limit k t) xs).map Fee.model

theorem listed (xs : List Fee) (k t) (D : Model) :
    D ∈ list xs k t ↔ ∃ e ∈ xs, e.degree ≤ limit k t ∧ e.model = D := by
  constructor
  · intro m
    obtain ⟨e,h,rfl⟩ := Sweep.mem_map_cases m
    obtain ⟨h,a⟩ := (selected _ _ _).mp h
    exact ⟨e,h,a,rfl⟩
  rintro ⟨e,h,a,rfl⟩
  exact Sweep.mem_map_of ((selected _ _ _).mpr ⟨h,a⟩) _

theorem limit_big (k : Nat) (pos : 0 < t) : 2 ≤ limit k t := by
  obtain ⟨i,h⟩ := (DyadicCalendar.scale_spec pos k).1
  rw [limit,h]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_pos (by decide : 0 < 2))

theorem Distinct.price {F : Degree.Family} {Alt : ModelBounds.AltFamily}
    (h : Distinct xs) (classify : ModelBounds.ListInput F Alt M L)
    (degree : Degree.DegreeInput F K) (k : Nat) (pos : 0 < t) :
    (list xs k t).length ≤ (limit k t)^((K+1)+(K+1)+M) := by
  rw [list,List.length_map]
  exact (h.cut_at _).polynomial classify degree (limit_big k pos)
    (fun _ m => ((selected _ _ _).mp m).2)

/-! ## Coverage of every simple section, including all transition quotients -/

structure Lists (G : FinGroup n) (ys zs : List Fee) : Prop where
  data : ∃ xs, Roster G xs ∧ Distinct xs ∧ Part xs ys zs

theorem lists (s : Series.Length G k) :
    ∃ ys zs, Lists G ys zs ∧ ys.length + zs.length ≤ k := by
  obtain ⟨xs,a,d,h⟩ := representatives s
  obtain ⟨ys,zs,t⟩ := partition xs
  exact ⟨ys,zs,⟨xs,a,d,t⟩,Nat.le_trans (Nat.le_of_eq t.sum) h⟩

theorem Lists.exists_lists (G : FinGroup n) : ∃ ys zs, Lists G ys zs := by
  obtain ⟨j,s⟩ := Series.length_exists G
  obtain ⟨y,z,a,_⟩ := lists s
  exact ⟨y,z,a⟩

theorem Lists.clean (a : Lists G ys zs) : Distinct ys ∧ Distinct zs := by
  obtain ⟨_,_,h,t⟩ := a.data
  exact t.clean h

theorem Lists.first (a : Lists G ys zs) (m : u₀ ∈ ys) :
    Occurs G u₀.model ∧ First u₀ := by
  obtain ⟨_,r,_,t⟩ := a.data
  obtain ⟨h,f⟩ := (t.first _).mp m
  exact ⟨r.sound _ h,f⟩

theorem Lists.second (a : Lists G ys zs) (m : u₀ ∈ zs) :
    Occurs G u₀.model ∧ Second Alt u₀.model := by
  obtain ⟨_,r,_,t⟩ := a.data
  obtain ⟨h,f⟩ := (t.second _).mp m
  exact ⟨r.sound _ h,f⟩

theorem Lists.complete (a : Lists G ys zs) (h : Occurs G D) :
    ∃ e, (e ∈ ys ∨ e ∈ zs) ∧ Equivalent D e.model := by
  obtain ⟨_,r,_,t⟩ := a.data
  obtain ⟨e,m,b⟩ := r.complete _ h
  exact ⟨e,t.complete m,b⟩

theorem eligible (mem : u₀ ∈ ys) (e : Equivalent D u₀.model)
    (min : Series.Minimum D.group d) (fit : d ≤ limit k t) :
    Termination.Represented D.group (list ys k t) :=
  e.present ((listed _ _ _ _).mpr ⟨_,mem,
    Nat.le_trans (Nat.le_of_eq (e.degree min u₀.minimum).symm) fit,rfl⟩)

theorem Lists.covers (a : Lists G ys zs) (k : Nat) :
    Termination.Covers G k (list ys k) (list zs k) := by
  intro H m d t T p ch ep simple min _ fit
  let D : Model := ⟨m,T,simple⟩
  obtain ⟨e,h,w⟩ := a.complete (D:=D) ⟨H,p,ch,ep⟩
  rcases h with h|h
  · exact .inl (eligible h w min fit)
  exact .inr (eligible h w min fit)

theorem Lists.covered (a : Lists G ys zs) (k : Nat) (S : Fin 2 → Fin n)
    (C : ∀ d, Table (Fin d) → Prop) : Reduce.Covered G S C k (list ys k) (list zs k) :=
  fun _ _ p => Termination.Covers.image (a.covers k) p.onto

section
variable {S : Fin 2 → Fin n} {Y : Fin b → Fin n → Fin m}

/-! ## A finite separating family for the simultaneous permutation group -/

theorem lift_action {F : Action T k} (full : Transport.Full F)
    (inj : ∀ x y, (∀ i, F.act x i = F.act y i) → x = y) (X : Action G k) :
    ∃ p, KernelTests.Hom G T p ∧ ∀ x i, F.act (p x) i = X.act x i := by
  obtain ⟨p,a⟩ := CosetWords.finite_selection (fun g t => ∀ i, F.act t i = X.act g i)
    (fun g => full _ (X.inj g))
  refine ⟨p,?_,a⟩
  intro x y
  apply inj
  intro i
  rw [a,X.mul,F.mul,a,a]

theorem all_maps (G : FinGroup n) (T : FinGroup m) :
    ∃ b, ∃ Y : Fin b → Fin n → Fin m, (∀ i, KernelTests.Hom G T (Y i)) ∧
      ∀ p, KernelTests.Hom G T p → ∃ i, ∀ x, Y i x = p x := by
  obtain ⟨b,W,_,all⟩ := Gain.vectors m n
  let _ : DecidablePred (fun i => KernelTests.Hom G T (W i)) := fun i => by
    unfold KernelTests.Hom
    infer_instance
  let Y (i) := if KernelTests.Hom G T (W i) then W i else fun _ => T.one
  refine ⟨b,Y,?_,?_⟩
  · intro i
    unfold Y
    split
    · assumption
    exact fun _ _ => (T.one_mul _).symm
  intro p h
  obtain ⟨i,e⟩ := all p
  have w : KernelTests.Hom G T (W i) := by
    intro x y
    rw [e,e,e,h]
  exact ⟨i,fun x => by unfold Y;rw [ite_eq_left w,e]⟩

def Separates (G : FinGroup n) (T : FinGroup m) (Y : Fin b → Fin n → Fin m) :=
  (∀ i, KernelTests.Hom G T (Y i)) ∧ ∀ x, (∀ i, Y i x = T.one) → x = G.one

theorem separate (j : Reduce.Separating G S k) :
    ∃ m, ∃ T : FinGroup m, ∃ F : Action T k, Faithful F Whole ∧
      ∃ b, ∃ Y : Fin b → Fin n → Fin m, Separates G T Y := by
  obtain ⟨m,T,F,inj,full⟩ := Gain.symmetric k
  obtain ⟨b,Y,hom,all⟩ := all_maps G T
  refine ⟨m,T,F,fun g _ h => inj _ _ (fun i => (h i).trans (F.one i).symm),b,Y,hom,?_⟩
  intro x eq
  apply j.separates x
  intro l r Q X π a
  obtain ⟨t,⟨rfl,_⟩,_⟩ := a.table
  obtain ⟨p,h,e⟩ := lift_action full inj (Reduce.induced X a.onto.map_mul)
  obtain ⟨i,u⟩ := all p h
  apply a.faithful _ trivial
  intro j
  have link := e x j
  rw [← u,eq,F.one] at link
  exact link.symm

end

section
open SWP.Reduce (atDegree Transition)
variable {S : Fin 2 → Fin n} {Y : Fin b → Fin n → Fin m}
variable {f₀ : Fin n → Fin D.size}

/-! ## A nonabelian simple section survives in one actual coordinate -/

theorem coordinate [DecidablePred H] (sep : Separates G T Y)
    (group : FiniteSubgroup G H) (ep : Onto G H D.group f₀) :
    ∃ i, ∀ x, H x → Y i x = T.one → f₀ x = D.group.one := by
  let K := fun i => fiber H (Y i) T.one
  have normal (i) : NormalIn G H (K i) :=
    (show Hom G H T (Y i) from fun x y _ _ => sep.1 i x y).normal group
  rcases casesOf (fun i => ∀ x, H x → Y i x = T.one → f₀ x = D.group.one) with ok|no
  · exact ok
  have full (i) : Onto G (K i) D.group f₀ := by
    apply (normal i).full group ep D.simple
    rcases casesOf (fun x => H x ∧ Y i x = T.one ∧ f₀ x ≠ D.group.one) with ⟨x,a,b,c⟩|h
    · exact ⟨x,⟨a,b⟩,c⟩
    exact (no i (fun x a b => Decidable.byContradiction (fun c => h x ⟨a,b,c⟩))).elim
  obtain ⟨z,ne⟩ := Catalogue.live D.simple
  obtain ⟨x,_,all,rfl⟩ := intersection_onto group D.simple ep normal full z
  have h : Hom G H D.group f₀ := ep.mul
  exact (ne ((congrArg f₀ (sep.2 x (fun i => (all i).2))).trans (h.one group))).elim

theorem descend [DecidablePred H] (ep : Epi G T p) (c : Chain G Whole H)
    (h : Onto G H D.group f₀) (kill : ∀ x, H x → p x = T.one → f₀ x = D.group.one) :
    Occurs T D := by
  let _ : DecidablePred (SimpleQuotients.Image p H) :=
    fun z => existsDec (fun x => H x ∧ p x = z)
  have hom : Hom G H T p := fun x y _ _ => ep.map_mul x y
  obtain ⟨f,e,_⟩ := (OrbitBudget.on_image (c.group (whole_subgroup G)) hom).descend h kill
  have onto : Onto G Whole T p :=
    ⟨fun x y _ _ => ep.map_mul x y,fun z => (Schedule.whole ep).onto z trivial⟩
  exact ⟨_,f,c.onto (whole_subgroup G) onto,e⟩

end

section
open SWP.Reduce (atDegree Transition)
variable {S : Fin 2 → Fin n} {Y : Fin b → Fin n → Fin m}

/-! ## The joint group and its transitions have exactly the same simple types -/

def Seen (G : FinGroup n) (S : Fin 2 → Fin n) (k : Nat) (D : Model) :=
  ∃ m, ∃ T : FinGroup m, ∃ F : Action T k, ∃ p,
    Transition G S (atDegree k) T F p ∧ Occurs T D

theorem seen_iff (j : Reduce.Separating G S k) : Seen G S k D ↔ Occurs G D := by
  constructor
  · rintro ⟨_,_,_,_,w,h⟩
    exact h.quotient w.onto
  rintro ⟨_,p,ch,ep⟩
  obtain ⟨H,test,c,_,on⟩ := restrict ch ep
  let _ := test
  obtain ⟨m,T,F,faith,b,Y,sep⟩ := separate j
  obtain ⟨i,w⟩ := coordinate (D:=D) sep (c.group (whole_subgroup _)) on
  obtain ⟨l,Q,π,inc,onto,hom,inj,link⟩ := Reduce.image_group (sep.1 i)
  let X := Reduce.induced F hom
  let B := fun t => π (S t)
  have a : Transition G S (atDegree k) Q X π :=
    ⟨onto,Reduce.restricted hom inj faith,Reduce.table X B,⟨rfl,Reduce.table_perm _ _⟩,
      Reduce.table_action _ _⟩
  refine ⟨l,Q,X,π,a,descend (D:=D) onto c on ?_⟩
  intro x hx e
  apply w x hx
  rw [← link,e,hom.one]

theorem degree (j : Reduce.Separating G S k) (h : Occurs G D)
    (min : Series.Minimum D.group d) : d ≤ k := by
  obtain ⟨_,_,_,_,w,a⟩ := (seen_iff j).mpr h
  exact a.degree min w.faithful

theorem Lists.fit (a : Lists G ys zs) (j : Reduce.Separating G S k)
    (m : u₀ ∈ ys ∨ u₀ ∈ zs) : u₀.degree ≤ k := by
  apply degree j _ u₀.minimum
  exact m.elim (fun h => (a.first h).1) (fun h => (a.second h).1)

end

section
variable {S : Fin 2 → Fin n} {Y : Fin b → Fin n → Fin m}

/-! ## The free diameter parameter depends exactly on the first model list -/

def Within (ys : List Fee) (Δ : Nat) :=
  2 ≤ Δ ∧ ∀ e ∈ ys, CosetWords.diam e.model.group ≤ Δ

theorem Lists.diameter (a : Lists G ys zs) (j : Reduce.Separating G S k)
    (h : AllTables.Majorant G S k Δ) : Within ys Δ := by
  refine ⟨h.1,?_⟩
  intro e mem
  obtain ⟨occ,low,F,alt⟩ := a.first mem
  obtain ⟨_,_,X,p,w,_,_,chain,ep⟩ := (seen_iff j).mpr occ
  exact h.2 X p w chain ep low alt

theorem Lists.majorant (a : Lists G ys zs) (h : Within ys Δ) (S : Fin 2 → Fin n) (k) :
    AllTables.Majorant G S k Δ := by
  refine ⟨h.1,?_⟩
  intro m r T F p tr H l d Q f J chain ep low alt
  let D : Model := ⟨l,Q,Factors.alternating_simple (Nat.le_trans (by decide : 5 ≤ 10) low) alt⟩
  have occ : Occurs T D := ⟨H,f,chain,ep⟩
  obtain ⟨e,mem,link⟩ := a.complete (occ.quotient tr.onto)
  have w := link.symm.alt (d:=d) ⟨J,alt⟩
  rcases mem with y|z
  · obtain ⟨U,u⟩ := w
    rw [AllTables.same alt u]
    exact h.2 _ y
  exact ((a.second z).2 d low w).elim

theorem Lists.iff (a : Lists G ys zs) (j : Reduce.Separating G S k) :
    AllTables.Majorant G S k Δ ↔ Within ys Δ :=
  ⟨a.diameter j,fun h => a.majorant h _ _⟩

end

end SWP.ModelList
