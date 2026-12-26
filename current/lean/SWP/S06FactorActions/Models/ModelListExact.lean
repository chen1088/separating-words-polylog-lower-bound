import SWP.S07OrbitRouting.Tags.CatalogueList

/-! # A finite normal closure inside one step of an arbitrary subnormal chain -/

namespace SWP.ModelList
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Model)
open SWP.OrbitBudget (Fee Event Different)
open SWP.Subnormal (Chain Exact)
open SWP.Powers (Span word_in in_span span_subgroup)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.SimpleQuotients (Epi)
variable {a b c d e f i j k l m n q r s t u v K L M : Nat} {G : FinGroup n} {T : FinGroup m}
  {Q : FinGroup l} {H J U V : Fin n → Prop} {g x : Fin n} {D E : Model} {p : Fin n → Fin m}
  {A : Fin m → Fin n}

/-- Only the ambient subgroup of conjugators needs a membership test.
Neither the given overgroup nor the lower term needs to be decidable. -/
theorem close [DecidablePred U] (group : FiniteSubgroup G U)
    (norm : NormalIn G H J) (sub : ∀ x, U x → H x)
    (inside : ∀ i, U (A i)) (below : ∀ i, J (A i)) :
    ∃ V : Fin n → Prop, ∃ _ : DecidablePred V,
      NormalIn G U V ∧ (∀ x, V x → J x) ∧ ∀ i, V (A i) := by
  obtain ⟨P⟩ := Gain.pairs n m
  let select (x : Fin n) := if U x then x else G.one
  have use (x) : U (select x) := by
    unfold select
    split
    · assumption
    exact group.1
  let R (i) := conjugate G (select (P.left i)) (A (P.right i))
  let V := Span G R
  have h := span_subgroup G R
  have mem (x) (hx : U x) (i) : V (conjugate G x (A i)) := by
    have w := in_span G R (Extract.pack x i)
    unfold R select at w
    rw [P.fst,P.snd,ite_eq_left hx] at w
    exact w
  refine ⟨V,Minimal.spanDec _ _,⟨h,?_,?_⟩,?_,?_⟩
  · rintro _ ⟨w,rfl⟩
    exact word_in group (S:=R) (fun i =>
      (normal_self group).stable _ (use _) _ (inside _)) w
  · intro g hg y hy
    have hom : Hom G Whole G (conjugate G g) := fun _ _ _ _ => conjugate_product _ _ _ _
    have pre := Schedule.preimage (whole_subgroup _) hom h
    have letter (i) : Whole (R i) ∧ V (conjugate G g (R i)) := by
      refine ⟨trivial,?_⟩
      unfold R
      rw [← conjugate_mul]
      exact mem _ (group.2.1 _ _ hg (use _)) _
    obtain ⟨w,rfl⟩ := hy
    exact (word_in pre letter w).2
  · rintro _ ⟨w,rfl⟩
    exact word_in norm.group (S:=R) (fun i =>
      norm.stable _ (sub _ (use _)) _ (below _)) w
  intro i
  have e := mem _ group.1 i
  rw [conjugate_one] at e
  exact e

/-! ## A subnormal quotient admits a decidable subnormal domain -/

theorem trim (chain : Chain G Whole H) (mem : ∀ i, H (A i)) :
    ∃ V : Fin n → Prop, ∃ _ : DecidablePred V,
      Chain G Whole V ∧ (∀ x, V x → H x) ∧ ∀ i, V (A i) := by
  induction chain with
  | top =>
    exact ⟨Whole,inferInstance,.top,fun _ _ => trivial,mem⟩
  | step _ norm ih =>
    obtain ⟨U,du,h,sub,a⟩ := ih (fun i => norm.sub _ (mem i))
    let _ := du
    obtain ⟨V,dv,v,s,b⟩ := close (h.group (whole_subgroup _)) norm sub a mem
    exact ⟨V,dv,h.step v,s,b⟩

theorem restrict (chain : Chain G Whole H) (ep : Onto G H T p) :
    ∃ V : Fin n → Prop, ∃ _ : DecidablePred V,
      Chain G Whole V ∧ (∀ x, V x → H x) ∧ Onto G V T p := by
  obtain ⟨a,f⟩ := CosetWords.finite_selection (fun y x => H x ∧ p x = y) ep.surj
  obtain ⟨V,t,h,sub,m⟩ := trim (A:=a) chain (fun i => (f i).1)
  exact ⟨V,t,h,sub,fun x y hx hy => ep.mul x y (sub _ hx) (sub _ hy),
    fun y => ⟨a y,m y,(f y).2⟩⟩

def Occurs (G : FinGroup n) (D : Model) :=
  ∃ H p, Chain G Whole H ∧ Onto G H D.group p

theorem event (h : Occurs G D) {d} (r : Series.Minimum D.group d) :
    ∃ e : Event n, OrbitBudget.Valid G e ∧ e.fee = ⟨D,d,r⟩ := by
  obtain ⟨_,p,chain,ep⟩ := h
  obtain ⟨V,test,c,_,on⟩ := restrict chain ep
  exact ⟨⟨⟨D,d,r⟩,V,fun _ => False,test⟩,
    ⟨c,fun _ h => False.elim h,p,on,fun _ h => False.elim h⟩,rfl⟩

theorem occurs {e : Event n} (ok : OrbitBudget.Valid G e) : Occurs G e.fee.model := by
  obtain ⟨chain,_,p,ep,_⟩ := ok
  exact ⟨_,p,chain,ep⟩

theorem Occurs.degree {U : Support.Action G k}
    (h : Occurs G D) (μ : Series.Minimum D.group d) (faith : Faithful U Whole) : d ≤ k := by
  obtain ⟨_,_,chain,ep⟩ := h
  obtain ⟨_,test,c,_,on⟩ := restrict chain ep
  let _ := test
  exact ModelBounds.degree_bound (a:=⟨D,d,μ⟩) (c.group (whole_subgroup _))
    (fun x _ => faith x trivial) on

/-! ## Comparing simple models without equality of group structures -/

def Equivalent (D E : Model) := ∃ f, Epi D.group E.group f

theorem Equivalent.refl (D : Model) : Equivalent D D :=
  ⟨id,fun _ _ => rfl,fun x => ⟨x,rfl⟩⟩

theorem Equivalent.trans {F : Model} (a : Equivalent D E) (b : Equivalent E F) :
    Equivalent D F := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,e⟩ := b
  refine ⟨fun x => g (f x),fun x y => (congrArg g (h.map_mul x y)).trans (e.map_mul _ _),?_⟩
  intro z
  obtain ⟨y,rfl⟩ := e.onto z
  obtain ⟨x,rfl⟩ := h.onto y
  exact ⟨x,rfl⟩

theorem Equivalent.symm (a : Equivalent D E) : Equivalent E D := by
  obtain ⟨f,e⟩ := a
  have onto : Onto D.group Whole D.group id :=
    ⟨fun _ _ _ _ => rfl,fun x => ⟨_,trivial,rfl⟩⟩
  obtain ⟨g,h,_⟩ := (Schedule.whole e).descend onto
    (fun x _ hx => OrbitBudget.kernel_trivial D.simple.2 (Catalogue.live E.simple) e x hx)
  refine ⟨g,fun x y => h.mul x y trivial trivial,?_⟩
  intro z
  obtain ⟨y,_,rfl⟩ := h.surj z
  exact ⟨_,rfl⟩

theorem degree_lift (ep : Epi G T p) (h : Section.Degree T d) : Section.Degree G d := by
  obtain ⟨big,A,y,i,mv⟩ := h
  obtain ⟨x,rfl⟩ := ep.onto y
  let W : Support.Action G d :=
    ⟨fun g => A.act (p g),fun j => by rw [ep.one,A.one],
      fun a b j => by rw [ep.map_mul,A.mul]⟩
  exact ⟨big,W,x,i,mv⟩

theorem Equivalent.degree {c d} (a : Equivalent D E)
    (u : Series.Minimum D.group c) (v : Series.Minimum E.group d) : c = d := by
  obtain ⟨_,p⟩ := a.symm
  obtain ⟨_,q⟩ := a
  exact Nat.le_antisymm (u.2 _ (degree_lift q v.1)) (v.2 _ (degree_lift p u.1))

theorem Equivalent.present {xs : List Model} (a : Equivalent D E) (mem : E ∈ xs) :
    Termination.Represented D.group xs := by
  obtain ⟨f,p⟩ := a
  exact ⟨E,mem,f,p,OrbitBudget.kernel_trivial D.simple.2 (Catalogue.live E.simple) p⟩

section

/-! ## Simple sections of an extension are precisely the simple sections of its two parts -/

theorem Occurs.quotient (ep : Epi G T p) (h : Occurs T D) : Occurs G D := by
  obtain ⟨H,q,ch,a⟩ := h
  refine ⟨_,fun x => q (p x),Termination.pull_chain ep ch,?_,?_⟩
  · intro x y hx hy
    rw [ep.map_mul,a.mul _ _ hx hy]
  intro z
  obtain ⟨y,hy,rfl⟩ := a.surj z
  obtain ⟨x,rfl⟩ := ep.onto y
  exact ⟨x,hy,rfl⟩

variable {inc : Fin l → Fin n} {back : Fin n → Fin l}

theorem normal_image (e : Exact G T Q p inc back) :
    Chain G Whole (SimpleQuotients.Image inc Whole) := by
  have c : Chain G Whole (fun x => p x = T.one) :=
    .step .top (Projective.whole_normal e.epi.ker)
  apply c.change (whole_subgroup G)
  intro x
  constructor
  · rintro ⟨z,_,rfl⟩
    exact e.num.valid z
  intro eq
  exact ⟨back x,trivial,e.num.decode _ eq⟩

theorem Occurs.subgroup (e : Exact G T Q p inc back) (h : Occurs Q D) : Occurs G D := by
  obtain ⟨H,q,ch,a⟩ := h
  have hom : Hom Q Whole G inc := fun x y _ _ => e.inc x y
  have c := (normal_image e).trans (ch.map (whole_subgroup Q) hom)
  refine ⟨_,fun x => q (back x),c,?_,?_⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    rw [← e.inc,e.num.encode,e.num.encode,e.num.encode,a.mul _ _ hx hy]
  intro z
  obtain ⟨x,hx,rfl⟩ := a.surj z
  exact ⟨inc x,⟨x,hx,rfl⟩,congrArg q (e.num.encode _)⟩

theorem split (e : Exact G T Q p inc back) :
    Occurs G D ↔ Occurs T D ∨ Occurs Q D := by
  refine ⟨?_,fun h => h.elim (Occurs.quotient e.epi) (Occurs.subgroup e)⟩
  intro h
  obtain ⟨d,min⟩ := Degree.least (Catalogue.live D.simple)
  obtain ⟨a,v,w⟩ := event h min.minimum
  have eq : a.fee.model = D := congrArg Fee.model w
  rw [← eq]
  rcases OrbitBudget.exact_choice e a v with h|h
  · exact .inl (occurs h)
  exact .inr (occurs h)

theorem simple (simple : Powers.Simple G) (h : Occurs G D) :
    ∃ f, Epi G D.group f := by
  obtain ⟨d,min⟩ := Degree.least (Catalogue.live D.simple)
  obtain ⟨a,v,w⟩ := event h min.minimum
  obtain ⟨f,ep,_⟩ := v.epi simple
  have eq : a.fee.model = D := congrArg Fee.model w
  rw [← eq]
  exact ⟨f,ep⟩

end

section

/-! ## A complete list of actual nonabelian simple factors from any composition series -/

theorem self (D : Model) : Occurs D.group D :=
  ⟨Whole,id,.top,fun _ _ _ _ => rfl,fun x => ⟨x,trivial,rfl⟩⟩

theorem nonabelian (h : Occurs G D) : ∃ x y, G.mul x y ≠ G.mul y x := by
  obtain ⟨_,p,_,ep⟩ := h
  obtain ⟨a,b,ne⟩ := D.simple.1
  obtain ⟨x,hx,rfl⟩ := ep.surj a
  obtain ⟨y,hy,rfl⟩ := ep.surj b
  exact ⟨x,y,fun e => ne ((ep.mul _ _ hx hy).symm.trans
    ((congrArg p e).trans (ep.mul _ _ hy hx)))⟩

def Included (D : Model) (xs : List Fee) := ∃ e ∈ xs, Equivalent D e.model

structure Roster (G : FinGroup n) (xs : List Fee) : Prop where
  sound : ∀ e ∈ xs, Occurs G e.model
  complete : ∀ D, Occurs G D → Included D xs

variable {xs ys : List Fee}

theorem none (comm : Powers.Abelian G) : Roster G [] := by
  refine ⟨fun _ h => (List.not_mem_nil h).elim,?_⟩
  intro D h
  obtain ⟨x,y,ne⟩ := nonabelian h
  exact (ne (comm _ _)).elim

theorem singleton (D : Model) (min : Series.Minimum D.group d) :
    Roster D.group [⟨D,d,min⟩] := by
  refine ⟨?_,fun E h => ⟨_,.head _,Equivalent.symm (D:=D) (simple D.simple.2 h)⟩⟩
  intro e m
  cases m with
  | head => exact self D
  | tail _ h => cases h

theorem join {inc : Fin l → Fin n} {back : Fin n → Fin l}
    (ex : Exact G T Q p inc back) (up : Roster T xs) (low : Roster Q ys) :
    Roster G (xs ++ ys) := by
  constructor
  · intro e m
    rcases List.mem_append.mp m with h|h
    · exact (up.sound _ h).quotient ex.epi
    exact (low.sound _ h).subgroup ex
  intro D h
  rcases (split ex).mp h with h | h
  · obtain ⟨e,m,a⟩ := up.complete _ h
    exact ⟨e,Sampling.mem_append_left m _,a⟩
  obtain ⟨e,m,a⟩ := low.complete _ h
  exact ⟨e,Sampling.mem_append_right _ m,a⟩

theorem roster (s : Series.Length G k) : ∃ xs : List Fee, Roster G xs ∧ xs.length ≤ k := by
  induction s with
  | @unit _ G all => exact ⟨[],none (fun x y => (all _).trans (all _).symm),Nat.le_refl _⟩
  | @simple _ G hs l =>
    rcases casesOf (fun x => ∃ y, G.mul x y ≠ G.mul y x) with live|comm
    · let D : Model := ⟨_,G,live,hs⟩
      obtain ⟨d,least⟩ := Degree.least l
      exact ⟨_,singleton D least.minimum,Nat.le_refl _⟩
    have ab : Powers.Abelian G :=
      fun x y => Decidable.byContradiction (fun ne => comm x ⟨y,ne⟩)
    exact ⟨[],none ab,Nat.zero_le _⟩
  | step ex _ _ u v =>
    obtain ⟨xs,a,h⟩ := u
    obtain ⟨ys,b,e⟩ := v
    exact ⟨_,join ex a b,by rw [List.length_append];exact Nat.add_le_add h e⟩

end

section
variable {xs ys : List Fee} {u₀ v₀ : Fee}

/-! ## Finite decisions for isomorphism classes of simple models -/

theorem search {X : Type} (xs : List X) (P : X → Prop) (dec : ∀ x, P x ∨ ¬P x) :
    (∃ x ∈ xs, P x) ∨ ∀ x ∈ xs, ¬P x := by
  induction xs with
  | nil => exact .inr (fun _ h => (List.not_mem_nil h).elim)
  | cons x xs ih =>
    rcases dec x with a|a
    · exact .inl ⟨_,.head _,a⟩
    rcases ih with ⟨y,m,h⟩|h
    · exact .inl ⟨_,.tail _ m,h⟩
    apply Or.inr
    intro y m
    cases m with
    | head => exact a
    | tail _ m => exact h _ m

theorem compare (D E : Model) : Equivalent D E ∨ Different D E := by
  let P := fun f => Onto D.group Whole E.group f
  let test := fun f => @Decidable.em (P f) (Schedule.ontoDec _ _ _ _)
  rcases search (Catalog.vectors (Catalog.points E.size) D.size) P test with ⟨f,_,h⟩|no
  · refine .inl ⟨f,fun x y => h.mul x y trivial trivial,?_⟩
    intro z
    obtain ⟨x,_,rfl⟩ := h.surj z
    exact ⟨x,rfl⟩
  apply Or.inr
  rintro ⟨f,p⟩
  obtain ⟨g,m,h⟩ := Catalog.vector Catalog.point f
  apply no g m
  have ep : Onto D.group Whole E.group f :=
    ⟨fun x y _ _ => p.map_mul x y,fun z => (Schedule.whole p).onto z trivial⟩
  exact Catalogue.transport (D:=E) ep h

theorem included_cases (D : Model) (xs : List Fee) : Included D xs ∨ ¬Included D xs := by
  rcases search xs (fun e => Equivalent D e.model) (fun _ => compare _ _) with a|h
  · exact .inl a
  exact .inr (fun ⟨_,m,w⟩ => h _ m w)

theorem Included.replace (a : Included E xs) (e : Equivalent D E) : Included D xs := by
  obtain ⟨x,m,f⟩ := a
  exact ⟨x,m,e.trans f⟩

theorem Included.left (a : Included D xs) (e : Fee) : Included D (e::xs) := by
  obtain ⟨x,m,f⟩ := a
  exact ⟨x,.tail _ m,f⟩

theorem Included.total (a : Included D xs) (h : ∀ e ∈ xs, Included e.model ys) :
    Included D ys := by
  obtain ⟨x,m,f⟩ := a
  exact (h _ m).replace f

/-! ## Discard duplicate factors while retaining actual representatives -/

def Distinct : List Fee → Prop
  | [] => True
  | e::xs => ¬Included e.model xs ∧ Distinct xs

theorem remove (xs : List Fee) : ∃ ys : List Fee, ys.length ≤ xs.length ∧
    Distinct ys ∧ (∀ y ∈ ys, y ∈ xs) ∧ ∀ x ∈ xs, Included x.model ys := by
  induction xs with
  | nil => exact ⟨[],Nat.le_refl _,trivial,fun _ h => h,fun _ h => (List.not_mem_nil h).elim⟩
  | cons x xs ih =>
    obtain ⟨ys,h,d,m,c⟩ := ih
    rcases included_cases x.model ys with a|a
    · refine ⟨ys,Nat.le.step h,d,fun y u => .tail _ (m y u),?_⟩
      intro z v
      cases v with
      | head => exact a
      | tail _ w => exact c _ w
    refine ⟨x::ys,Nat.succ_le_succ h,⟨a,d⟩,?_,?_⟩
    · intro y u
      cases u with
      | head => exact .head _
      | tail _ w => exact .tail _ (m _ w)
    intro y u
    cases u with
    | head => exact ⟨_,.head _,Equivalent.refl _⟩
    | tail _ w => exact (c _ w).left _

theorem Distinct.unique (h : Distinct xs) (a : u₀ ∈ xs) (b : v₀ ∈ xs)
    (e : Equivalent u₀.model v₀.model) : u₀ = v₀ := by
  induction xs with
  | nil => cases a
  | cons y ys ih =>
    cases a with
    | head =>
      cases b with
      | head => rfl
      | tail _ mem => exact (h.1 ⟨_,mem,e⟩).elim
    | tail _ mem =>
      cases b with
      | head => exact (h.1 ⟨_,mem,e.symm⟩).elim
      | tail _ m => exact ih h.2 mem m

theorem representatives (series : Series.Length G k) :
    ∃ xs, Roster G xs ∧ Distinct xs ∧ xs.length ≤ k := by
  obtain ⟨xs,a,le⟩ := roster series
  obtain ⟨ys,h,d,m,c⟩ := remove xs
  exact ⟨ys,⟨fun _ mem => a.sound _ (m _ mem),fun D w =>
    (a.complete D w).total c⟩,d,Nat.le_trans h le⟩

/-! ## Count the distinct models at a given degree scale -/

theorem Distinct.index (h : Distinct xs) :
    ∃ f : Fin xs.length → Fee, (∀ i, f i ∈ xs) ∧
      ∀ i j, Equivalent (f i).model (f j).model → i = j := by
  induction xs with
  | nil => exact ⟨Fin.elim0,fun x => Fin.elim0 x,fun x => Fin.elim0 x⟩
  | cons x xs ih =>
    obtain ⟨f,mem,inj⟩ := ih h.2
    let g := Catalog.snoc f x
    have last : g (Fin.last _) = x := dite_eq_right (Nat.lt_irrefl _)
    have left (i : Fin xs.length) : g i.castSucc = f i := dite_eq_left i.isLt
    refine ⟨g,?_,?_⟩
    · intro i
      rcases Coord.split i with rfl|⟨j,rfl⟩
      · rw [last];exact .head _
      rw [left];exact .tail _ (mem _)
    intro i j e
    rcases Coord.split i with rfl|⟨i,rfl⟩ <;> rcases Coord.split j with rfl|⟨j,rfl⟩
    · rfl
    · rw [last,left] at e
      exact (h.1 ⟨_,mem j,e⟩).elim
    · rw [last,left] at e
      exact (h.1 ⟨_,mem i,e.symm⟩).elim
    rw [left,left] at e
    exact congrArg Fin.castSucc (inj _ _ e)

theorem Distinct.polynomial {F : Degree.Family} {Alt : ModelBounds.AltFamily}
    (h : Distinct xs) (classify : ModelBounds.ListInput F Alt M L)
    (degree : Degree.DegreeInput F K) (big : 2 ≤ b)
    (cap : ∀ e ∈ xs, e.degree ≤ b) :
    xs.length ≤ b^((K+1)+(K+1)+M) := by
  obtain ⟨f,m,inj⟩ := h.index
  exact ModelBounds.models classify degree big f (fun i => cap _ (m i))
    (fun i j ne e => ne (inj i j e))

end

end SWP.ModelList
