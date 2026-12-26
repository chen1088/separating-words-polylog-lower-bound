import SWP.S06FactorActions.Schedules.Series

/-! # Primitive constituents along a maximal chain of block systems -/

namespace SWP.Layers

open SWP.PositiveWalk SWP.Counting SWP.Subnormal
open SWP.Section (Numbering number subgroup)
open SWP.Support (Action)
open SWP.Blocks (Map)
open SWP.CosetWords (Whole whole_subgroup)
variable {n m l a d r b : Nat} {G : FinGroup n} {T : FinGroup m} {V : FinGroup l} {U : Action G r}
  {A : Action G a} {B : Action G d} {p : Map A B} {z : Fin d} {C : Action T (p.size z)}
  {ψ : Fin n → Fin m} {π : Fin b → Fin l → Fin n}

structure Model (p : Map A B) (z : Fin d) (C : Action T (p.size z)) (ψ : Fin n → Fin m) : Prop where
  onto : Onto G (Stab B Whole z) T ψ
  faith : Faithful C Whole
  points : ∃ (e : Fin (p.size z) → Fin a) (c : Fin a → Fin (p.size z)),
    Numbering (fun i => p.atBlock i = z) e c ∧
    ∀ g, B.act g z = z → ∀ i, e (C.act (ψ g) i) = A.act g (e i)

theorem model (p : Map A B) (z : Fin d) :
    ∃ m, ∃ T : FinGroup m, ∃ C : Action T (p.size z), ∃ ψ, Model p z C ψ := by
  obtain ⟨H,f,d,u,hom⟩ := subgroup (stabilizer B (whole_subgroup G) z)
  obtain ⟨y,hy⟩ := p.onto z
  obtain ⟨e,c,v⟩ := number (fun x => p.atBlock x = z) hy
  let act := fun g j => c (A.act (f g) (e j))
  have moves (g j) : e (act g j) = A.act (f g) (e j) :=
    v.decode _ (p.acts (v.valid j) (u.valid g).2)
  have one (j) : act H.one j = j := by
    apply v.inj
    rw [moves,hom.one,A.one]
  have mul (g a j) : act (H.mul g a) j = act g (act a j) := by
    apply v.inj
    rw [moves,moves,moves,hom,A.mul]
  let F : Action H (p.size z) := ⟨act,one,mul⟩
  obtain ⟨m,q,s,h⟩ := Split.classes (Split.agreement F) (Series.pos H)
  have ep := Split.induced_onto h
  refine ⟨m,_,Split.induced h,fun x => q (d x),
    ⟨⟨?_,?_⟩,Split.induced_faithful h,e,c,v,?_⟩⟩
  · intro g x hg hx
    have eq : d (G.mul g x) = H.mul (d g) (d x) := by
      apply u.inj
      have mem := (stabilizer B (whole_subgroup G) z).2.1 _ _ hg hx
      rw [u.decode _ mem,hom,u.decode _ hg,u.decode _ hx]
    exact (congrArg q eq).trans (ep.map_mul _ _)
  · intro t
    obtain ⟨x,rfl⟩ := ep.onto t
    exact ⟨f x,u.valid x,congrArg q (u.encode x)⟩
  · intro g hg i
    have eq := Split.reduce h (d g) i
    exact (congrArg e eq).trans ((moves _ i).trans
      (congrArg (fun x => A.act x (e i)) (u.decode g ⟨trivial,hg⟩)))

theorem Model.kernel (h : Model p z C ψ) {g} (hg : B.act g z = z) :
    ψ g = T.one ↔ ∀ x, p.atBlock x = z → A.act g x = x := by
  obtain ⟨e,c,v,law⟩ := h.points
  constructor
  · intro eq x hx
    have t := law g hg (c x)
    rw [eq,C.one,v.decode _ hx] at t
    exact t.symm
  · intro fix
    apply h.faith _ trivial
    intro i
    apply v.inj
    rw [law g hg,fix _ (v.valid i)]

theorem Model.transitive (h : Model p z C ψ) (prim : Blocks.PrimitiveAt p z) :
    Blocks.Transitive C := by
  obtain ⟨e,c,v,law⟩ := h.points
  intro x y
  obtain ⟨g,hg,eq⟩ := prim.1 _ _ (v.valid x) (v.valid y)
  exact ⟨ψ g,v.inj _ _ ((law _ hg x).trans eq)⟩

theorem Model.primitive (h : Model p z C ψ) (prim : Blocks.PrimitiveAt p z) :
    Split.Primitive C := by
  obtain ⟨e,c,v,law⟩ := h.points
  intro b D w big lt
  let R := fun x y => w.atBlock (c x) = w.atBlock (c y)
  have inv : Blocks.LocalPartition p z R := by
    refine ⟨fun x y => Decidable.em _,fun _ _ => rfl,fun _ _ _ _ => Eq.symm,
      fun _ _ _ _ _ _ => Eq.trans,?_⟩
    intro g hg x y hx hy rel
    have goes (i) (hi : p.atBlock i = z) : c (A.act g i) = C.act (ψ g) (c i) := by
      apply v.inj
      rw [law g hg,v.decode _ hi,v.decode _ (p.acts hi hg)]
    unfold R at rel ⊢
    rw [goes x hx,goes y hy,w.equiv,w.equiv,rel]
  have via (x y) : w.atBlock x = w.atBlock y → R (e x) (e y) := by
    unfold R; rw [v.encode,v.encode]; exact id
  rcases prim.2 R inv with low | high
  · have le := Section.card_inj (H:=Whole) (B:=Whole) w.atBlock (fun _ _ => trivial)
      (fun i j _ _ eq => v.inj i j (low _ _ (v.valid i) (v.valid j) (via i j eq)))
    rw [card_full (P:=Whole) (fun _ => trivial),card_full (P:=Whole) (fun _ => trivial)] at le
    exact Nat.not_lt_of_ge le lt
  · let x : Fin b := ⟨0,Nat.lt_trans (by decide) big⟩
    let y : Fin b := ⟨1,big⟩
    obtain ⟨i,hi⟩ := w.onto x
    obtain ⟨j,hj⟩ := w.onto y
    have eq := high _ _ (v.valid i) (v.valid j)
    unfold R at eq
    rw [v.encode,v.encode,hi,hj] at eq
    exact Nat.zero_ne_one (congrArg Fin.val eq)

def Fixes (B : Action G d) (π : Fin b → Fin l → Fin n) :=
  ∀ i x, Outer.Kernel B (π i x)

theorem transport (tr : Blocks.Transitive B) (h : Model p z C ψ)
    (pow : Power V G π) (fix : Fixes B π) :
    ∃ ρ : Fin (b*d) → Fin l → Fin m, (∀ j, Projection V T (ρ j)) ∧
      ∀ x, Kernel T ρ x → ∀ i, Outer.Kernel A (π i x) := by
  obtain ⟨g,go⟩ := CosetWords.finite_selection (fun w g => B.act g w = z) (fun w => tr w z)
  obtain ⟨f,onto⟩ := grid b d
  let t := fun i w x => conjugate G (g w) (π i x)
  have stays (i w x) : B.act (t i w x) z = z :=
    ((Split.kernel_normal B).2 _ _).mpr (fix i x) z
  let ρ := fun j x => ψ (t (f j).1 (f j).2 x)
  refine ⟨ρ,fun j => ((pow.proj _).conj _).post (stabilizer B (whole_subgroup G) z)
    (fun x => ⟨trivial,stays _ _ x⟩) h.onto,?_⟩
  intro x hx i y
  obtain ⟨j,eq⟩ := onto i (p.atBlock y)
  have killed : ψ (t (f j).1 (f j).2 x) = T.one := hx j
  rw [eq] at killed
  have fixed := (h.kernel (stays i (p.atBlock y) x)).mp killed
  have e := fixed _ (p.acts (x:=y) rfl (go (p.atBlock y)))
  unfold t conjugate at e
  rw [A.mul,A.undo,A.mul] at e
  exact A.inj _ _ _ e

section

variable {f : Map U A} {x : Fin r} {c : Fin r → Fin r}

theorem encode {R : Fin r → Fin r → Prop} (h : Blocks.Invariant U R) :
    ∃ c ∈ Catalog.vectors (Catalog.points r) r, ∀ i j, c i = c j ↔ R i j := by
  have pick (i) : ∃ y, R i y ∧ ∀ z, R i z → y.val ≤ z.val := by
    obtain ⟨y,hy,_,min⟩ := Minimal.choose_least (R i) Fin.val (h.test i)
      (Catalog.points r) (h.refl i)
    exact ⟨y,hy,fun z => min _ (Catalog.point z)⟩
  obtain ⟨u,m⟩ := CosetWords.finite_selection _ pick
  obtain ⟨c,hc,e⟩ := Catalog.vector Catalog.point u
  refine ⟨c,hc,?_⟩
  intro i j
  rw [e,e]
  constructor
  · intro eq
    exact h.trans _ _ _ (eq ▸ (m i).1 : R i (u j)) (h.symm _ _ (m j).1)
  · intro rel
    exact Fin.ext (Nat.le_antisymm ((m i).2 _ (h.trans _ _ _ rel (m j).1))
      ((m j).2 _ (h.trans _ _ _ (h.symm _ _ rel) (m i).1)))

def Coarser (f : Map U A) (x : Fin r) (c : Fin r → Fin r) :=
  (∀ g i j, c i = c j → c (U.act g i) = c (U.act g j)) ∧
  (∀ i j, f.atBlock i = f.atBlock j → c i = c j) ∧
  ¬∀ y, c x = c y → f.atBlock x = f.atBlock y

theorem Coarser.inv (h : Coarser f x c) : Blocks.Invariant U (fun i j => c i = c j) :=
  ⟨fun _ _ => Decidable.em _,fun _ => rfl,fun _ _ => Eq.symm,fun _ _ _ => Eq.trans,h.1⟩

def size (x : Fin r) (c : Fin r → Fin r) := coreCard (fun i => c x = c i)

theorem exists_coarser (f : Map U A) (x : Fin r) (big : 1 < a) :
    ∃ c, Coarser f x c ∧ ∀ d ∈ Catalog.vectors (Catalog.points r) r,
      Coarser f x d → size x c ≤ size x d := by
  have many : ¬∀ y, x = x → f.atBlock x = f.atBlock y := by
    intro all
    obtain ⟨i,hi⟩ := f.onto ⟨0,Nat.lt_trans (by decide) big⟩
    obtain ⟨j,hj⟩ := f.onto ⟨1,big⟩
    exact Nat.zero_ne_one (congrArg Fin.val
      (hi.symm.trans ((all i rfl).symm.trans ((all j rfl).trans hj))))
  have init : Coarser f x (fun _ => x) := ⟨fun _ _ _ _ => rfl,fun _ _ _ => rfl,many⟩
  obtain ⟨c,hc,_,low⟩ := Minimal.choose_least (Coarser f x) (size x)
    (fun _ => by unfold Coarser; exact Decidable.em _) (Catalog.vectors (Catalog.points r) r) init
  exact ⟨c,hc,low⟩

theorem minimal (tr : Blocks.Transitive U) (h : Coarser f x c)
    (best : ∀ d ∈ Catalog.vectors (Catalog.points r) r, Coarser f x d → size x c ≤ size x d)
    {R : Fin r → Fin r → Prop} (inv : Blocks.Invariant U R)
    (fine : ∀ i j, f.atBlock i = f.atBlock j → R i j)
    (coarse : ∀ i j, R i j → c i = c j) :
    (∀ i j, R i j → f.atBlock i = f.atBlock j) ∨ (∀ i j, c i = c j → R i j) := by
  obtain ⟨d,hd,eq⟩ := encode inv
  by_cases same : ∀ y, d x = d y → f.atBlock x = f.atBlock y
  · left
    intro i j ij
    obtain ⟨g,mv⟩ := tr i x
    have rel := inv.stable g i j ij
    rw [mv] at rel
    apply A.inj g
    rw [← f.equiv,← f.equiv,mv]
    exact same _ ((eq _ _).mpr rel)
  · right
    have cd : Coarser f x d := ⟨fun g i j e => (eq _ _).mpr
        (inv.stable g i j ((eq i j).mp e)),fun i j e => (eq i j).mpr (fine i j e),same⟩
    have sub (i) (e : d x = d i) : c x = c i := coarse x i ((eq x i).mp e)
    have fill := card_of_equal (P:=fun i => d x = d i) (Q:=fun i => c x = c i) sub
      (Nat.le_antisymm (card_mono sub) (best d hd cd))
    intro i j ij
    obtain ⟨g,mv⟩ := tr i x
    have rel := h.1 g i j ij
    rw [mv] at rel
    have t := (eq x _).mp (fill _ rel)
    rw [← mv] at t
    have u := inv.stable (G.inv g) _ _ t
    rwa [U.undo,U.undo] at u

end

section

variable {f : Map U A} {vs : List Nat}

theorem factor_map (f : Map U A) (q : Map U B)
    (sub : ∀ i j, f.atBlock i = f.atBlock j → q.atBlock i = q.atBlock j) :
    ∃ p : Map A B, ∀ i, p.atBlock (f.atBlock i) = q.atBlock i := by
  obtain ⟨s,sec⟩ := CosetWords.finite_selection _ f.onto
  let c := fun i => q.atBlock (s i)
  have law (i) : c (f.atBlock i) = q.atBlock i := sub _ _ (sec _)
  refine ⟨⟨c,?_,?_⟩,law⟩
  · intro z
    obtain ⟨x,rfl⟩ := q.onto z
    exact ⟨_,law x⟩
  · intro g i
    obtain ⟨x,rfl⟩ := f.onto i
    rw [← f.equiv,law,law,q.equiv]

theorem next (tr : Blocks.Transitive U) (f : Map U A) (x : Fin r) (big : 1 < a) :
    ∃ d, ∃ B : Action G d, ∃ p : Map A B,
      (∃ i j, i ≠ j ∧ p.atBlock i = p.atBlock j) ∧ Blocks.Adjacent f p ∧ d < a := by
  obtain ⟨c,h,best⟩ := exists_coarser f x big
  let R := fun i j => c i = c j
  obtain ⟨d,u,v,num⟩ := Split.classes (R:=R) ⟨h.inv.refl,h.inv.symm,h.inv.trans⟩
    (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)
  obtain ⟨B,q,eq⟩ := Split.quotient_action h.inv num
  obtain ⟨p,law⟩ := factor_map f q (fun i j ij => (eq _ _).mpr (h.2.1 i j ij))
  have split (i j) : p.atBlock (f.atBlock i) = p.atBlock (f.atBlock j) ↔ c i = c j := by
    rw [law,law]; exact eq _ _
  have proper : ∃ i j, i ≠ j ∧ p.atBlock i = p.atBlock j := by
    rcases casesOf (fun y => c x = c y ∧ f.atBlock x ≠ f.atBlock y) with ⟨y,t,e⟩ | none
    · exact ⟨_,_,e,(split x y).mpr t⟩
    · exact (h.2.2 (fun y e => (Decidable.em _).elim id (fun t => (none y ⟨e,t⟩).elim))).elim
  refine ⟨d,B,p,proper,?_,?_⟩
  · intro P inv fine coarse
    rcases minimal tr h best inv fine (fun i j t => (split i j).mp (coarse i j t)) with lo | hi
    · exact .inl lo
    · exact .inr (fun i j t => hi i j ((split _ _).mp t))
  · have pb := Nat.lt_of_le_of_lt (Nat.zero_le _) (q.atBlock x).isLt
    have le := Nat.mul_lt_mul_of_pos_left
      (Blocks.strict_step (f.transitive tr) p (q.atBlock x) proper) pb
    rwa [Nat.mul_one,p.count (f.transitive tr)] at le

theorem chain_exists (tr : Blocks.Transitive U) (pos : 0 < r) :
    ∃ B : Action G 1, ∃ f : Map U B, ∃ vs, Blocks.Chain U f vs [] := by
  suffices aux : ∀ k a, a ≤ k → ∀ {A : Action G a} {f : Map U A} {vs},
      Blocks.Chain U f vs [] → ∃ B : Action G 1, ∃ f : Map U B, ∃ vs, Blocks.Chain U f vs []
      from aux r r (Nat.le_refl _) .discrete
  let x : Fin r := ⟨0,pos⟩
  intro k
  induction k with
  | zero =>
    intro a le A f _ _
    exact (Nat.not_lt_of_ge le (Nat.lt_of_le_of_lt (Nat.zero_le _) (f.atBlock x).isLt)).elim
  | succ k ih =>
    intro a le A f vs h
    rcases Nat.lt_or_ge 1 a with gt | small
    · obtain ⟨d,B,p,proper,adj,lt⟩ := next tr f x gt
      exact ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt le))
        (.step h p (p.atBlock (f.atBlock x)) proper adj (.skip _))
    · have one : a = 1 := Nat.le_antisymm small
        (Nat.lt_of_le_of_lt (Nat.zero_le _) (f.atBlock x).isLt)
      subst a
      exact ⟨A,f,vs,h⟩

end

end SWP.Layers
