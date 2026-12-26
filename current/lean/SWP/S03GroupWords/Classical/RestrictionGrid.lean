import SWP.S03GroupWords.Classical.Constituent

/-! # Small supports and commuting elementary generators -/

namespace SWP.Restriction
open SWP.PositiveWalk SWP.Pairing
open SWP.Rank (Rows mv Independent tr zeros)
variable {R : Type} [Field R] {a b n d e k m s r : Nat} {G : FinGroup n} {U A P : Fin n → Prop}
  {g x y z t : Fin n}

section

abbrev Slot := Fin 7 × Fin 7

/- Each intermediate coordinate gives one presentation of the same
element as a commutator. Across different coordinates the factors commute. -/
set_option genInjectivity false in
structure Grid (G : FinGroup n) (U : Fin n → Prop) (t : Fin n) where
  l : Slot → Fin n
  r : Slot → Fin n
  left : ∀ i, U (l i)
  right : ∀ i, U (r i)
  lt : ∀ i, G.mul (l i) t = G.mul t (l i)
  rt : ∀ i, G.mul (r i) t = G.mul t (r i)
  diag : ∀ i, G.mul (l i) (r i) = G.mul t (G.mul (r i) (l i))
  off : ∀ i j, i ≠ j → G.mul (l i) (r j) = G.mul (r j) (l i)

variable {E : Fin n → Fin n → Prop}

structure Compatible (G : FinGroup n) (U : Fin n → Prop)
    (E : Fin n → Fin n → Prop) : Prop where
  refl : ∀ x, E x x
  symm : ∀ {x y}, E x y → E y x
  trans : ∀ {x y z}, E x y → E y z → E x z
  act : ∀ {g x y}, U g → U x → U y → (E (G.mul g x) (G.mul g y) ↔ E x y)

def Few (G : FinGroup n) (U : Fin n → Prop) (t : Fin n) (E : Fin n → Fin n → Prop) :=
  ∀ f : Fin 7 → Fin n, (∀ i, U (f i)) → (∀ i, ¬E (G.mul t (f i)) (f i)) →
    ∃ i j, i ≠ j ∧ E (f i) (f j)

theorem Grid.overlap (B : Grid G U t) (S : FiniteSubgroup G U)
    (C : Compatible G U E) (ht : U t) (few : Few G U t E)
    (hx : U x) (ne : ¬E (G.mul t x) x) :
    ∃ i j k, i ≠ k ∧ j ≠ k ∧ j ≠ i ∧
      E (G.mul (B.l i) x) (G.mul (B.l j) x) ∧
      E (G.mul (B.r i) x) (G.mul (B.r k) x) := by
  have moved : ∀ g, U g → G.mul g t = G.mul t g → ¬E (G.mul t (G.mul g x)) (G.mul g x) := by
    intro g hg eq h
    rw [← G.mul_assoc,← eq,G.mul_assoc] at h
    exact ne ((C.act hg (S.2.1 _ _ ht hx) hx).mp h)
  obtain ⟨f,hf⟩ := CosetWords.finite_selection (fun i (p : Slot) =>
    p.2 ≠ p.1 ∧ E (G.mul (B.l (i,p.1)) x) (G.mul (B.l (i,p.2)) x)) (by
      intro i
      obtain ⟨j,k,h,e⟩ := few (fun j => G.mul (B.l (i,j)) x)
        (fun j => S.2.1 _ _ (B.left _) hx) (fun j => moved _ (B.left _) (B.lt _))
      exact ⟨(j,k),Ne.symm h,e⟩)
  obtain ⟨i,j,h,e⟩ := few (fun i => G.mul (B.r (i,(f i).1)) x)
    (fun i => S.2.1 _ _ (B.right _) hx) (fun i => moved _ (B.right _) (B.rt _))
  exact ⟨(i,(f i).1),(i,(f i).2),(j,(f j).1),fun q => h (congrArg Prod.fst q),
    fun q => h (congrArg Prod.fst q),fun q => (hf i).1 (congrArg Prod.snd q),(hf i).2,e⟩

/-- If a class moved, its translates by the 49 left and right factors
would force the diagonal factors to commute on that class as well. -/
theorem Grid.fixes (B : Grid G U t) (S : FiniteSubgroup G U)
    (C : Compatible G U E) (ht : U t) (few : Few G U t E)
    (hx : U x) [Decidable (E (G.mul t x) x)] : E (G.mul t x) x := by
  apply Decidable.byContradiction
  intro ne
  obtain ⟨i,j,k,ik,jk,ji,L,D⟩ := B.overlap S C ht few hx ne
  have l := fun u => S.2.1 _ _ (B.left u) hx
  have r := fun u => S.2.1 _ _ (B.right u) hx
  have h := (C.act (B.left i) (r i) (r k)).mpr D
  rw [← G.mul_assoc _ (B.r k),B.off _ _ ik,G.mul_assoc] at h
  have jh := (C.act (B.left j) (r k) (r i)).mpr (C.symm D)
  rw [← G.mul_assoc,B.off _ _ jk,G.mul_assoc,← G.mul_assoc _ (B.r i),B.off _ _ ji,G.mul_assoc] at jh
  have z := C.trans h (C.trans ((C.act (B.right k) (l i) (l j)).mpr L)
    (C.trans jh ((C.act (B.right i) (l j) (l i)).mpr (C.symm L))))
  rw [← G.mul_assoc,B.diag,G.mul_assoc,G.mul_assoc,← G.mul_assoc,← B.rt,G.mul_assoc,
    ← G.mul_assoc t,← B.lt,G.mul_assoc] at z
  exact ne ((C.act (B.left i) (S.2.1 _ _ ht hx) hx).mp
    ((C.act (B.right i) (S.2.1 _ _ (B.left i) (S.2.1 _ _ ht hx)) (l i)).mp z))

end

/-! ## Finite decisions inside contradictions and closure under inversion -/

/-- A case split is constructive in a proof of False. -/
theorem split (D : Prop) (h : Decidable D → False) : False :=
  h (.isFalse (fun d => h (.isTrue d)))

theorem finite_cases {X : Fin a → Type} (h : ∀ i, (X i → False) → False)
    (k : (∀ i, X i) → False) : False := by
  induction a with
  | zero => exact k (fun i => Fin.elim0 i)
  | succ a ih =>
    apply h ⟨0,Nat.succ_pos a⟩
    intro x
    apply ih (X:=fun i => X i.succ) (fun i => h _)
    intro f
    apply k
    intro i
    match i with
    | ⟨0,_⟩ => exact x
    | ⟨i+1,h⟩ => exact f ⟨i,Nat.lt_of_succ_lt_succ h⟩

theorem decisions (D : Fin a → Fin b → Prop) (k : DecidableRel D → False) : False :=
  finite_cases (X:=fun i => ∀ j, Decidable (D i j))
    (fun i => finite_cases (X:=fun j => Decidable (D i j)) (fun j => split (D i j))) k

theorem cancel_steps (f : Fin n → Fin n) (inj : ∀ x y, f x = f y → x = y)
    (i : Nat) (x y) (eq : walk f x i = walk f y i) : x = y := by
  induction i with
  | zero => exact eq
  | succ i ih => exact ih (inj _ _ eq)

theorem monoid (one : U G.one) (mul : ∀ x y, U x → U y → U (G.mul x y)) :
    FiniteSubgroup G U := by
  refine ⟨one,mul,?_⟩
  intro x hx
  let f := G.mul x
  have inj : ∀ y z, f y = f z → y = z := by
    intro y z e
    have h := congrArg (G.mul (G.inv x)) e
    unfold f at h
    rwa [← G.mul_assoc,← G.mul_assoc,G.inv_mul,G.one_mul,G.one_mul] at h
  have e := periodic f G.one
  rw [Nat.add_comm,walk_add] at e
  have eq := cancel_steps f inj n _ _ e
  have all (i) : U (walk f G.one i) := by
    induction i with
    | zero => exact one
    | succ i ih => exact mul _ _ hx ih
  generalize h : period n = p at eq
  cases p with
  | zero => exact (Nat.ne_of_gt (period_pos n) h).elim
  | succ i =>
    have a := all i
    rwa [inj _ _ (eq.trans (G.mul_inv x).symm)] at a

section
open Rank (skip first)

/-! ## Forty-nine auxiliary coordinates away from the two given coordinates -/

theorem miss (p : Fin (a+1)) (i : Fin a) : skip p i ≠ p := by
  unfold skip
  by_cases h : i.succ = p
  · rw [ite_eq_left h,← h]
    exact fun q => Nat.ne_of_gt (Nat.succ_pos i.val) (congrArg Fin.val q.symm)
  · rw [ite_eq_right h]
    exact h

theorem inject (p : Fin (a+1)) (i j : Fin a) (h : skip p i = skip p j) : i = j := by
  unfold skip at h
  by_cases u : i.succ = p
  · rw [ite_eq_left u] at h
    by_cases v : j.succ = p
    · exact Fin.ext (Nat.succ.inj (congrArg Fin.val (u.trans v.symm)))
    rw [ite_eq_right v] at h
    exact False.elim (Nat.ne_of_gt (Nat.succ_pos j.val) (congrArg Fin.val h.symm))
  rw [ite_eq_right u] at h
  by_cases v : j.succ = p
  · rw [ite_eq_left v] at h
    exact False.elim (Nat.ne_of_gt (Nat.succ_pos i.val) (congrArg Fin.val h))
  rw [ite_eq_right v] at h
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))

theorem next_row (u : Slot) {a : Nat} (h : u.1.val < a) :
    7 * u.1.val + u.2.val < 7 * a :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left u.2.isLt (7*u.1.val)) (Nat.mul_le_mul_left 7 h)

def slot (u : Slot) : Fin 62 :=
  ⟨7*u.1.val+u.2.val,Nat.lt_of_lt_of_le (next_row u u.1.isLt) (by decide)⟩

theorem unique_slot (u v : Slot) (h : slot u = slot v) : u = v := by
  have eq : 7*u.1.val+u.2.val = 7*v.1.val+v.2.val := congrArg Fin.val h
  rcases Nat.lt_trichotomy u.1.val v.1.val with lt|e|gt
  · exact False.elim (Nat.ne_of_lt (Nat.lt_of_lt_of_le (next_row u lt) (Nat.le_add_right _ _)) eq)
  · rw [e] at eq
    exact Prod.ext (Fin.ext e) (Fin.ext (Nat.add_left_cancel eq))
  exact False.elim (Nat.ne_of_lt (Nat.lt_of_lt_of_le (next_row v gt) (Nat.le_add_right _ _)) eq.symm)

theorem slots {i j : Fin 64} (ne : i ≠ j) :
    ∃ q : Slot → Fin 64, (∀ u, Distinct i (q u) j) ∧ (∀ u v, u ≠ v → q u ≠ q v) := by
  obtain ⟨l,h⟩ := Rank.skip_all (Ne.symm ne)
  refine ⟨fun u => skip i (skip l (slot u)), ?_, ?_⟩
  · intro u
    refine ⟨Ne.symm (miss i _),ne,?_⟩
    intro eq
    exact miss l _ (inject i _ _ (eq.trans h.symm))
  exact fun u v h e => h (unique_slot u v (inject l _ _ (inject i _ _ e)))

end

section
variable {i j u v : Fin d} {α β : R} {H : Ambient G R d e}

/-! ## Commuting transvections in the paired blocks -/

theorem commute_moves (ju : j ≠ u) (vi : v ≠ i) (α β : R) (w : Vec R d) (p) :
    move i j α (move u v β w) p = move u v β (move i j α w) p := by
  by_cases pi : p = i
  · subst p
    by_cases h : i = u
    · subst u
      rw [at_row,at_row,at_row,at_row,away ju,away vi,add_assoc,add_assoc,add_comm (β*w v)]
    rw [at_row,away h,away ju,away h,at_row]
  by_cases pu : p = u
  · subst p
    rw [away pi,at_row,at_row,away pi,away vi]
  rw [away pi,away pu,away pu,away pi]

theorem commute (ju : j ≠ u) (vi : v ≠ i)
    (a : Elementary H i j α x) (b : Elementary H u v β y) :
    G.mul x y = G.mul y x := by
  apply H.faithful
  intro w
  have p := (H.mul x y w).trans ((a _).trans (block_congr i j α (b w)))
  have q := (H.mul y x w).trans ((b _).trans (block_congr u v β (a w)))
  exact p.trans (Same.trans (v:=block u v β (block i j α w)) ⟨commute_moves ju vi _ _ w.x,
    commute_moves (Ne.symm vi) (Ne.symm ju) _ _ w.y,fun _ => rfl⟩ q.symm)

theorem diagonal (h : Distinct i j u) (a : Elementary H i j α x)
    (b : Elementary H j u 1 y) (c : Elementary H i u α t) :
    G.mul x y = G.mul t (G.mul y x) := by
  rw [← Elementary.comm h a b c,SimpleQuotients.comm,conjugate,G.mul_assoc _ (G.inv y),
    ← G.mul_assoc (G.inv y),G.inv_mul,G.one_mul,G.mul_assoc _ (G.inv x),G.inv_mul,G.mul_one]

theorem select {X : Type} (D : Slot → X → Prop) (h : ∀ i, ∃ x, D i x) :
    ∃ f : Slot → X, ∀ i, D i (f i) := by
  obtain ⟨f,hf⟩ := CosetWords.finite_selection (fun i (p : Fin 7 → X) => ∀ j, D (i,j) (p j))
    (fun i => CosetWords.finite_selection (fun j => D (i,j)) (fun _ => h _))
  exact ⟨fun i => f i.1 i.2,fun i => hf i.1 i.2⟩

theorem grid {H : Ambient G R 64 e} {i j : Fin 64} (ne : i ≠ j)
    (avail : Available H Pairing.Prime) (gen : Generators H Pairing.Prime U) (a : Pairing.Prime α)
    (c : Elementary H i j α t) : Nonempty (Grid G U t) := by
  obtain ⟨q,hq,inj⟩ := slots ne
  obtain ⟨l,hl⟩ := select (fun u => Elementary H i (q u) α)
    (fun u => avail _ _ (hq u).ij _ a)
  obtain ⟨r,hr⟩ := select (fun u => Elementary H (q u) j 1)
    (fun u => avail _ _ (hq u).jl _ (prime R).one)
  exact ⟨⟨l,r,fun u => gen _ _ _ _ (hq u).ij a (hl u),
    fun u => gen _ _ _ _ (hq u).jl (prime R).one (hr u),
    fun u => commute (Ne.symm (hq u).ij) (Ne.symm ne) (hl u) c,
    fun u => commute (Ne.symm ne) (Ne.symm (hq u).jl) (hr u) c,
    fun u => diagonal (hq u) (hl u) (hr u) c,
    fun u v h => commute (inj _ _ h) (Ne.symm ne) (hl u) (hr v)⟩⟩

def Grid.conj (B : Grid G A t) (p) (h : ∀ x, A x → U (conjugate G p x)) :
    Grid G U (conjugate G p t) where
  l i := conjugate G p (B.l i)
  r i := conjugate G p (B.r i)
  left i := h _ (B.left i)
  right i := h _ (B.right i)
  lt i := by rw [← conjugate_product,B.lt,conjugate_product]
  rt i := by rw [← conjugate_product,B.rt,conjugate_product]
  diag i := by rw [← conjugate_product,B.diag,conjugate_product,conjugate_product]
  off i j ne := by rw [← conjugate_product,B.off i j ne,conjugate_product]

end

section
variable {H : Ambient G R d e} {M : Mat R b} {L : Fin n → Mat R b}

/-! ## Quotient actions and the rank of a conjugated elementary matrix -/

structure Rep (G : FinGroup n) (U : Fin n → Prop) (L : Fin n → Mat R b) : Prop where
  group : FiniteSubgroup G U
  one : ∀ v i, mv (L G.one) v i = v i
  mul : ∀ {x y}, U x → U y → ∀ v i, mv (L (G.mul x y)) v i = mv (L x) (mv (L y) v) i

theorem representation (W : Constituent.Quot H b) (grp : FiniteSubgroup G U)
    (act : ∀ x, U x → Constituent.Acts W x (L x)) : Rep G U L := by
  refine ⟨grp,?_,?_⟩
  · intro v
    obtain ⟨w,h⟩ := W.onto v
    exact W.single (W.respect (H.one w) (act _ grp.1 w v h)) h
  intro x y hx hy v
  obtain ⟨w,h⟩ := W.onto v
  exact W.single (W.respect (H.mul x y w) (act _ (grp.2.1 _ _ hx hy) _ _ h))
    (act _ hx _ _ (act _ hy _ _ h))

def Bound (M : Mat R b) (m : Nat) := ∃ k, k ≤ m ∧ Nonempty (Rank.Change M k)

variable [DecidableEq R]

theorem bound_via (B : Rank.Change M k) (F : Rows R m b)
    (h : ∀ v, Rank.Kernel F v → Rank.FixedBy M v) : k ≤ m := by
  apply Independent.bound (M:=Rank.mm F B.lift)
  intro x eq
  have a := (B.kernel _).mp (h (mv B.lift x) (fun i => (Rank.mv_mm _ _ _ i).symm.trans (eq i)))
  exact fun i => (B.section_eq x i).symm.trans (a i)

theorem elementary_rank {i j : Fin d} {α : R} {p : Fin n}
    (W : Constituent.Quot H b) (lin : Linear (H.act p))
    (ne : i ≠ j) (el : Elementary H i j α g)
    (act : Constituent.Acts W (conjugate G p g) M) : Bound M 2 := by
  have block := (Blocks.one H).left ne el
  rw [G.mul_one] at block
  obtain ⟨r,_,⟨B⟩⟩ := Rank.rank_exists (shear (eye R d) i j α)
  have small : r ≤ 1 := by
    apply bound_via B (fun _ => unit j)
    intro v h l
    have z : v j = 0 := (unit_dot v j).symm.trans (h (Rank.first 0))
    let u : Space R d e := ⟨v,zeros _ _,zeros _ _⟩
    have p : mv (shear (eye R d) i j α) v l = move i j α v l :=
      (block.first u l).symm.trans ((el u).x l)
    rw [p]
    by_cases hl : l = i
    · subst l
      rw [at_row,z,mul_zero,add_zero]
    exact away hl _ _ _
  obtain ⟨s,_,⟨A⟩⟩ := Rank.rank_exists M
  let S : Rank.Section H (conjugate G p g) M :=
    ⟨W.rel,W.onto,W.respect,W.single,W.zero,W.add,fun h => act _ _ h⟩
  exact ⟨s,Nat.le_trans (Rank.conjugate_bound lin block S B A) (Nat.mul_le_mul_left 2 small),⟨A⟩⟩

end

section
variable {H : Ambient G R 64 e} {Δ : Mat R 64 → R} {L : Fin n → Mat R b}

/-! ## Supplying the generators from the paired special linear group -/

structure Source (G : FinGroup n) (U : Fin n → Prop) (L : Fin n → Mat R b) : Prop
    extends Rep G U L where
  size : 64 ≤ b
  gen : ∀ V, FiniteSubgroup G V →
    (∀ t, U t → Grid G U t → Bound (L t) 2 → V t) → ∀ x, U x → V x

theorem Source.induct (S : Source G U L) (D : Fin n → Prop) (one : D G.one)
    (mul : ∀ x y, U x → U y → D x → D y → D (G.mul x y))
    (gen : ∀ t, U t → Grid G U t → Bound (L t) 2 → D t) (hx : U x) : D x := by
  have a := monoid (G:=G) (U:=fun x => U x ∧ D x) ⟨S.group.1,one⟩
    (fun x y h k => ⟨S.group.2.1 _ _ h.1 k.1,mul x y h.1 k.1 h.2 k.2⟩)
  exact (S.gen _ a (fun t ht B r => ⟨ht,gen t ht B r⟩) _ hx).2

theorem group (H : Ambient G R d e) (Δ : Mat R d → R) (P : Fin n → Prop) :
    FiniteSubgroup G (Constituent.Group H Δ P) :=
  ⟨fun _ h _ => h.1,fun x y hx hy _ h a => h.2.1 x y (hx _ h a) (hy _ h a),
    fun x hx _ h a => h.2.2 x (hx _ h a)⟩

theorem before {V : Fin n → Prop} (sub : FiniteSubgroup G V) (p) :
    FiniteSubgroup G (fun g => V (conjugate G p g)) := by
  apply monoid
  · rw [conjugate,G.mul_one,G.mul_inv]
    exact sub.1
  intro x y hx hy
  rw [conjugate_product]
  exact sub.2.1 _ _ hx hy

theorem sourceOfAvailable [DecidableEq R] (W : Constituent.Quot H b) (avail : Available H Pairing.Prime) (det : Volume Δ)
    (lin : ∀ p, P p → Linear (H.act p))
    (act : ∀ x, Constituent.Group H Δ P x → Constituent.Acts W x (L x))
    (live : ∃ x, Constituent.Group H Δ P x ∧ ∃ w, ¬Rank.FixedBy (L x) w) :
    Source G (Constituent.Group H Δ P) L := by
  refine ⟨representation W (group H Δ P) act,Constituent.constituent_size W avail det lin L act live,?_⟩
  intro V sub step x hx
  apply hx V sub
  intro p hp g hg
  have eq := characterization (prime R) det avail
  have incl : ∀ y, Copy H Pairing.Prime y → Constituent.Group H Δ P (conjugate G p y) :=
    fun y h => Constituent.member p hp ((eq y).mpr h)
  apply ((eq g).mp hg) _ (before sub p)
  intro i j α t ne hα el
  have ht := incl _ (generated H Pairing.Prime _ _ _ _ ne hα el)
  obtain ⟨B⟩ := grid ne avail (generated H Pairing.Prime) hα el
  exact step _ ht (B.conj p incl) (elementary_rank W (lin _ hp) ne el (act _ ht))

theorem source [DecidableEq R] (W : Constituent.Quot H b) (full : Full H) (det : Volume Δ)
    (lin : ∀ p, P p → Linear (H.act p))
    (act : ∀ x, Constituent.Group H Δ P x → Constituent.Acts W x (L x))
    (live : ∃ x, Constituent.Group H Δ P x ∧ ∃ w, ¬Rank.FixedBy (L x) w) :
    Source G (Constituent.Group H Δ P) L :=
  sourceOfAvailable W (full.available Pairing.Prime) det lin act live

end

section
variable {L : Fin n → Mat R b} {V W : Vec R b → Prop} {u v w : Vec R b} {F : Rows R b a}
  {M : Mat R b}

/-! ## Subspaces and simple modules over the coefficient field -/

def NZ (v : Vec R b) := ¬∀ i, v i = 0

def Live (V : Vec R b → Prop) := ∃ v, V v ∧ NZ v

structure Subspace (V : Vec R b → Prop) : Prop where
  zero : V (zeros R b)
  same : ∀ {u v}, (∀ i, u i = v i) → V u → V v
  add : ∀ {u v} (s : R), V u → V v → V (combine s u v)

def Stable (L : Fin n → Mat R b) (A : Fin n → Prop) (V : Vec R b → Prop) :=
  ∀ {x}, A x → ∀ {v}, V v → V (mv (L x) v)

structure Module (L : Fin n → Mat R b) (A : Fin n → Prop) (V : Vec R b → Prop) : Prop
    extends Subspace V where
  stable : Stable L A V

def Closed (V : Vec R b → Prop) := ∀ v, (¬V v → False) → V v

structure Simple (L : Fin n → Mat R b) (A : Fin n → Prop) (V : Vec R b → Prop) : Prop
    extends Module L A V where
  live : Live V
  closed : Closed V
  minimal : ∀ W, Module L A W → Closed W → Live W → (∀ v, W v → V v) → ∀ v, V v → W v

/-- No proper nonzero invariant subspace. Properness means that
there is a vector outside the subspace. -/
def Irreducible (L : Fin n → Mat R b) (A : Fin n → Prop) :=
  ∀ V, Module L A V → Live V → ∀ v, ¬V v → False

theorem Subspace.scale (h : Subspace V) (p : V v) (s : R) : V (fun i => s*v i) :=
  h.same (fun _ => add_zero _) (h.add s p h.zero)

theorem Subspace.sub (h : Subspace V) (p : V v) (q : V w) : V (Rank.sub v w) :=
  h.same (Constituent.gap_at _ _) (h.add (-1) q p)

theorem Subspace.diff (h : Subspace V) (p : V (mv M v)) (q : V v) :
    V (mv (Rank.diff M) v) :=
  h.same (fun i => (Rank.mv_diff M v i).symm) (h.sub p q)

theorem Subspace.weighted (h : Subspace V) (p : ∀ j, V (tr F j)) (x : Vec R a) :
    V (mv F x) := by
  apply h.same (Rank.weighted_mv (tr F) x)
  induction a with
  | zero => exact h.zero
  | succ a ih =>
    exact h.add (x (Rank.first a)) (p (Rank.first a))
      (ih (F:=Rank.tails F) (fun j => p j.succ) (Rank.tail x))

theorem Subspace.in_range (h : Subspace V) (p : ∀ j, V (tr F j))
    (r : Rank.Range F v) : V v := by
  obtain ⟨x,e⟩ := r
  exact h.same e (h.weighted p x)

theorem Subspace.inter (h : Subspace V) (k : Subspace W) :
    Subspace (fun v => V v ∧ W v) :=
  ⟨⟨h.zero,k.zero⟩,fun e p => ⟨h.same e p.1,k.same e p.2⟩,
    fun s p q => ⟨h.add s p.1 q.1,k.add s p.2 q.2⟩⟩

theorem Simple.meet (h : Simple L A V) (k : Module L A W) (c : Closed W)
    (p : V v) (q : W v) (nz : NZ v) : ∀ u, V u → W u := by
  have i : Module L A (fun v => V v ∧ W v) :=
    ⟨h.toSubspace.inter k.toSubspace,fun {_} hg {_} a => ⟨h.stable hg a.1,k.stable hg a.2⟩⟩
  have closed : Closed (fun v => V v ∧ W v) :=
    fun v a => ⟨h.closed _ (fun no => a (fun p => no p.1)),c _ (fun no => a (fun p => no p.2))⟩
  exact fun u hu => (h.minimal _ i closed ⟨v,⟨p,q⟩,nz⟩ (fun _ e => e.1) u hu).2

theorem Subspace.recover (h : Subspace V) {s : R} (ne : s ≠ 0)
    (p : V w) (e : ∀ i, v i*s+w i = 0) : V v := by
  apply h.same _ (h.scale p (-(s⁻¹)))
  intro i
  have eq := (Rank.sub_zero (x:=w i) (y:=-(v i*s))).mp (by
    rw [neg_neg,add_comm,e])
  rw [eq,neg_mul,mul_neg,neg_neg,mul_comm (v i),← mul_assoc,inv_mul_cancel₀ ne,one_mul]

theorem range_space (F : Rows R b a) : Subspace (Rank.Range F) := by
  refine ⟨⟨zeros _ _,Rank.mv_zeros F⟩,?_,?_⟩
  · rintro _ _ e ⟨x,h⟩
    exact ⟨x,fun i => (h i).trans (e i)⟩
  rintro u v s ⟨x,h⟩ ⟨y,k⟩
  exact ⟨combine s x y,fun i => by rw [Rank.mv_linear,h,k,combine]⟩

end

end SWP.Restriction
