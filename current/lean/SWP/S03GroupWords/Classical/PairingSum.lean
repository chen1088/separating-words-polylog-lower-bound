import SWP.Foundations.Mathlib.Fields
import SWP.S05SimpleGroups.SimpleQuotients

/-! # Finite scalar sums and coordinate vectors -/

namespace SWP.Pairing

section
variable {R : Type} [Field R] {d : Nat} {i j : Fin d}

abbrev Vec (R : Type) (d : Nat) := Fin d → R
abbrev Mat (R : Type) (d : Nat) := Fin d → Vec R d

/-- The reader uses the head and tail equations as computation rules. -/
def total : {d : Nat} → Vec R d → R
  | 0,_ => 0
  | k+1,f => f ⟨0,Nat.succ_pos _⟩ + total (fun i : Fin k => f i.succ)

theorem total_eq (f : Vec R d) : total f = ∑ i, f i := by
  induction d with
  | zero => simp [total]
  | succ k ih => rw [total, ih, Fin.sum_univ_succ]; rfl

theorem total_congr {f g : Vec R d} (h : ∀ i, f i = g i) : total f = total g :=
  congrArg total (funext h)

theorem total_zero : total (fun _ : Fin d => (0:R)) = 0 := by simp [total_eq]

theorem total_add (f g : Vec R d) : total (fun j => f j+g j) = total f+total g := by
  simp only [total_eq, Finset.sum_add_distrib]

theorem total_mul (f : Vec R d) (s : R) : total (fun j => f j*s) = total f*s := by
  simp only [total_eq, Finset.sum_mul]

theorem mul_total (s : R) (f : Vec R d) : total (fun j => s*f j) = s*total f := by
  simp only [total_eq, Finset.mul_sum]

theorem total_one {f : Vec R d} (i : Fin d) (zero : ∀ j, j ≠ i → f j = 0) :
    total f = f i := by
  rw [total_eq, Fintype.sum_eq_single i zero]

def unit (i : Fin d) : Vec R d := fun k => if k = i then 1 else 0
theorem unit_eq (i : Fin d) : unit (R:=R) i i = 1 := ite_eq_left rfl
theorem unit_ne (h : j ≠ i) : unit (R:=R) i j = 0 := ite_eq_right h

def dot (x y : Vec R d) := total (fun i => x i*y i)

theorem dot_unit (x : Vec R d) (i) : dot x (unit i) = x i := by
  unfold dot
  rw [total_one i (fun j h => by rw [unit_ne h,mul_zero]),unit_eq,mul_one]

theorem dot_comm (x y : Vec R d) : dot x y = dot y x :=
  total_congr (fun i => mul_comm (x i) (y i))

theorem unit_dot (x : Vec R d) (i) : dot (unit i) x = x i :=
  (dot_comm _ _).trans (dot_unit _ _)

end

section
open SWP.PositiveWalk
variable {R : Type} {n d e r k : Nat} {G : FinGroup n}
variable [Field R] {i j l : Fin d} {s t : R}

/-! ## A transvection and its inverse transpose preserve the dual pairing -/

def shift (i : Fin d) (s : R) (x : Vec R d) : Vec R d :=
  fun k => if k = i then x i + s else x k

def move (i j : Fin d) (s : R) (x : Vec R d) := shift i (s*x j) x

theorem at_row (i j : Fin d) (s : R) (x : Vec R d) :
    move i j s x i = x i + s*x j := ite_eq_left rfl

theorem away (ne : l ≠ i) (j) (s : R) (x) :
    move i j s x l = x l := ite_eq_right ne

theorem move_congr {x y : Vec R d} (e : ∀ h, x h = y h) (i j) (s : R) (l) :
    move i j s x l = move i j s y l := by
  by_cases h : l = i
  · rw [h,at_row,at_row,e,e]
  · rw [away h,away h,e]

theorem undo (ne : i ≠ j) (s : R) (x : Vec R d) (l) :
    move i j (-s) (move i j s x) l = x l := by
  by_cases h : l = i
  · rw [h,at_row,at_row,away (Ne.symm ne),neg_mul,add_assoc,add_neg_cancel,add_zero]
  · rw [away h,away h]

theorem shifted (x y : Vec R d) (i : Fin d) (s : R) :
    dot (shift i s x) y = dot x y+s*y i := by
  let f (j : Fin d) := if j = i then s*y i else 0
  have size : total f = s*y i :=
    (total_one i (fun _ ne => ite_eq_right ne)).trans (ite_eq_left rfl)
  have eq (k) : shift i s x k*y k = x k*y k + f k := by
    unfold shift f
    by_cases h : k = i
    · rw [ite_eq_left h,ite_eq_left h,h,add_mul]
    · rw [ite_eq_right h,ite_eq_right h,add_zero]
  exact (total_congr eq).trans ((total_add (fun k => x k*y k) f).trans
    (congrArg (fun a => dot x y + a) size))

theorem dual (ne : i ≠ j) (s : R) (x y : Vec R d) :
    dot (move i j s x) (move j i (-s) y) = dot x y := by
  rw [show move i j s x = shift i (s*x j) x from rfl,shifted,away ne,
    dot_comm x,show move j i (-s) y = shift j (-s*y i) y from rfl,shifted,
    dot_comm y,neg_mul,neg_mul,mul_right_comm s (y i),add_assoc,neg_add_cancel,add_zero]

structure Fixed (σ : R → R) (s : R) : Prop where
  add : ∀ x y, σ (x+y) = σ x+σ y
  mul : ∀ x y, σ (x*y) = σ x*σ y
  fix : σ s = s

def pairing (σ : R → R) (x y : Vec R d) := dot (fun i => σ (x i)) y

theorem paired {σ : R → R} (ne : i ≠ j) (law : Fixed σ s) (x y : Vec R d) :
    pairing σ (move i j s x) (move j i (-s) y) = pairing σ x y := by
  have eq (l) : σ (move i j s x l) = move i j s (fun k => σ (x k)) l := by
    by_cases h : l = i
    · rw [h,at_row,at_row,law.add,law.mul,law.fix]
    · rw [away h,away h]
  apply Eq.trans _ (dual ne s (fun k => σ (x k)) y)
  exact total_congr (fun l => congrArg (fun v => v*move j i (-s) y l) (eq l))

/-! ## The elementary commutator relation on both blocks -/

structure Distinct (i j l : Fin d) : Prop where
  ij : i ≠ j
  il : i ≠ l
  jl : j ≠ l

theorem primary (h : Distinct i j l) (s : R) (x : Vec R d) (k) :
    move i j s (move j l 1 x) k =
    move i l s (move j l 1 (move i j s x)) k := by
  by_cases a : k = i
  · rw [a,at_row,away h.ij,at_row,one_mul,mul_add,at_row,away h.ij,at_row,
      away (Ne.symm h.jl),away (Ne.symm h.il),add_assoc]
  by_cases b : k = j
  · rw [b,away (Ne.symm h.ij),at_row,away (Ne.symm h.ij),at_row,
      away (Ne.symm h.ij),away (Ne.symm h.il)]
  · rw [away a,away b,away a,away b,away a]

theorem contragredient (h : Distinct i j l) (s : R) (x : Vec R d) (k) :
    move j i (-s) (move l j (-1) x) k =
    move l i (-s) (move l j (-1) (move j i (-s) x)) k := by
  by_cases a : k = l
  · rw [a,away (Ne.symm h.jl),at_row,at_row,at_row,away (Ne.symm h.jl),
      at_row,away h.il,away h.ij,mul_add,neg_mul (1:R) (-s*x i),one_mul,
      ← add_assoc,add_assoc (_+_),neg_add_cancel,add_zero]
  by_cases b : k = j
  · rw [b,at_row,away h.jl,away h.il,away h.jl,away h.jl,at_row]
  · rw [away b,away a,away a,away a,away b]

theorem third (big : 3 ≤ d) (h : i ≠ l) : ∃ j, Distinct i j l := by
  let x : Fin d := ⟨0,Nat.lt_of_lt_of_le (by decide) big⟩
  let y : Fin d := ⟨1,Nat.lt_of_lt_of_le (by decide) big⟩
  let z : Fin d := ⟨2,big⟩
  have xy : x ≠ y := fun e => (by decide : (0:Nat) ≠ 1) (congrArg Fin.val e)
  have xz : x ≠ z := fun e => (by decide : (0:Nat) ≠ 2) (congrArg Fin.val e)
  have yz : y ≠ z := fun e => (by decide : (1:Nat) ≠ 2) (congrArg Fin.val e)
  by_cases a : i = x
  · by_cases b : y = l
    · exact ⟨z,⟨fun e => xz (a.symm.trans e),h,fun e => yz (b.trans e.symm)⟩⟩
    · exact ⟨y,⟨fun e => xy (a.symm.trans e),h,b⟩⟩
  by_cases b : x = l
  · by_cases c : i = y
    · exact ⟨z,⟨fun e => yz (c.symm.trans e),h,fun e => xz (b.trans e.symm)⟩⟩
    · exact ⟨y,⟨c,h,fun e => xy (b.trans e.symm)⟩⟩
  · exact ⟨x,⟨a,h,b⟩⟩

end

section
open SWP.PositiveWalk
variable {R : Type} {n d e r k : Nat} {G : FinGroup n}
variable [Field R] {i j l : Fin d} {s t : R}

/-! ## The embedded block action inside the ambient linear group -/

/- The coordinates are two paired spaces and a fixed complement. -/
set_option genInjectivity false in
structure Space (R : Type) (d e : Nat) where
  x : Vec R d
  y : Vec R d
  rest : Vec R e

structure Same (u v : Space R d e) : Prop where
  x : ∀ i, u.x i = v.x i
  y : ∀ i, u.y i = v.y i
  rest : ∀ i, u.rest i = v.rest i

variable {u v w : Space R d e}

omit [Field R] in
theorem Same.refl (u : Space R d e) : Same u u :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
omit [Field R] in
theorem Same.symm (h : Same u v) : Same v u :=
  ⟨fun i => (h.x i).symm,fun i => (h.y i).symm,fun i => (h.rest i).symm⟩
omit [Field R] in
theorem Same.trans (h : Same u v) (a : Same v w) : Same u w :=
  ⟨fun i => (h.x i).trans (a.x i),fun i => (h.y i).trans (a.y i),
    fun i => (h.rest i).trans (a.rest i)⟩

def block (i j : Fin d) (s : R) (u : Space R d e) : Space R d e :=
  ⟨move i j s u.x,move j i (-s) u.y,u.rest⟩

theorem block_congr (i j : Fin d) (s : R) (h : Same u v) :
    Same (block i j s u) (block i j s v) :=
  ⟨move_congr h.x _ _ _,move_congr h.y _ _ _,h.rest⟩

theorem relation (h : Distinct i j l) (s : R) (u : Space R d e) :
    Same (block i j s (block j l 1 u)) (block i l s (block j l 1 (block i j s u))) :=
  ⟨primary h s u.x,contragredient h s u.y,fun _ => rfl⟩

set_option genInjectivity false in
structure Ambient (G : FinGroup n) (R : Type) (d e : Nat) where
  act : Fin n → Space R d e → Space R d e
  one : ∀ x, Same (act G.one x) x
  mul : ∀ f g x, Same (act (G.mul f g) x) (act f (act g x))
  faithful : ∀ f g, (∀ x, Same (act f x) (act g x)) → f = g

variable {H : Ambient G R d e} {f g z : Fin n}

def Elementary (H : Ambient G R d e) (i j : Fin d) (s : R) (g : Fin n) :=
  ∀ u, Same (H.act g u) (block i j s u)

theorem Elementary.comm (h : Distinct i j l) (a : Elementary H i j s f)
    (b : Elementary H j l 1 g) (c : Elementary H i l s z) : SimpleQuotients.comm G f g = z := by
  have eq : G.mul f g = G.mul z (G.mul g f) := by
    apply H.faithful
    intro u
    have p := (H.mul f g u).trans ((a _).trans (block_congr i j s (b u)))
    have q := (H.mul g f u).trans ((b _).trans (block_congr j l 1 (a u)))
    have r := (H.mul z (G.mul g f) u).trans ((c _).trans (block_congr i l s q))
    exact p.trans ((relation h s u).trans r.symm)
  rw [SimpleQuotients.comm,conjugate,eq,G.mul_assoc z,G.mul_assoc g,G.mul_inv,G.mul_one,
    G.mul_assoc,G.mul_inv,G.mul_one]

end

section
open SWP.PositiveWalk
variable {R : Type} {n d e r k : Nat} {G : FinGroup n}
variable [Field R] {i j l : Fin d} {s t : R}
variable {J K C : Fin n → Prop}

/-! ## Perfectness and descent along any soluble quotient -/

/-- The commutators of elements of C generate C. -/
structure Perfect (G : FinGroup n) (C : Fin n → Prop) : Prop where
  subgroup : FiniteSubgroup G C
  generated : ∀ D, FiniteSubgroup G D →
    (∀ x y, C x → C y → D (SimpleQuotients.comm G x y)) → ∀ x, C x → D x

/-- A subnormal series with abelian factors between J and K.
Containment of all commutators in the next subgroup implies normality. -/
inductive SolubleOver (G : FinGroup n) (K : Fin n → Prop) : (Fin n → Prop) → Prop where
  | bottom : SolubleOver G K K
  | next {U V} (sub : FiniteSubgroup G V) (incl : ∀ x, V x → U x)
      (abelian : ∀ x y, U x → U y → V (SimpleQuotients.comm G x y))
      (rest : SolubleOver G K V) : SolubleOver G K U

theorem Perfect.below (h : Perfect G C) (chain : SolubleOver G K J)
    (inside : ∀ x, C x → J x) : ∀ x, C x → K x := by
  induction chain with
  | bottom => exact inside
  | next sub _ abelian _ ih =>
    exact ih (h.generated _ sub (fun x y hx hy => abelian x y (inside _ hx) (inside _ hy)))

variable {H : Ambient G R d e} {B : R → Prop} {g : Fin n}

def Generators (H : Ambient G R d e) (B : R → Prop) (D : Fin n → Prop) :=
  ∀ i j s g, i ≠ j → B s → Elementary H i j s g → D g

/-- The elementary presentation of the embedded special linear subgroup.
B is the coefficient subfield. The proof only uses that B contains 1. -/
def Copy (H : Ambient G R d e) (B : R → Prop) (g : Fin n) :=
  ∀ D, FiniteSubgroup G D → Generators H B D → D g

def Available (H : Ambient G R d e) (B : R → Prop) : Prop :=
  ∀ i j, i ≠ j → ∀ s, B s → ∃ g, Elementary H i j s g

theorem generated (H : Ambient G R d e) (B : R → Prop) : Generators H B (Copy H B) :=
  fun i j s g ne b h _ _ gen => gen i j s g ne b h

theorem subgroup (H : Ambient G R d e) (B : R → Prop) : FiniteSubgroup G (Copy H B) :=
  ⟨fun _ sub _ => sub.1,
    fun _ _ a b _ sub gen => sub.2.1 _ _ (a _ sub gen) (b _ sub gen),
    fun _ a _ sub gen => sub.2.2 _ (a _ sub gen)⟩

theorem perfect (big : 3 ≤ d) (one : B 1) (all : Available H B) :
    Perfect G (Copy H B) := by
  refine ⟨subgroup H B,?_⟩
  intro D sub closes x hx
  apply hx D sub
  intro i l s z ne b c
  obtain ⟨j,t⟩ := third big ne
  obtain ⟨f,a⟩ := all i j t.ij s b
  obtain ⟨g,q⟩ := all j l t.jl 1 one
  rw [← Elementary.comm t a q c]
  exact closes f g (generated H B _ _ _ _ t.ij b a) (generated H B _ _ _ _ t.jl one q)

end

section
open SWP.PositiveWalk
variable {R : Type} {n d e r k : Nat} {G : FinGroup n}
variable [Field R] {i j l : Fin d} {s t : R}
variable {H : Ambient G R d e} {B : R → Prop} {g : Fin n} {σ : R → R} {D : Vec R e → Vec R e → R}

/-! ## The four ambient forms in paired coordinates -/

inductive Kind where
  | linear
  | symplectic
  | unitary
  | orthogonal

def form (σ : R → R) (D : Vec R e → Vec R e → R) (u v : Space R d e) : Kind → R
  | .linear => 0
  | .symplectic => dot u.x v.y + -(dot u.y v.x) + D u.rest v.rest
  | .unitary => pairing σ u.x v.y + pairing σ u.y v.x + D u.rest v.rest
  | .orthogonal => dot u.x u.y + D u.rest u.rest

def Compatible (D : Vec R e → Vec R e → R) :=
  ∀ u v x y, (∀ i, u i = x i) → (∀ i, v i = y i) → D u v = D x y

def Coefficients (kind : Kind) (σ : R → R) (B : R → Prop) :=
  kind = Kind.unitary → ∀ s, B s → Fixed σ s ∧ Fixed σ (-s)

theorem pairing_congr (σ : R → R) {x y a b : Vec R d}
    (u : ∀ i, x i = a i) (v : ∀ i, y i = b i) :
    pairing σ x y = pairing σ a b :=
  total_congr (f:=fun i => σ (x i)*y i) (g:=fun i => σ (a i)*b i)
    (fun i => by rw [u,v])

theorem dot_congr {x y a b : Vec R d} (u : ∀ i, x i = a i) (v : ∀ i, y i = b i) :
    dot x y = dot a b := pairing_congr id u v

theorem form_same (σ : R → R) (rest : Compatible D) (kind : Kind)
    {x y u v : Space R d e} (a : Same x u) (b : Same y v) :
    form σ D x y kind = form σ D u v kind := by
  cases kind with
  | linear => rfl
  | symplectic =>
    rw [form,form,dot_congr a.x b.y,dot_congr a.y b.x,rest _ _ _ _ a.rest b.rest]
  | unitary =>
    rw [form,form,pairing_congr σ a.x b.y,pairing_congr σ a.y b.x,rest _ _ _ _ a.rest b.rest]
  | orthogonal =>
    rw [form,form,dot_congr a.x a.y,rest _ _ _ _ a.rest a.rest]

theorem block_form (D : Vec R e → Vec R e → R) {kind : Kind}
    (law : Coefficients kind σ B) (ne : i ≠ j) (b : B s) (u v : Space R d e) :
    form σ D (block i j s u) (block i j s v) kind = form σ D u v kind := by
  cases kind with
  | linear => rfl
  | symplectic =>
    have h := dual (Ne.symm ne) (-s) u.y v.x
    rw [neg_neg] at h
    change dot (move i j s u.x) (move j i (-s) v.y) +
      -(dot (move j i (-s) u.y) (move i j s v.x)) + D u.rest v.rest = _
    rw [dual ne,h]
    rfl
  | unitary =>
    obtain ⟨fix,minus⟩ := law rfl s b
    have h := paired (Ne.symm ne) minus u.y v.x
    rw [neg_neg] at h
    change pairing σ (move i j s u.x) (move j i (-s) v.y) +
      pairing σ (move j i (-s) u.y) (move i j s v.x) + D u.rest v.rest = _
    rw [paired ne fix,h]
    rfl
  | orthogonal =>
    change dot (move i j s u.x) (move j i (-s) u.y) + D u.rest u.rest = _
    rw [dual ne]
    rfl

end

section
open SWP.PositiveWalk
variable {R : Type} {n d e r k : Nat} {G : FinGroup n}
variable [Field R] {i j l : Fin d} {s t : R}
variable {H : Ambient G R d e} {B : R → Prop} {K : Fin n → Prop} {σ : R → R}
  {D : Vec R e → Vec R e → R} {kind : Kind}

/-! ## Inclusion of the perfect elementary subgroup in the classical group -/

def Isometry (H : Ambient G R d e) (kind : Kind) (σ : R → R)
    (D : Vec R e → Vec R e → R) (g : Fin n) :=
  ∀ u v, form σ D (H.act g u) (H.act g v) kind = form σ D u v kind

theorem isometries (H : Ambient G R d e) (kind : Kind) (σ : R → R)
    (rest : Compatible D) : FiniteSubgroup G (Isometry H kind σ D) := by
  refine ⟨fun u v => form_same σ rest kind (H.one u) (H.one v),?_,?_⟩
  · intro f g a b u v
    exact (form_same σ rest kind (H.mul f g u) (H.mul f g v)).trans
      ((a _ _).trans (b _ _))
  · intro g a u v
    have h (w) : Same (H.act g (H.act (G.inv g) w)) w := by
      have t := (H.mul g (G.inv g) w).symm
      rw [G.mul_inv] at t
      exact t.trans (H.one _)
    exact (a _ _).symm.trans (form_same σ rest kind (h u) (h v))

theorem copy_isometry (rest : Compatible D) (law : Coefficients kind σ B) :
    ∀ g, Copy H B g → Isometry H kind σ D g := by
  intro g h
  apply h _ (isometries H kind σ rest)
  intro i j s f ne b act u v
  exact (form_same σ rest kind (act _) (act _)).trans (block_form D law ne b u v)

theorem embedded (big : 3 ≤ d) (one : B 1) (all : Available H B)
    (rest : Compatible D) (law : Coefficients kind σ B)
    (chain : SolubleOver G K (Isometry H kind σ D)) :
    Perfect G (Copy H B) ∧ ∀ g, Copy H B g → K g := by
  have p := perfect big one all
  exact ⟨p,p.below chain (copy_isometry rest law)⟩

theorem Fixed.neg {s : R} (f : Fixed σ s) : Fixed σ (-s) := by
  refine ⟨f.add,f.mul,?_⟩
  have zero : σ 0 = 0 := by
    apply add_left_cancel (a:=σ 0)
    rw [← f.add,add_zero,add_zero]
  apply add_left_cancel (a:=s)
  have h := f.add s (-s)
  rw [add_neg_cancel,zero,f.fix] at h
  exact h.symm.trans (add_neg_cancel s).symm

end

section
open SWP.PositiveWalk
variable {R : Type} {n d e r k : Nat} {G : FinGroup n}
variable [Field R] {i j l : Fin d} {s t : R}

/-! ## Matrices over a subfield and elementary row additions -/

structure Subfield (B : R → Prop) : Prop where
  zero : B 0
  one : B 1
  add : ∀ {x y}, B x → B y → B (x+y)
  mul : ∀ {x y}, B x → B y → B (x*y)
  neg : ∀ {x}, B x → B (-x)
  inv : ∀ {x}, B x → x ≠ 0 → B x⁻¹

def col (M : Mat R d) (i : Fin d) : Vec R d := fun k => M k i
def eye (R : Type) [Field R] (d : Nat) : Mat R d := fun i => unit i
def entries (B : R → Prop) (M : Mat R d) := ∀ i j, B (M i j)
def shear (M : Mat R d) (i j : Fin d) (s : R) : Mat R d :=
  fun a b => move i j s (col M b) a

theorem eye_at (i j : Fin d) : eye R d i j = unit j i := by
  by_cases h : i = j
  · rw [h]; rfl
  · exact (unit_ne (Ne.symm h)).trans (unit_ne h).symm

theorem shear_at (M : Mat R d) (i j : Fin d) (s : R) (k) :
    shear M i j s i k = M i k+s*M j k := at_row _ _ _ _

theorem shear_ne {u : Fin d} (h : u ≠ i) (M : Mat R d) (j s k) :
    shear M i j s u k = M u k := away h _ _ _

theorem shear_col (M : Mat R d) (i j : Fin d) (s : R) (k) :
    col (shear M i j s) k = move i j s (col M k) := rfl

variable {B : R → Prop} {M : Mat R d}

theorem entries_eye (sub : Subfield B) (d) : entries B (eye R d) := by
  intro i j
  unfold eye
  by_cases h : j = i
  · rw [h,unit_eq]; exact sub.one
  · rw [unit_ne h]; exact sub.zero

theorem entries_shear (sub : Subfield B) (h : entries B M) (b : B s) (i j) :
    entries B (shear M i j s) := by
  intro u v
  by_cases e : u = i
  · rw [e,shear_at]
    exact sub.add (h _ _) (sub.mul b (h _ _))
  · rw [shear_ne e]; exact h _ _

theorem shear_dot (M : Mat R d) (i j : Fin d) (s : R) (x : Vec R d) (k) :
    dot (shear M i j s k) x = move i j s (fun a => dot (M a) x) k := by
  by_cases h : k = i
  · rw [h,at_row]
    unfold dot
    have key (l) : shear M i j s i l*x l = M i l*x l + s*(M j l*x l) := by
      rw [shear_at,add_mul,mul_assoc]
    rw [total_congr key,total_add (fun l => M i l*x l) (fun l => s*(M j l*x l)),
      mul_total s (fun l => M j l*x l)]
  · rw [away h]
    exact dot_congr (shear_ne h M j s) (fun _ => rfl)

theorem total_nonzero [DecidableEq R] {f : Vec R d} (h : total f ≠ 0) :
    ∃ i, f i ≠ 0 := by
  induction d with
  | zero => exact (h rfl).elim
  | succ k ih =>
    let p : Fin (k+1) := ⟨0,Nat.succ_pos _⟩
    by_cases e : f p = 0
    · rw [total,e,zero_add] at h
      obtain ⟨i,ne⟩ := ih h
      exact ⟨i.succ,ne⟩
    · exact ⟨p,e⟩

end

end SWP.Pairing
