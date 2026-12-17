import DFA.Stages
import DFA.Word
import Mathlib.Data.Nat.Choose.Basic

/-!
# Reduction of a permutation action and the primitive group input
-/

/-! A smaller permutation image, followed by any family of smaller
actions separating the kernel. All kernel actions run in parallel. -/
namespace DFA.Descent
open Equiv Function
variable {G P : Type} [Group G] [Group P] {n k r d f : ℕ}
  {H : ℕ → Subgroup P}

abbrev Sym (n : ℕ) := Perm (Fin n)

def Detected (G : Type) [Group G] (k : ℕ) :=
  ∀ x : G, x≠1 → ∃ m≤k, ∃ u : G →* Sym m, u x≠1

def Reduces (G : Type) [Group G] (n : ℕ) :=
  ∃ d f, d<n ∧ f<n ∧ 0<d ∧ 0<f ∧ d*f≤n ∧ ∃ p : G →* Sym d, Detected p.ker f

def Clears (H : ℕ → Subgroup P) (n : ℕ) :=
  ∀ t (u : H t →* Sym n), Gone H t (timeFor n) u

lemma time_mono (le : k≤n) : timeFor k≤timeFor n :=
  Nat.mul_le_mul_left _ (Nat.log_mono_right le)

lemma time_both (pd : 0<d) (pf : 0<f) (cap : d*f≤n) :
    timeFor d + timeFor f ≤ timeFor n := by
  apply le_trans _ (time_mono cap)
  rw [timeFor,timeFor,timeFor,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (log_product pd pf)

lemma detect_steps (C : Calendar r H) (ih : ∀ i<n, Clears H i) (seen : Detected G k)
    (small : k<n) (t : ℕ) (u : H t →* G) : Gone H t (timeFor k) u := by
  intro x hx
  by_contra ne
  obtain ⟨m,le,p,no⟩ := seen _ ne
  exact no (C.extend (ih m (le.trans_lt small) t (p.comp u)) (time_mono le) x hx)

theorem reduced_steps (C : Calendar r H) (ih : ∀ i<n, Clears H i) (red : Reduces G n)
    (t : ℕ) (u : H t →* G) : Gone H t (timeFor n) u := by
  obtain ⟨d,f,sd,sf,pd,pf,cap,p,seen⟩ := red
  have hit := ih d sd t (p.comp u)
  have last := detect_steps C ih seen sf _ (C.land hit)
  exact C.extend (C.land_join hit last) (time_both pd pf cap)

lemma small_degree (le : n≤1) : Clears H n := by
  intro t u x _
  haveI : Subsingleton (Fin n) :=
    Fintype.card_le_one_iff_subsingleton.mp (by simpa using le)
  apply Perm.ext
  exact fun _ => Subsingleton.elim _ _

end DFA.Descent

/-! A code is an equal-length family of distinct binary lists with
a designated baseline and a second letter. Its alphabet is finite. -/
namespace DFA.Assembly
noncomputable section
open Function NormalWords Descent
variable {l m k : ℕ} {G X : Type} [Group G]

structure Code (l : ℕ) where
  X : Type
  fin : Fintype X
  small : @Fintype.card X fin ≤ 2^l
  x : X
  y : X
  ne : x≠y
  block : X → Word
  inj : Injective block
  same : ∀ j, (block j).length=(block x).length

attribute [instance] Code.fin

abbrev Input (k : ℕ) := Bool → Sym k

namespace Code
variable (C : Code l)

def len := (C.block C.x).length
def read (a : Bool → G) := val a ∘ C.block
def diff (a : Bool → G) := differences (C.read a) C.x

lemma pos : 0<C.len := by
  by_contra! e
  have empty (a : C.X) : C.block a=[] :=
    List.length_eq_zero_iff.mp ((C.same a).trans (Nat.eq_zero_of_le_zero e))
  exact C.ne (C.inj ((empty _).trans (empty _).symm))

def write (u : List C.X) := u.flatMap C.block

lemma written_length (u : List C.X) : (C.write u).length=C.len*u.length := by
  unfold write
  induction u with
  | nil => simp
  | cons x w ih =>
    rw [List.flatMap_cons,List.length_append,C.same x,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]
    rfl

lemma written_value (a : Bool → G) (u : List C.X) :
    val a (C.write u)=val (C.read a) u := by
  unfold write
  induction u with
  | nil => rfl
  | cons x w ih => rw [List.flatMap_cons,val_append,ih,val_cons]; rfl

lemma written_injective : Injective C.write := by
  intro u v eq
  have h := congrArg List.length eq
  rw [written_length,written_length] at h
  have same := Nat.eq_of_mul_eq_mul_left C.pos h
  clear h
  unfold write at eq
  induction u generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp same.symm).symm
  | cons x w ih =>
    cases v with
    | nil => simp at same
    | cons y v =>
      rw [List.flatMap_cons,List.flatMap_cons] at eq
      have e := List.append_inj_left eq ((C.same x).trans (C.same y).symm)
      have xy := C.inj e
      subst y
      exact congrArg (List.cons x) (ih (List.append_cancel_left eq) (Nat.succ.inj same))

def start (pos : 0<l) : Code l where
  X := Bool
  fin := inferInstance
  small := by
    rw [Fintype.card_bool]
    exact (by decide : 2≤2^1).trans (Nat.pow_le_pow_right (by decide) pos)
  x := false
  y := true
  ne := by decide
  block a := [a]
  inj := fun _ _ e => (List.cons.inj e).1
  same _ := rfl

end Code
end
end DFA.Assembly

/-! Expand a substitution in a current code and multiply its exact
length. Difference groups are evaluated by the substitution itself. -/
namespace DFA.Assembly
noncomputable section
open Function NormalWords Descent
variable {l m n a b : ℕ} {G X : Type} [Group G]

namespace Code
variable (C : Code l)

def Within (D : Code m) (a : ℕ) := D.len≤C.len*2^a

lemma within_self : C.Within C 0 := by simp [Within]

variable {C} {D : Code m} {E : Code n}

lemma Within.trans (h : C.Within D a) (e : D.Within E b) : C.Within E (a+b) := by
  rw [Within,pow_add,← Nat.mul_assoc]
  exact le_trans e (Nat.mul_le_mul_right _ h)

lemma Within.mono (h : C.Within D a) (le : a≤b) : C.Within D b :=
  le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))

variable (C) [Fintype X] (small : Fintype.card X≤2^m)
    (x y : X) (ne : x≠y) (w : X → List C.X) (inj : Injective w)
    (same : ∀ j, (w j).length=(w x).length)

def advance : Code m where
  X := X
  fin := inferInstance
  small := small
  x := x
  y := y
  ne := ne
  block := C.write ∘ w
  inj := C.written_injective.comp inj
  same := fun j => by simp only [comp_apply,written_length,same j]

lemma advance_fee (bound : (w x).length≤2^a) :
    C.Within (C.advance small x y ne w inj same) a := by
  change (C.write (w x)).length≤C.len*2^a
  rw [written_length]
  exact Nat.mul_le_mul_left _ bound

lemma advance_diff (z : Bool → G) :
    (C.advance small x y ne w inj same).diff z=differences (val (C.read z) ∘ w) x := by
  change differences (fun j => val z (C.write (w j))) x=_
  simp_rw [written_value]
  rfl

end Code
end
end DFA.Assembly

/-! Permutation representations on stable parts of the point set. -/
namespace DFA.Descent
noncomputable section
open Classical Equiv Function
variable {E F G : Type} [Group G] {u : G →* Perm E} {p : E → Prop}

def rename (e : E ≃ F) : Perm E ≃* Perm F where
  toEquiv := e.permCongr
  map_mul' a b := by
    apply Perm.ext
    intro y
    change e (a (b (e.symm y)))=e (a (e.symm (e (b (e.symm y)))))
    rw [Equiv.symm_apply_apply]

def number [Fintype E] (u : G →* Perm E) : G →* Sym (Fintype.card E) :=
  (rename (Fintype.equivFin E)).toMonoidHom.comp u

lemma number_one [Fintype E] (u : G →* Perm E) (x : G) : number u x=1 ↔ u x=1 :=
  map_eq_one_iff _ (rename (Fintype.equivFin E)).injective

def Stable (u : G →* Perm E) (p : E → Prop) := ∀ g x, p x ↔ p (u g x)

lemma stable_of_forward (h : ∀ g x, p x → p (u g x)) : Stable u p := by
  intro g x
  refine ⟨h g x,fun hx => ?_⟩
  simpa using h g⁻¹ _ hx

def onPart (u : G →* Perm E) (p : E → Prop) (h : Stable u p) : G →* Perm {x // p x} where
  toFun g := (u g).subtypePerm (h g)
  map_one' := by
    apply Perm.ext
    intro x
    apply Subtype.ext
    change u 1 x.val=x.val
    rw [map_one]; rfl
  map_mul' g k := by
    apply Perm.ext
    intro x
    apply Subtype.ext
    change u (g*k) x.val=u g (u k x.val)
    rw [map_mul]; rfl

theorem see_move [Fintype {a // p a}] (h : Stable u p) {g : G} {x : E} (hx : p x) (moved : u g x≠x) :
    ∃ ρ : G →* Sym (Fintype.card {a // p a}), ρ g≠1 := by
  refine ⟨number (onPart u p h),?_⟩
  intro e
  have eq := (number_one _ _).mp e
  exact moved (congrArg Subtype.val (Equiv.congr_fun eq ⟨x,hx⟩))

end
end DFA.Descent

/-! Point orbits detect all elements of an intransitive faithful
action. Use a trivial projection of degree one in the reduction. -/
namespace DFA.Descent
noncomputable section
open Classical Equiv Function
variable {n : ℕ} {G : Type} [Group G] {u : G →* Sym n}

def Transitive (u : G →* Sym n) := ∀ x y : Fin n, ∃ g : G, u g x=y

def reached (u : G →* Sym n) (x y : Fin n) := ∃ g : G, u g x=y

lemma reached_stable (u : G →* Sym n) (x : Fin n) : Stable u (reached u x) := by
  apply stable_of_forward
  rintro g _ ⟨a,rfl⟩
  exact ⟨g*a,by rw [map_mul]; rfl⟩

lemma not_reached (no : ¬Transitive u) (x : Fin n) : ∃ y, ¬reached u x y := by
  by_contra! all
  apply no
  intro y z
  obtain ⟨a,rfl⟩ := all y
  obtain ⟨b,rfl⟩ := all z
  exact ⟨b*a⁻¹,by simp⟩

lemma move_of_ne (inj : Injective u) {g : G} (ne : g≠1) : ∃ x, u g x≠x := by
  by_contra! all
  apply ne
  apply inj
  rw [map_one]
  exact Perm.ext all

theorem intransitive (lo : 2≤n) (inj : Injective u) (no : ¬Transitive u) :
    Reduces G n := by
  let p : G →* Sym 1 := 1
  refine ⟨1,n-1,lo,by omega,by decide,by omega,by omega,p,?_⟩
  intro g ne
  obtain ⟨x,hx⟩ := move_of_ne inj (g:=g.val) (fun e => ne (Subtype.ext e))
  obtain ⟨y,miss⟩ := not_reached no x
  have size := Fintype.card_subtype_lt miss
  rw [Fintype.card_fin] at size
  obtain ⟨ρ,hρ⟩ := see_move (reached_stable u x) (g:=g.val)
    (show reached u x x from ⟨1,by rw [map_one]; rfl⟩) hx
  exact ⟨_,Nat.le_sub_one_of_lt size,ρ.comp p.ker.subtype,hρ⟩

end
end DFA.Descent

/-! In a transitive action each fiber of an equivariant quotient
has the same size. The kernel is detected on these fibers. -/
namespace DFA.Descent
noncomputable section
open Classical Equiv Function
variable {n d : ℕ} {G : Type} [Group G] {u : G →* Sym n} {p : G →* Sym d}
  {b : Fin n → Fin d}

def Commutes (u : G →* Sym n) (p : G →* Sym d) (b : Fin n → Fin d) :=
  ∀ g x, b (u g x)=p g (b x)

def HasBlocks (u : G →* Sym n) :=
  ∃ d, 1<d ∧ d<n ∧ ∃ p : G →* Sym d, ∃ b : Fin n → Fin d, Surjective b ∧ Commutes u p b

def Primitive (u : G →* Sym n) := Transitive u ∧ ¬HasBlocks u

def piece (b : Fin n → Fin d) (j : Fin d) := Fintype.card {x // b x=j}

lemma same_size (tr : Transitive u) (onto : Surjective b) (eq : Commutes u p b)
    (i j : Fin d) : piece b i=piece b j := by
  obtain ⟨x,rfl⟩ := onto i
  obtain ⟨y,rfl⟩ := onto j
  obtain ⟨g,rfl⟩ := tr x y
  apply Fintype.card_congr
  refine (u g).subtypeEquiv fun z => ?_
  rw [eq,eq,(p g).injective.eq_iff]

lemma pieces (tr : Transitive u) (onto : Surjective b) (eq : Commutes u p b)
    (i : Fin d) : d*piece b i=n := by
  have card := Fintype.card_congr (Equiv.sigmaFiberEquiv b)
  rw [Fintype.card_sigma,Fintype.card_fin] at card
  change (∑ j : Fin d, piece b j)=n at card
  simp_rw [fun j => same_size tr onto eq j i] at card
  simpa using card

lemma stable_piece (eq : Commutes u p b) (i : Fin d) :
    Stable (u.comp p.ker.subtype) (fun x => b x=i) := by
  intro g x
  change b x=i ↔ b (u g.val x)=i
  rw [eq,MonoidHom.mem_ker.mp g.property]
  rfl

theorem imprimitive (inj : Injective u) (tr : Transitive u) (blocks : HasBlocks u) :
    Reduces G n := by
  obtain ⟨d,lo,hi,p,b,onto,eq⟩ := blocks
  let i : Fin d := ⟨0,by omega⟩
  have cap := pieces tr onto eq i
  have pos : 0<piece b i := Nat.pos_of_ne_zero fun z => by rw [z,mul_zero] at cap; omega
  have lt : piece b i<n := by nlinarith
  refine ⟨d,piece b i,hi,lt,by omega,pos,cap.le,p,?_⟩
  intro g ne
  obtain ⟨x,hx⟩ := move_of_ne inj (g:=g.val) (fun e => ne (Subtype.ext e))
  exact ⟨_,(same_size tr onto eq (b x) i).le,
    see_move (stable_piece eq (b x)) (g:=g) (x:=x) rfl hx⟩

end
end DFA.Descent

/-! Degree inequalities in the subset-product case of the primitive
group theorem. -/
namespace DFA.Descent
variable {m j s n : ℕ}

lemma left_choose {a : ℕ} (lo : a≤j) (up : 2*j≤m) :
    m.choose a ≤ m.choose j := by
  induction j,lo using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma subset_degree (lo : 0<j) (up : 2*j≤m) :
    m ≤ m.choose j ∧ (1<j → m<m.choose j) := by
  constructor
  · simpa using left_choose (a:=1) lo up
  intro big
  have h : m*3≤m*(m-1) := Nat.mul_le_mul_left _ (by omega)
  apply lt_of_lt_of_le _ (left_choose (a:=2) big up)
  rw [Nat.choose_two_right]
  omega

lemma product_degree (p : 0<s) (lo : 0<j) (up : 2*j≤m)
    (deg : n=(m.choose j)^s) (special : ¬(s=1 ∧ j=1)) :
    s<n ∧ m<n ∧ s*m≤n := by
  obtain ⟨le,strict⟩ := subset_degree lo up
  have two : 2≤m := by omega
  have h : s*m≤n := by
    rw [deg]
    apply le_trans _ (Nat.pow_le_pow_left le s)
    cases s with
    | zero => omega
    | succ k =>
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left two _))
  have sm := Nat.mul_le_mul_left s two
  refine ⟨by omega,?_,h⟩
  by_cases e : s=1
  · rw [deg,e,pow_one]
    exact strict (by omega)
  have := Nat.mul_le_mul_right m (by omega : 2≤s)
  omega

end DFA.Descent

/-! The primitive group input for the degree descent. Primitive is expressed via equivariant
surjections. The product alternative records precisely the projection
and the faithful representation of its kernel in the base group. -/
namespace DFA.Descent
noncomputable section
open Classical Equiv Function
variable {n s m : ℕ} {G : Type} [Group G]

def InBase (G : Type) [Group G] (s m : ℕ) :=
  ∃ p : G →* Sym s, ∃ v : p.ker →* (Fin s → Sym m), Injective v

def ProductAction (U : Subgroup (Sym n)) :=
  ∃ m s j, 0<s ∧ 0<j ∧ 2*j≤m ∧ n=(m.choose j)^s ∧ InBase U s m ∧
    (s=1 → j=1 → alternatingGroup (Fin n) ≤ U)

/-- Consequence of Maróti, Theorem 1.1. All the exceptional
Mathieu actions have degree less than 65. -/
def Maroti :=
  ∀ n, 64<n → ∀ U : Subgroup (Sym n), Primitive U.subtype →
    Fintype.card U ≤ n^(Nat.log 2 n+1) ∨ ProductAction U

lemma base_detected (inc : InBase G s m) :
    ∃ p : G →* Sym s, Detected p.ker m := by
  obtain ⟨p,v,inj⟩ := inc
  refine ⟨p,?_⟩
  intro x ne
  have diff : ∃ i : Fin s, v x i ≠ 1 := by
    by_contra! no
    apply ne
    apply inj
    rw [map_one]
    exact funext no
  obtain ⟨i,h⟩ := diff
  let w : p.ker →* Sym m := {
    toFun := fun z => v z i
    map_one' := by rw [map_one]; rfl
    map_mul' := fun a b => by rw [map_mul]; rfl }
  exact ⟨m,le_rfl,w,h⟩

lemma from_product {U : Subgroup (Sym n)} (h : ProductAction U) :
    alternatingGroup (Fin n) ≤ U ∨ Reduces U n := by
  obtain ⟨m,s,j,p,lo,up,deg,inc,alt⟩ := h
  by_cases e : s=1 ∧ j=1
  · exact .inl (alt e.1 e.2)
  obtain ⟨d,f,cap⟩ := product_degree p lo up deg e
  exact .inr ⟨s,m,d,f,p,by omega,cap,base_detected inc⟩

lemma perm_size (n : ℕ) : Fintype.card (Sym n) ≤ n^n := by
  have h := Fintype.card_le_of_injective (fun σ : Sym n => (σ : Fin n → Fin n))
    (fun _ _ e => Perm.ext (congrFun e))
  rwa [Fintype.card_fun,Fintype.card_fin] at h

theorem primitive_cases (mrt : Maroti) (lo : 2≤n) (U : Subgroup (Sym n))
    (prim : Primitive U.subtype) :
    Fintype.card U≤smallOrder n ∨ (64<n ∧ alternatingGroup (Fin n)≤U) ∨ Reduces U n := by
  by_cases h : 64<n
  · rcases mrt n h U prim with small|prod
    · exact .inl (small.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
    exact .inr ((from_product prod).imp (fun z => ⟨h,z⟩) id)
  have b := (Fintype.card_le_of_injective U.subtype U.subtype_injective).trans (perm_size n)
  exact .inl (b.trans (Nat.pow_le_pow_right (by omega) (by omega)))

end
end DFA.Descent
