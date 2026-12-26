import SWP.Foundations.Mathlib.Arithmetic
import SWP.Foundations.Iteration
import SWP.S03GroupWords.Walk.PositiveWalk

/-! # Conjugation, cycle lengths and abelian images -/

namespace SWP.Abelian

open SWP
open SWP.Probability
open SWP.PositiveWalk

/-! ## Additive abelian groups with explicit natural multiples -/

/-- Explicit group arguments allow different group laws on the same finite carrier. -/
abbrev AddGroup (A : Type) := AddCommGroup A

namespace AddGroup

abbrev ofTable {r : Nat} (T : FinGroup r) (swap : ∀ a b, T.mul a b = T.mul b a) :
    AddGroup (Fin r) :=
  let _ : Zero (Fin r) := ⟨T.one⟩
  let _ : Add (Fin r) := ⟨T.mul⟩
  let _ : Neg (Fin r) := ⟨T.inv⟩
  @AddCommGroup.mk _ (_root_.AddGroup.ofLeftAxioms T.mul_assoc T.one_mul T.inv_mul) swap

variable {A : Type} (G : AddGroup A)

theorem add_zero' (a : A) : G.add a G.zero = a := G.add_zero a
theorem zero_add' (a : A) : G.add G.zero a = a := G.zero_add a
theorem add_assoc' (a b c : A) : G.add (G.add a b) c = G.add a (G.add b c) :=
  G.add_assoc a b c

theorem add_neg (a : A) : G.add a (G.neg a) = G.zero := by
  let _ := G
  exact add_neg_cancel a

theorem neg_unique {x a : A} (h : G.add x a = G.zero) : x = G.neg a := by
  let _ := G
  exact (neg_eq_of_add_eq_zero_left h).symm

theorem neg_neg (a : A) : G.neg (G.neg a) = a := by
  let _ := G
  exact _root_.neg_neg a

abbrev scale (n : Nat) (a : A) := G.nsmul n a

theorem scale_zero (n : Nat) : G.scale n G.zero = G.zero := by
  let _ := G
  exact nsmul_zero n

theorem scale_succ (n : Nat) (a : A) :
    G.scale (n+1) a = G.add (G.scale n a) a := G.nsmul_succ n a

theorem scale_zero_coeff (a : A) : G.scale 0 a = G.zero := G.nsmul_zero a

theorem scale_one (a : A) : G.scale 1 a = a := by
  let _ := G
  exact one_nsmul a

theorem scale_add_arg (n : Nat) (a b : A) :
    G.scale n (G.add a b) = G.add (G.scale n a) (G.scale n b) := by
  let _ := G
  exact nsmul_add a b n

theorem scale_add (m n : Nat) (a : A) :
    G.scale (m+n) a = G.add (G.scale m a) (G.scale n a) := by
  let _ := G
  exact add_nsmul a m n

theorem scale_mul (m n : Nat) (a : A) :
    G.scale (m*n) a = G.scale m (G.scale n a) := by
  let _ := G
  exact mul_smul m n a

theorem scale_sub_one_neg {D : Nat} (hD : 1 ≤ D) {a : A}
    (ha : G.scale D a = G.zero) : G.scale (D - 1) a = G.neg a := by
  apply G.neg_unique
  rwa [← G.scale_succ, Nat.sub_add_cancel hD]

end AddGroup

/-! ## Group powers, conjugation, and fixed sets -/

section GroupPowers
variable {n : Nat} (G : FinGroup n)

def powG (x : Fin n) : Nat → Fin n
  | 0 => G.one
  | t+1 => G.mul (powG x t) x

theorem powG_zero (x : Fin n) : powG G x 0 = G.one := rfl

theorem powG_succ (x : Fin n) (t : Nat) :
    powG G x (t+1) = G.mul (powG G x t) x := rfl

theorem powG_one (x : Fin n) : powG G x 1 = x := by
  rw [powG_succ, powG_zero, G.one_mul]

theorem powG_add (x : Fin n) :
    ∀ (t i : Nat), powG G x (t+i) =
      G.mul (powG G x t) (powG G x i) := by
  intro t i
  induction i with
  | zero => rw [Nat.add_zero, powG_zero, G.mul_one]
  | succ i ih =>
    rw [Nat.add_succ, powG_succ, ih, powG_succ, G.mul_assoc]

theorem powG_comm (x : Fin n) :
    ∀ (t : Nat), G.mul (powG G x t) x = G.mul x (powG G x t) := by
  intro t
  induction t with
  | zero => rw [powG_zero, G.one_mul, G.mul_one]
  | succ t ih =>
    rw [powG_succ]
    rw [← G.mul_assoc x (powG G x t) x, ← ih]

theorem powG_inv (x : Fin n) :
    ∀ (t : Nat), powG G (G.inv x) t = G.inv (powG G x t) := by
  intro t
  induction t with
  | zero =>
    rw [powG_zero, powG_zero, inv_one]
  | succ t ih =>
    calc
      powG G (G.inv x) (t+1)
          = G.mul (G.inv (powG G x t)) (G.inv x) := by
            rw [powG_succ, ih]
      _ = G.inv (G.mul x (powG G x t)) :=
            (inv_mul_rev G x (powG G x t)).symm
      _ = G.inv (G.mul (powG G x t) x) := by rw [← powG_comm]
      _ = G.inv (powG G x (t+1)) := by rw [powG_succ]

def conjBy (g y : Fin n) : Fin n :=
  G.mul (G.mul g y) (G.inv g)

theorem conjBy_one (y : Fin n) : conjBy G G.one y = y := by
  unfold conjBy
  rw [G.one_mul, inv_one, G.mul_one]

theorem conjBy_one_elem (g : Fin n) : conjBy G g G.one = G.one := by
  unfold conjBy
  rw [G.mul_one, G.mul_inv]

theorem conjBy_mul (g x y : Fin n) :
    conjBy G g (G.mul x y) =
      G.mul (conjBy G g x) (conjBy G g y) := by
  unfold conjBy
  symm
  calc
    G.mul (G.mul (G.mul g x) (G.inv g))
        (G.mul (G.mul g y) (G.inv g))
        = G.mul (G.mul g x) (G.mul (G.inv g)
            (G.mul (G.mul g y) (G.inv g))) :=
          G.mul_assoc (G.mul g x) (G.inv g)
            (G.mul (G.mul g y) (G.inv g))
    _ = G.mul (G.mul g x)
          (G.mul (G.mul (G.inv g) (G.mul g y)) (G.inv g)) := by
          rw [G.mul_assoc (G.inv g) (G.mul g y) (G.inv g)]
    _ = G.mul (G.mul g x)
          (G.mul (G.mul (G.mul (G.inv g) g) y) (G.inv g)) := by
          rw [G.mul_assoc (G.inv g) g y]
    _ = G.mul (G.mul g x) (G.mul (G.mul G.one y) (G.inv g)) := by
          rw [G.inv_mul]
    _ = G.mul (G.mul g x) (G.mul y (G.inv g)) := by rw [G.one_mul]
    _ = G.mul g (G.mul x (G.mul y (G.inv g))) := by
          rw [G.mul_assoc g x (G.mul y (G.inv g))]
    _ = G.mul (G.mul g (G.mul x y)) (G.inv g) := by
          rw [G.mul_assoc g (G.mul x y) (G.inv g),
            G.mul_assoc x y (G.inv g)]

theorem conjBy_comp (g h y : Fin n) :
    conjBy G (G.mul g h) y = conjBy G g (conjBy G h y) := by
  unfold conjBy
  rw [inv_mul_rev G g h]
  calc
    G.mul (G.mul (G.mul g h) y) (G.mul (G.inv h) (G.inv g))
        = G.mul (G.mul g (G.mul h y)) (G.mul (G.inv h) (G.inv g)) := by
          rw [G.mul_assoc g h y]
    _ = G.mul g (G.mul (G.mul h y) (G.mul (G.inv h) (G.inv g))) :=
          G.mul_assoc g (G.mul h y) (G.mul (G.inv h) (G.inv g))
    _ = G.mul g (G.mul (G.mul (G.mul h y) (G.inv h)) (G.inv g)) := by
          rw [G.mul_assoc (G.mul h y) (G.inv h) (G.inv g)]
    _ = G.mul (G.mul g (G.mul (G.mul h y) (G.inv h))) (G.inv g) :=
          (G.mul_assoc g (G.mul (G.mul h y) (G.inv h)) (G.inv g)).symm

theorem conjBy_inv (g x : Fin n) :
    conjBy G g (G.inv x) = G.inv (conjBy G g x) := by
  symm
  apply inv_eq_of_mul_eq_one G (x := conjBy G g x)
  rw [← conjBy_mul, G.mul_inv]
  exact conjBy_one_elem G g

def conjPow (x : Fin n) (t : Nat) (y : Fin n) : Fin n :=
  conjBy G (powG G x t) y

theorem conjPow_zero (x y : Fin n) : conjPow G x 0 y = y :=
  conjBy_one G y

theorem conjPow_add (x : Fin n) (t i : Nat) (y : Fin n) :
    conjPow G x (t+i) y = conjPow G x t (conjPow G x i y) := by
  unfold conjPow
  rw [powG_add G x t i]
  exact conjBy_comp G (powG G x t) (powG G x i) y

theorem conjPow_mul (x : Fin n) (t : Nat) (a b : Fin n) :
    conjPow G x t (G.mul a b) =
      G.mul (conjPow G x t a) (conjPow G x t b) :=
  conjBy_mul G (powG G x t) a b

theorem conjPow_inv (x : Fin n) (t : Nat) (a : Fin n) :
    conjPow G x t (G.inv a) = G.inv (conjPow G x t a) :=
  conjBy_inv G (powG G x t) a

theorem conjPow_succ (x : Fin n) (t : Nat) (y : Fin n) :
    conjPow G x (t+1) y = conjBy G x (conjPow G x t y) := by
  unfold conjPow
  rw [powG_succ]
  rw [conjBy_comp G (powG G x t) x y]
  rw [← conjBy_comp G x (powG G x t) y]
  rw [← conjBy_comp G (powG G x t) x y]
  rw [powG_comm G x t]

end GroupPowers

set_option genInjectivity false in
/-- A finite faithful action of a group on `k` points. -/
structure FiniteAction (G : FinGroup n) (k : Nat) where
  act : Fin n → Fin k → Fin k
  act_one : ∀ a, act G.one a = a
  act_mul : ∀ g h a, act (G.mul g h) a = act g (act h a)
  faithful : ∀ g, (∀ a, act g a = a) → g = G.one

section FiniteActionLemmas
variable {n k : Nat} {G : FinGroup n} (A : FiniteAction G k)

theorem act_inv_left (g : Fin n) (a : Fin k) :
    A.act (G.inv g) (A.act g a) = a := by
  rw [← A.act_mul, G.inv_mul, A.act_one]

theorem act_inv_right (g : Fin n) (a : Fin k) :
    A.act g (A.act (G.inv g) a) = a := by
  rw [← A.act_mul, G.mul_inv, A.act_one]

theorem act_injective (g : Fin n) {a b : Fin k}
    (h : A.act g a = A.act g b) : a = b := by
  have h1 := congrArg (A.act (G.inv g)) h
  rw [act_inv_left A g a, act_inv_left A g b] at h1
  exact h1

theorem walk_injective {f : Fin k → Fin k}
    (hf : ∀ a b, f a = f b → a = b) :
    ∀ {a b : Fin k} (t : Nat), walk f a t = walk f b t → a = b := by
  intro a b t
  induction t generalizing a b with
  | zero => intro h; exact h
  | succ t ih =>
    intro h
    change f (walk f a t) = f (walk f b t) at h
    exact ih (hf _ _ h)

theorem act_powG (x : Fin n) :
    ∀ (t : Nat) (a : Fin k),
      A.act (powG G x t) a = walk (A.act x) a t := by
  intro t a
  induction t generalizing a with
  | zero => exact A.act_one a
  | succ t ih =>
    rw [powG_succ, powG_comm G x t]
    rw [A.act_mul, ih a]
    rfl

end FiniteActionLemmas

section CycleLengths
variable {k : Nat}

theorem walk_eq_iterate {Q : Type} (f : Q → Q) (a : Q) (n : Nat) :
    walk f a n = f^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk, ih, Function.iterate_succ_apply']

/-- The least positive return time, or zero outside the periodic points. -/
noncomputable abbrev cycleLen (f : Fin k → Fin k) (a : Fin k) : Nat :=
  Function.minimalPeriod f a

theorem periodic_of_injective {f : Fin k → Fin k}
    (hf : ∀ a b, f a = f b → a = b) (a : Fin k) : a ∈ Function.periodicPts f :=
  Function.Injective.mem_periodicPts (fun {_ _} => hf _ _) a

theorem cycleLen_pos {f : Fin k → Fin k}
    (hf : ∀ a b, f a = f b → a = b) (a : Fin k) : 1 ≤ cycleLen f a :=
  Function.minimalPeriod_pos_of_mem_periodicPts (periodic_of_injective hf a)

theorem cycleLen_le {f : Fin k → Fin k}
    (_hf : ∀ a b, f a = f b → a = b) (a : Fin k) : cycleLen f a ≤ k := by
  simpa using (Function.minimalPeriod_le_card (f := f) (x := a))

theorem cycleLen_fix {f : Fin k → Fin k}
    (_hf : ∀ a b, f a = f b → a = b) (a : Fin k) : walk f a (cycleLen f a) = a := by
  rw [walk_eq_iterate]
  exact Function.iterate_minimalPeriod

theorem cycleLen_period {f : Fin k → Fin k}
    (hf : ∀ a b, f a = f b → a = b) (a : Fin k) : walk f a (period k) = a := by
  rw [walk_eq_iterate, period_eq_factorial]
  have hp := Function.isPeriodicPt_factorial_card_of_mem_periodicPts (periodic_of_injective hf a)
  rw [Fintype.card_fin] at hp
  exact hp

end CycleLengths

section ActionPeriod
variable {n k : Nat} {G : FinGroup n} (A : FiniteAction G k)

theorem act_powG_period (x : Fin n) (a : Fin k) :
    A.act (powG G x (period k)) a = a := by
  rw [act_powG A x (period k) a]
  exact cycleLen_period (f := A.act x)
    (fun a b h => act_injective A x h) a

theorem powG_period (A : FiniteAction G k) (x : Fin n) :
    powG G x (period k) = G.one :=
  FiniteAction.faithful A (powG G x (period k))
    (fun a => act_powG_period A x a)

end ActionPeriod

/-! ## Subgroups, additive maps, and the finite-difference replacement -/

set_option genInjectivity false in
structure SubgroupP {n : Nat} (G : FinGroup n) (K : Fin n → Prop) : Prop where
  one_mem : K G.one
  mul_mem : ∀ x y, K x → K y → K (G.mul x y)
  inv_mem : ∀ x, K x → K (G.inv x)

theorem subgroup_pow_mem {n : Nat} {G : FinGroup n} {K : Fin n → Prop}
    (hK : SubgroupP G K) {x : Fin n} (hx : K x) :
    ∀ t : Nat, K (powG G x t) := by
  intro t
  induction t with
  | zero => exact hK.one_mem
  | succ t ih =>
    rw [powG_succ]
    exact hK.mul_mem _ _ ih hx

theorem subgroup_conjPow_mem {n : Nat} {G : FinGroup n} {K : Fin n → Prop}
    {x : Fin n}
    (hxnorm : ∀ y, K y → K (conjBy G x y))
    {y : Fin n} (hy : K y) :
    ∀ t : Nat, K (conjPow G x t y) := by
  intro t
  induction t with
  | zero =>
    rw [conjPow_zero]
    exact hy
  | succ t ih =>
    rw [conjPow_succ]
    exact hxnorm _ ih

set_option genInjectivity false in
structure MapHom {n : Nat} (G : FinGroup n) (K : Fin n → Prop)
    (A : Type) (H : AddGroup A) where
  map : Fin n → A
  map_one : map G.one = H.zero
  map_mul : ∀ x y, K x → K y →
    map (G.mul x y) = H.add (map x) (map y)

section MapHomLemmas
variable {n : Nat} {G : FinGroup n} {K : Fin n → Prop}
variable {A : Type} {H : AddGroup A}

theorem map_inv (hK : SubgroupP G K) (φ : MapHom G K A H)
    {x : Fin n} (hx : K x) :
    φ.map (G.inv x) = H.neg (φ.map x) := by
  apply H.neg_unique (x := φ.map (G.inv x)) (a := φ.map x)
  rw [← φ.map_mul (G.inv x) x (hK.inv_mem x hx) hx,
    G.inv_mul, φ.map_one]

theorem map_powG (hK : SubgroupP G K) (φ : MapHom G K A H)
    {x : Fin n} (hx : K x) :
    ∀ t : Nat, φ.map (powG G x t) = H.scale t (φ.map x) := by
  intro t
  induction t with
  | zero =>
    rw [powG_zero, φ.map_one, H.scale_zero_coeff]
  | succ t ih =>
    rw [powG_succ, φ.map_mul _ _ (subgroup_pow_mem hK hx t) hx, ih]
    rw [H.scale_succ t (φ.map x)]

theorem map_period_zero {k : Nat} (actF : FiniteAction G k)
    (hK : SubgroupP G K) (φ : MapHom G K A H)
    {x : Fin n} (hx : K x) :
    H.scale (period k) (φ.map x) = H.zero := by
  have hm := map_powG hK φ hx (period k)
  rw [powG_period actF x, φ.map_one] at hm
  exact hm.symm

def replaceZ {n : Nat} (G : FinGroup n) (x : Fin n) (i : Nat) (z : Fin n) : Fin n :=
  G.mul (G.inv z) (conjPow G x i z)

def conjSeq {n : Nat} {G : FinGroup n} {K : Fin n → Prop}
    {A : Type} {H : AddGroup A} (φ : MapHom G K A H)
    (x z : Fin n) : Nat → A :=
  fun t => φ.map (conjPow G x t z)

theorem diff_conjSeq_eq (hK : SubgroupP G K) (φ : MapHom G K A H)
    {x z : Fin n} (hxnorm : ∀ y, K y → K (conjBy G x y))
    (hz : K z) (i : Nat) :
    let z' := replaceZ G x i z
    ∀ t : Nat,
      H.add (H.neg (conjSeq φ x z t)) (conjSeq φ x z (t + i)) =
        conjSeq φ x z' t := by
  intro z' t
  have hz' : K z' :=
    hK.mul_mem _ _ (hK.inv_mem z hz)
      (subgroup_conjPow_mem hxnorm hz i)
  have hKzt : K (conjPow G x t z) :=
    subgroup_conjPow_mem hxnorm hz t
  have hKti : K (conjPow G x (t + i) z) :=
    subgroup_conjPow_mem hxnorm hz (t + i)
  have hconj : conjPow G x t z' =
      G.mul (G.inv (conjPow G x t z)) (conjPow G x (t + i) z) := by
    unfold z' replaceZ
    rw [conjPow_mul, conjPow_inv, ← conjPow_add]
  change H.add (H.neg (φ.map (conjPow G x t z)))
      (φ.map (conjPow G x (t + i) z)) =
    φ.map (conjPow G x t z')
  calc
    H.add (H.neg (φ.map (conjPow G x t z)))
        (φ.map (conjPow G x (t + i) z))
        = H.add (φ.map (G.inv (conjPow G x t z)))
            (φ.map (conjPow G x (t + i) z)) := by
          rw [← map_inv hK φ hKzt]
    _ = φ.map (G.mul (G.inv (conjPow G x t z))
            (conjPow G x (t + i) z)) := by
          rw [φ.map_mul _ _ (hK.inv_mem _ hKzt) hKti]
    _ = φ.map (conjPow G x t z') := by rw [← hconj]

end MapHomLemmas

end SWP.Abelian
