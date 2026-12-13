import DFA.CommonNames

/-!
# Bounds for the dictionary and the tests
-/

/-! Elementary size bookkeeping. Upper r a n means that n has
binary logarithm at most a(r+1), with zero allowed as well. -/
namespace DFA.Bounds
noncomputable section

inductive Upper (r a n : ℕ) : Prop
  | mk (le : n≤2^(a*(r+1))) : Upper r a n

variable {r a b n z s l : ℕ}

lemma Upper.out (h : Upper r a n) : n≤2^(a*(r+1)) := by cases h; assumption

lemma Upper.initial (h : n≤2^r) : Upper r 1 n :=
  ⟨h.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

lemma Upper.const (n : ℕ) : Upper r n n :=
  ⟨Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))⟩

lemma Upper.mono (h : Upper r a n) (le : a≤b) : Upper r b n :=
  ⟨h.out.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ le))⟩

lemma Upper.add (h : Upper r a n) (k : Upper r b z) : Upper r (max a b+1) (n+z) := by
  have m := ((h.mono (le_max_left a b)).out)
  have d := ((k.mono (le_max_right a b)).out)
  constructor
  rw [Nat.succ_mul,pow_add]
  exact (Nat.add_le_add m d).trans (by
    rw [← mul_two]
    exact Nat.mul_le_mul_left _ ((by decide : 2≤2^1).trans (Nat.pow_le_pow_right (by decide) (by omega))))

lemma Upper.mul (h : Upper r a n) (k : Upper r b z) : Upper r (a+b) (n*z) := by
  constructor
  rw [Nat.add_mul,pow_add]
  exact Nat.mul_le_mul h.out k.out

lemma Upper.pow (h : Upper r a n) (k : ℕ) : Upper r (a*k) (n^k) := by
  constructor
  rw [mul_right_comm,pow_mul]
  exact Nat.pow_le_pow_left h.out k

lemma Upper.plus (h : Upper r a n) : Upper r (a+1) (n+1) := by
  have one : Upper r 0 1 := ⟨by simp⟩
  exact (h.add one).mono (by omega)

lemma Upper.times (h : Upper r a n) (k : ℕ) : Upper r (k+a) (k*n) :=
  (Upper.const k).mul h

lemma Upper.right (h : Upper r a n) (k : ℕ) : Upper r (a+k) (n*k) :=
  h.mul (Upper.const k)

lemma Upper.clog (h : Upper r a n) : Nat.clog 2 n≤a*(r+1) :=
  (Nat.le_pow_iff_clog_le (by decide)).mp h.out

lemma four_depth (h : l≤a*(r+1)) : Upper r (2*a) (4^l) := by
  constructor
  rw [mul_assoc,pow_mul]
  exact Nat.pow_le_pow_right (by decide) h

end
end DFA.Bounds

/-! Quantitative bounds for the generator enlargement and the
commutator tree over arbitrary simple groups of order at most k. -/
namespace DFA.Bounds
noncomputable section
open Selector Sampling NormalWords Inverting
variable {r a n y k q f x : ℕ}

lemma short_walk (u : Upper r a x) (v : Upper r 1 k) : Upper r (a+85) (walkPrice x k k k) := by
  have h : Upper r 3 (reach k k k) := v.add (v.mul v)
  have d : Upper r 24 (rate (reach k k k)) := (h.plus.pow 2).times 16
  exact ((((d.pow 2).times 32).mul u.plus).mul h.plus).mono (by omega)

lemma short_list (u : Upper r a q) (v : Upper r 1 k) : Upper r (a+5) (listSize Unit k q) := by
  have l : Upper r 1 (Fintype.card Unit) := by rw [Fintype.card_unit]; exact Upper.const 1
  exact (((v.times 2).mul l).mul u.plus).mono (by omega)

lemma short_alphabet (u : Upper r 1 x) (v : Upper r 1 k) (h : Upper r 1 q) :
    Upper r 8 (x+listSize Unit k (q+k)) :=
  u.add (short_list (h.add v) v)

lemma short_bit (u : Upper r 8 y) (v : Upper r 1 k) (h : Upper r 1 q) :
    Upper r 172 (bitPrice y k 1 1 (checkCost k) k q k k k 1) := by
  have symbols := (v.mul v).plus.mul ((u.right 2).plus.pow 5)
  have errors := (v.times 3).add (v.times 3).plus
  have price := (((Upper.const (r:=r) 1).times 5).times 2).add errors
  have w := short_walk symbols v
  have l := (v.add (w.mul price)).right 1
  have wgt := ((((v.times 2).right 1).mul h.plus).plus.pow 2).times 4
  exact wgt.mul l

lemma short_duration (v : Upper r 1 k) : Upper r 124 (Mixed.duration k) := by
  have prod : Upper r 17 (productCost k k) :=
    v.mul (v.mul ((v.times 2).add (((v.plus.pow 2).times 4).mul (v.times 4).plus)))
  exact (((((v.mul v).plus.mul (prod.times 2)).right 2).times 2).mono (by decide))

end
end DFA.Bounds

/-! Arithmetic for the uniform compiler. The scale is
(r+1)(floor(log₂(r+1))+1) in the exponent. -/
namespace DFA.Uniform
noncomputable section
open Bounds Sampling NormalWords
variable {r a b c z n : ℕ}

def scale (r : ℕ) := r+(r+1)*Nat.log 2 (r+1)

lemma scale_eq (r : ℕ) : scale r + 1 = (r+1)*(Nat.log 2 (r+1)+1) := by
  unfold scale
  rw [Nat.mul_add, Nat.mul_one]
  omega

lemma raise (h : Upper r a n) : Upper (scale r) a n :=
  ⟨h.out.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by unfold scale; omega)))⟩

lemma scale_power (h : n≤a*(r+1)) : Upper (scale r) (11*a) ((2*overhead (width r))^n) := by
  have base : 2*overhead (width r)≤2^(11*(Nat.log 2 (r+1)+1)) := by
    have b := Nat.lt_pow_succ_log_self (by decide : 1<2) (r+1)
    have s : 2*overhead (width r)≤2^10*2^(Nat.log 2 (r+1)+1) := by
      unfold overhead width
      omega
    rw [← pow_add] at s
    exact s.trans (Nat.pow_le_pow_right (by decide) (by omega))
  constructor
  rw [scale_eq]
  apply (Nat.pow_le_pow_left base n).trans
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left _ h).trans (le_of_eq (by ring))

lemma seed_price (x : Upper r c z) : Upper r (c+90) (budget z r) := by
  have l : Upper r 1 r := Upper.initial Nat.lt_two_pow_self.le
  have h : Upper r 20 (rate r) := (l.plus.pow 2).times 16
  exact ((((h.pow 2).times 32).mul x.plus).mul l.plus).mono (by omega)

lemma base_price (x : Upper r c z) (t : Upper (scale r) a n) :
    Upper (scale r) (a+5*c+120) (baseLength z (2^r) n (budget z r)) := by
  have symbols := ((x.right 2).plus.pow 5)
  have w := raise (short_walk symbols (Upper.initial le_rfl))
  have p := ((((Upper.const (r:=scale r) 1).times 5).times 2).add t)
  have leaf := (t.add (w.mul p)).right 1
  exact ((t.add (raise (seed_price x))).add leaf).mono (by omega)

end
end DFA.Uniform

/-! A linear basicCharge for the input length, and logarithmic basicCharge
O((r+D+1)log(r+2)) for the compiler at polynomial width. -/
namespace DFA.Uniform
noncomputable section
open Bounds Sampling NormalWords Selector
variable {r a c d x q t D : ℕ}

lemma depth_price (u : Upper r c q) (h : D≤d*(r+1)) :
    treeHeight r q (fullDepth r q D) ≤ (2*c+d+15)*(r+1) := by
  have k : Upper r 1 (2^r) := Upper.initial le_rfl
  have l := (short_list u k).clog
  have p := ((k.times 2).mul u.plus).clog
  unfold treeHeight testDepth fullDepth chooseDepth
  simp only [Nat.add_mul] at *
  rw [Nat.mul_assoc 2 c]
  omega

lemma switch_price (u : Upper r c q) (v : Upper r c x)
    (h : D≤d*(r+1)) (b : Upper (scale r) a t) :
    Upper (scale r) (a+30*c+11*d+400) (switchBudget x r q (fullDepth r q D) t) := by
  have p := raise (short_walk (v.mul (v.mul (u.plus.times 4))) (Upper.initial le_rfl))
  have w := (scale_power (depth_price u h)).mul (base_price v b)
  exact (p.mul ((Upper.const 2).add w)).mono (by omega)

lemma gate_price (u : Upper r c q) (v : Upper r c x)
    (h : D≤d*(r+1)) (b : Upper (scale r) a t) :
    Upper (scale r) (a+61*c+22*d+810) (gateCost x r q D t) := by
  have z : Upper (scale r) 0 1 := ⟨by simp⟩
  have p := ((switch_price u v h z).add b).plus
  exact ((raise (short_list u (Upper.initial le_rfl))).mul (switch_price u v h p)).mono (by omega)

def basicCharge (c d : ℕ) := 61*c+22*d+810

variable {I X : Type} {G : I → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, IsSimpleGroup (G i)] [Fintype I] [Fintype X]
  {P : I → Prop} {A : X → ∀ i, G i} {z : ∀ i, G i}

structure Limited (A : X → ∀ i, G i) (r c : ℕ) : Prop where
  count : Fintype.card I≤2^(2^(c*(r+1)))
  width : Upper r c (Fintype.card X)
  size : ∀ i, Fintype.card (G i)≤2^r
  nonab : ∀ i, Nonabelian (G i)
  all : Enough (fun _ => Set.univ) A

def allowance (r a : ℕ) := 2^(a*(scale r+1))

lemma Limited.gate (ctx : Limited A r c) (len : Upper (scale r) a t) (dep : D≤d*(r+1))
    (cost : Cost (Set.range A) t z) (test : Depth (Atom (Set.range A) t) D P) :
    Cost (Set.range A) (allowance r (a+basicCharge c d)) (granted P z) := by
  have u : Upper r c (2^(c*(r+1))) := ⟨le_rfl⟩
  have h := gate_price u ctx.width dep len
  exact (universal_gate ctx.count ctx.size ctx.nonab ctx.all cost test).weaken
    ((h.mono (show a+61*c+22*d+810≤a+basicCharge c d by unfold basicCharge; omega)).out)

end
end DFA.Uniform

/-! Calculus for reading entries with short signed words. -/
namespace DFA.Uniform
noncomputable section
open Bounds Sampling NormalWords Selector
variable {I X : Type} {G : I → Type} [∀ i, Group (G i)] {A : X → ∀ i, G i}
  {r a b d t : ℕ} {u v z : ∀ i, G i} {P Q : I → Prop}

def Cheap (A : X → ∀ i, G i) (r a : ℕ) (u : ∀ i, G i) :=
  Cost (Set.range A) (allowance r a) u

def Shallow (A : X → ∀ i, G i) (r a d : ℕ) (P : I → Prop) :=
  Depth (Atom (Set.range A) (allowance r a)) (d*(r+1)) P

lemma fee (r a : ℕ) : Upper (scale r) a (allowance r a) := ⟨le_rfl⟩

lemma Cheap.of_cost (h : Cost (Set.range A) t u) (l : Upper (scale r) a t) :
    Cheap A r a u := h.weaken l.out

lemma Cheap.cost (h : Cheap A r a u) : Cost (Set.range A) (allowance r a) u := h

lemma Cheap.mono (h : Cheap A r a u) (e : a≤b) : Cheap A r b u :=
  .of_cost h.cost ((fee r a).mono e)

lemma Cheap.one : Cheap A r a 1 := Cost.one _ _

lemma Cheap.letter (x : X) : Cheap A r 0 (A x) :=
  .of_cost (Cost.letter ⟨x,rfl⟩) ⟨by simp⟩

lemma Cheap.inv (h : Cheap A r a u) : Cheap A r a u⁻¹ := h.cost.inv

lemma Cheap.mul (h : Cheap A r a u) (g : Cheap A r b v) :
    Cheap A r (max a b+1) (u*v) :=
  .of_cost (h.cost.mul g.cost) ((fee r a).add (fee r b))

lemma Cheap.conj (h : Cheap A r a u) (g : Cheap A r b v) :
    Cheap A r (max a b+2) (u*v*u⁻¹) :=
  ((h.mul g).mul h.inv).mono (by omega)

lemma Cheap.pow (h : Cheap A r a u) (l : Upper r b t) :
    Cheap A r (b+a) (u^t) := by
  have e : Cost (Set.range A) (t*allowance r a) (u^t) := by
    clear l
    induction t with
    | zero => rw [pow_zero]; exact Cost.one _ _
    | succ n ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul h.cost
  exact .of_cost e ((raise l).mul (fee r a))

lemma Cheap.eqTest (h : Cheap A r a u) (g : Cheap A r b v) :
    Shallow A r (max a b+1) 0 (fun i => u i=v i) := by
  unfold Shallow
  rw [Nat.zero_mul]
  exact atom_eq h.cost g.cost ((fee r a).add (fee r b)).out

lemma Shallow.mono {e : ℕ} (h : Shallow A r a d P) (l : a≤b) (k : d≤e) :
    Shallow A r b e P :=
  (widen h ((fee r a).mono l).out).weaken (Nat.mul_le_mul_right _ k)

lemma Shallow.iff_at (h : Shallow A r a d P) (eq : ∀ i, Q i ↔ P i) :
    Shallow A r a d Q := Depth.iff_at h eq

lemma Shallow.every {Y : Type} [Fintype Y] {p : Y → I → Prop}
    (s : Upper r b (Fintype.card Y)) (h : ∀ y, Shallow A r a d (p y)) :
    Shallow A r a (d+b) (fun i => ∀ y, p y i) := by
  unfold Shallow
  rw [Nat.add_mul]
  exact Depth.every s.out h

end
end DFA.Uniform
