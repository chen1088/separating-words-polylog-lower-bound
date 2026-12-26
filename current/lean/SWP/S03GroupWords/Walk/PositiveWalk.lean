import SWP.S02Identities.ProbabilityCore

/-! # Finite groups, translations and reindexing -/

namespace SWP.PositiveWalk
open SWP.Probability

section

set_option genInjectivity false in
structure FinGroup (n : Nat) where
  mul : Fin n → Fin n → Fin n
  one : Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ a b c : Fin n, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a : Fin n, mul a one = a
  one_mul : ∀ a : Fin n, mul one a = a
  mul_inv : ∀ a : Fin n, mul a (inv a) = one
  inv_mul : ∀ a : Fin n, mul (inv a) a = one

namespace FinGroup

variable {n : Nat}

@[inline] def mulLeft (G : FinGroup n) (h : Fin n) (x : Fin n) : Fin n :=
  G.mul h x

theorem mulLeft_inv_left (G : FinGroup n) (h x : Fin n) :
    G.mulLeft (G.inv h) (G.mulLeft h x) = x := by
  unfold mulLeft
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

theorem mulLeft_inv_right (G : FinGroup n) (h x : Fin n) :
    G.mulLeft h (G.mulLeft (G.inv h) x) = x := by
  unfold mulLeft
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

end FinGroup

set_option genInjectivity false in
/-- A construction-friendly bijection on `Fin n`: two functions that are
mutual inverses. -/
structure FinBij (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, toFun (invFun x) = x
  right_inv : ∀ x, invFun (toFun x) = x

theorem sumFin_bijection {n : Nat} (b : FinBij n) (f : Fin n → Nat) :
    sumFin n (fun x => f (b.toFun x)) = sumFin n f := by
  rw [sumFin_eq, sumFin_eq]
  exact Equiv.sum_comp (⟨b.toFun, b.invFun, b.right_inv, b.left_inv⟩ : Fin n ≃ Fin n) f

end

section

/-! ## Total variation and the signed diameter estimate -/

def ndist (a b : Nat) : Nat := (a - b) + (b - a)

theorem ndist_comm (a b : Nat) : ndist a b = ndist b a := Nat.add_comm _ _

theorem ndist_self (a : Nat) : ndist a a = 0 := by simp [ndist]

theorem ndist_triangle (a b c : Nat) : ndist a c ≤ ndist a b + ndist b c := by
  unfold ndist
  omega

theorem ndist_add_le (a b c d : Nat) :
    ndist (a + c) (b + d) ≤ ndist a b + ndist c d := by
  unfold ndist
  omega

theorem ndist_sum_le {K : Nat} (f g : Fin K → Nat) :
    ndist (sumFin K f) (sumFin K g) ≤ sumFin K (fun i => ndist (f i) (g i)) := by
  induction K with
  | zero => simp [sumFin, ndist_self]
  | succ k ih =>
    rw [sumFin_succ, sumFin_succ, sumFin_succ]
    exact (ndist_add_le _ _ _ _).trans (Nat.add_le_add_right (ih _ _) _)

theorem ndist_const_sum_le (K a : Nat) (f : Fin K → Nat) :
    ndist (K * a) (sumFin K f) ≤ sumFin K (fun i => ndist a (f i)) := by
  rw [← sumFin_const]
  exact ndist_sum_le _ _

theorem sumFin_swap {K L : Nat} (F : Fin K → Fin L → Nat) :
    sumFin K (fun i => sumFin L (fun j => F i j)) =
      sumFin L (fun j => sumFin K (fun i => F i j)) := Probability.sumFin_swap F

variable {n a : Nat}

theorem inv_eq_of_mul_eq_one (G : FinGroup n) {x y : Fin n}
    (h : G.mul x y = G.one) : G.inv x = y := by
  calc
    G.inv x = G.mul (G.inv x) G.one := (G.mul_one (G.inv x)).symm
    _ = G.mul (G.inv x) (G.mul x y) := by rw [h]
    _ = G.mul (G.mul (G.inv x) x) y := (G.mul_assoc (G.inv x) x y).symm
    _ = G.mul G.one y := by rw [G.inv_mul x]
    _ = y := G.one_mul y

theorem inv_one (G : FinGroup n) : G.inv G.one = G.one :=
  inv_eq_of_mul_eq_one G (G.one_mul G.one)

theorem inv_inv (G : FinGroup n) (x : Fin n) : G.inv (G.inv x) = x :=
  inv_eq_of_mul_eq_one G (G.inv_mul x)

theorem inv_mul_rev (G : FinGroup n) (a b : Fin n) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply inv_eq_of_mul_eq_one G (x := G.mul a b) (y := G.mul (G.inv b) (G.inv a))
  calc
    G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))
        = G.mul (G.mul (G.mul a b) (G.inv b)) (G.inv a) :=
          (G.mul_assoc (G.mul a b) (G.inv b) (G.inv a)).symm
    _ = G.mul (G.mul a (G.mul b (G.inv b))) (G.inv a) :=
          by rw [G.mul_assoc a b (G.inv b)]
    _ = G.mul (G.mul a G.one) (G.inv a) := by rw [G.mul_inv b]
    _ = G.mul a (G.inv a) := by rw [G.mul_one a]
    _ = G.one := G.mul_inv a

def finBijComp {n : Nat} (b c : FinBij n) : FinBij n where
  toFun x := b.toFun (c.toFun x)
  invFun x := c.invFun (b.invFun x)
  left_inv x := by
    rw [c.left_inv, b.left_inv]
  right_inv x := by
    rw [b.right_inv, c.right_inv]

def mulLeftBij (G : FinGroup n) (h : Fin n) : FinBij n where
  toFun x := G.mulLeft h x
  invFun x := G.mulLeft (G.inv h) x
  left_inv x := G.mulLeft_inv_right h x
  right_inv x := G.mulLeft_inv_left h x

def mulRightBij (G : FinGroup n) (h : Fin n) : FinBij n where
  toFun x := G.mul x h
  invFun x := G.mul x (G.inv h)
  left_inv x := by
    rw [G.mul_assoc x (G.inv h) h, G.inv_mul h, G.mul_one x]
  right_inv x := by
    rw [G.mul_assoc x h (G.inv h), G.mul_inv h, G.mul_one x]

def invBij (G : FinGroup n) : FinBij n where
  toFun x := G.inv x
  invFun x := G.inv x
  left_inv x := inv_inv G x
  right_inv x := inv_inv G x

def invMulBij (G : FinGroup n) (h : Fin n) : FinBij n :=
  finBijComp (mulRightBij G h) (invBij G)

def translate (G : FinGroup n) (s : Fin n) (p : Fin n → Nat) : Fin n → Nat :=
  fun x => p (G.mulLeft (G.inv s) x)

theorem translate_mul_apply (G : FinGroup n) (s t : Fin n)
    (p : Fin n → Nat) (x : Fin n) :
    translate G s (translate G t p) x = translate G (G.mul s t) p x := by
  unfold translate FinGroup.mulLeft
  rw [inv_mul_rev G s t]
  exact congrArg p (G.mul_assoc (G.inv t) (G.inv s) x).symm

theorem translate_one_apply (G : FinGroup n) (p : Fin n → Nat) (x : Fin n) :
    translate G G.one p x = p x := by
  unfold translate FinGroup.mulLeft
  rw [inv_one G, G.one_mul]

theorem translate_inv_cancel_apply (G : FinGroup n) (s : Fin n)
    (p : Fin n → Nat) (x : Fin n) :
    translate G s (translate G (G.inv s) p) x = p x := by
  rw [translate_mul_apply, G.mul_inv s, translate_one_apply]

theorem invariant_sum_apply (G : FinGroup n) (f : Fin n → Nat) (g : Fin n) :
    sumFin n (fun x => f (G.mul (G.inv g) x)) = sumFin n f :=
  sumFin_bijection (mulLeftBij G (G.inv g)) f

def tvNum {n : Nat} (p q : Fin n → Nat) : Nat :=
  sumFin n (fun i => ndist (p i) (q i))

theorem tvNum_congr_left {n : Nat} {p q r : Fin n → Nat}
    (h : ∀ i, p i = q i) : tvNum p r = tvNum q r :=
  sumFin_congr (fun i => by rw [h i])

theorem tvNum_congr_right {n : Nat} {p q r : Fin n → Nat}
    (h : ∀ i, q i = r i) : tvNum p q = tvNum p r :=
  sumFin_congr (fun i => by rw [h i])

theorem tvNum_comm {n : Nat} (p q : Fin n → Nat) : tvNum p q = tvNum q p :=
  sumFin_congr (fun i => ndist_comm (p i) (q i))

theorem tvNum_self {n : Nat} (p : Fin n → Nat) : tvNum p p = 0 := by
  simp [tvNum, ndist_self, sumFin_const]

theorem tvNum_triangle {n : Nat} (p q r : Fin n → Nat) :
    tvNum p r ≤ tvNum p q + tvNum q r := by
  unfold tvNum
  rw [← sumFin_add]
  exact sumFin_mono fun i => ndist_triangle (p i) (q i) (r i)

theorem tvNum_translate (G : FinGroup n) (s : Fin n)
    (p q : Fin n → Nat) :
    tvNum (translate G s p) (translate G s q) = tvNum p q := by
  unfold tvNum translate
  exact sumFin_bijection (mulLeftBij G (G.inv s))
    (fun y => ndist (p y) (q y))

theorem tvNum_translate_inv (G : FinGroup n) (s : Fin n) (μ : Fin n → Nat) :
    tvNum (translate G (G.inv s) μ) μ = tvNum (translate G s μ) μ := by
  rw [← tvNum_translate G s (translate G (G.inv s) μ) μ,
    funext (translate_inv_cancel_apply G s μ), tvNum_comm]

abbrev PositiveWord (a : Nat) := List (Fin a)
abbrev SignedLetter (a : Nat) := Fin a × Bool
abbrev SignedWord (a : Nat) := List (SignedLetter a)

def evalPositive (G : FinGroup n) (S : Fin a → Fin n) : PositiveWord a → Fin n
  | [] => G.one
  | i :: w => G.mul (S i) (evalPositive G S w)

def evalLetter (G : FinGroup n) (S : Fin a → Fin n) (l : SignedLetter a) : Fin n :=
  if l.2 then S l.1 else G.inv (S l.1)

def evalWord (G : FinGroup n) (S : Fin a → Fin n) : SignedWord a → Fin n
  | [] => G.one
  | l :: w => G.mul (evalLetter G S l) (evalWord G S w)

theorem evalWord_cons (G : FinGroup n) (S : Fin a → Fin n)
    (l : SignedLetter a) (w : SignedWord a) :
    evalWord G S (l :: w) = G.mul (evalLetter G S l) (evalWord G S w) := rfl

def SignedDiameterLe (G : FinGroup n) (S : Fin a → Fin n) (d : Nat) : Prop :=
  ∀ g : Fin n, ∃ w : SignedWord a, w.length ≤ d ∧ evalWord G S w = g

def Tolerates (G : FinGroup n) (S : Fin a → Fin n)
    (μ : Fin n → Nat) (δNum δDen : Nat) : Prop :=
  ∀ i : Fin a,
    tvNum (translate G (S i) μ) μ * δDen ≤
      2 * sumFin n μ * δNum

theorem tol_letter (G : FinGroup n) (S : Fin a → Fin n)
    (μ : Fin n → Nat) (δNum δDen : Nat)
    (hT : Tolerates G S μ δNum δDen) (l : SignedLetter a) :
    tvNum (translate G (evalLetter G S l) μ) μ * δDen ≤
      2 * sumFin n μ * δNum := by
  rcases l with ⟨i, _ | _⟩
  · simpa only [evalLetter, Bool.false_eq_true, ite_false, tvNum_translate_inv] using hT i
  · exact hT i

theorem tvNum_eval_le (G : FinGroup n) (S : Fin a → Fin n)
    (μ : Fin n → Nat) (δNum δDen : Nat)
    (hT : Tolerates G S μ δNum δDen) (g : Fin n) (w : SignedWord a) :
    tvNum (translate G (G.mul g (evalWord G S w)) μ) μ * δDen ≤
      tvNum (translate G g μ) μ * δDen + (2 * sumFin n μ * δNum) * w.length := by
  induction w generalizing g with
  | nil => simp [evalWord, G.mul_one]
  | cons l w ih =>
    let t := evalLetter G S l
    have step := Nat.mul_le_mul_right δDen
      (tvNum_triangle (translate G g (translate G t μ)) (translate G g μ) μ)
    rw [Nat.add_mul, tvNum_translate, funext (translate_mul_apply G g t μ)] at step
    have h := step.trans (Nat.add_le_add_right (tol_letter G S μ δNum δDen hT l) _)
    rw [evalWord_cons, ← G.mul_assoc, List.length_cons, Nat.mul_succ]
    apply (ih (G.mul g t)).trans
    omega

theorem sumFin_mul_const_right (K c : Nat) (f : Fin K → Nat) :
    sumFin K (fun i => f i * c) = sumFin K f * c := by
  simp only [sumFin_eq, Finset.sum_mul]

theorem average_identity (G : FinGroup n) (μ : Fin n → Nat) (i : Fin n) :
    sumFin n (fun g => μ (G.mul (G.inv g) i)) = sumFin n μ :=
  sumFin_bijection (invMulBij G i) μ

theorem scaled_tv_point (G : FinGroup n) (μ : Fin n → Nat) (i : Fin n) :
    ndist (n * μ i) (sumFin n μ) ≤
      sumFin n (fun g => ndist (μ i) (translate G g μ i)) := by
  rw [← average_identity G μ i]
  exact ndist_const_sum_le n (μ i) (fun g => μ (G.mul (G.inv g) i))

theorem scaled_tv_le_sum_translate (G : FinGroup n) (μ : Fin n → Nat) :
    tvNum (fun i => n * μ i) (fun _ => sumFin n μ) ≤
      sumFin n (fun g => tvNum (translate G g μ) μ) := by
  have h := sumFin_mono (fun i => scaled_tv_point G μ i)
  rw [sumFin_swap (fun i g => ndist (μ i) (translate G g μ i))] at h
  exact h.trans_eq (sumFin_congr fun g => tvNum_comm μ (translate G g μ))

theorem translate_eval_le (G : FinGroup n) (S : Fin a → Fin n)
    (μ : Fin n → Nat) (δNum δDen : Nat)
    (hT : Tolerates G S μ δNum δDen) (g : Fin n) (w : SignedWord a)
    (hw : evalWord G S w = g) :
    tvNum (translate G g μ) μ * δDen ≤
      (2 * sumFin n μ * δNum) * w.length := by
  have h := tvNum_eval_le G S μ δNum δDen hT G.one w
  simpa only [G.one_mul, hw, funext (translate_one_apply G μ), tvNum_self,
    Nat.zero_mul, Nat.zero_add] using h

theorem uniform_bound (G : FinGroup n) (S : Fin a → Fin n)
    (μ : Fin n → Nat) (δNum δDen d : Nat)
    (hT : Tolerates G S μ δNum δDen)
    (hDiam : SignedDiameterLe G S d) :
    tvNum (fun i => n * μ i) (fun _ => sumFin n μ) * δDen ≤
      n * ((2 * sumFin n μ * δNum) * d) := by
  apply (Nat.mul_le_mul_right δDen (scaled_tv_le_sum_translate G μ)).trans
  rw [← sumFin_mul_const_right]
  apply sumFin_const_le
  intro g
  obtain ⟨w, hlen, hw⟩ := hDiam g
  exact (translate_eval_le G S μ δNum δDen hT g w hw).trans (Nat.mul_le_mul_left _ hlen)

end

section
variable {n a : Nat}

/-!
## The lazy positive-word law

The extra letter contributes the unchanged input to each step.
`wordSum` counts all choices, including repeated occurrences of the same word.
-/

def deltaNum (G : FinGroup n) : Fin n → Nat :=
  fun g => if g = G.one then 1 else 0

def stepNum (G : FinGroup n) (S : Fin a → Fin n) (p : Fin n → Nat) :
    Fin n → Nat :=
  fun g => p g + sumFin a (fun i => translate G (S i) p g)

def walkNum (G : FinGroup n) (S : Fin a → Fin n) :
    Nat → Fin n → Nat
  | 0 => deltaNum G
  | t + 1 => stepNum G S (walkNum G S t)

theorem translate_sum (G : FinGroup n) (s : Fin n) (p : Fin n → Nat) :
    sumFin n (translate G s p) = sumFin n p :=
  invariant_sum_apply G p s

theorem sumFin_stepNum (G : FinGroup n) (S : Fin a → Fin n)
    (p : Fin n → Nat) :
    sumFin n (stepNum G S p) = (a + 1) * sumFin n p := by
  unfold stepNum
  rw [sumFin_add, sumFin_swap (fun g i => translate G (S i) p g)]
  simp only [translate_sum, sumFin_const, Nat.succ_mul, Nat.add_comm]

theorem sumFin_deltaNum (G : FinGroup n) :
    sumFin n (deltaNum G) = 1 := by
  simp [deltaNum, sumFin_eq]

theorem sumFin_walkNum (G : FinGroup n) (S : Fin a → Fin n) (t : Nat) :
    sumFin n (walkNum G S t) = (a + 1) ^ t := by
  induction t with
  | zero => rw [walkNum, sumFin_deltaNum, Nat.pow_zero]
  | succ t ih => rw [walkNum, sumFin_stepNum, ih, Nat.pow_succ, Nat.mul_comm]

def wordSum (a : Nat) : Nat → (PositiveWord a → Nat) → Nat
  | 0, f => f []
  | t + 1, f =>
      wordSum a t f +
        sumFin a (fun i => wordSum a t (fun w => f (i :: w)))

theorem wordSum_const (a t : Nat) :
    wordSum a t (fun _ : PositiveWord a => 1) = (a + 1) ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [wordSum, ih, sumFin_const, Nat.pow_succ, Nat.mul_comm _ (a+1), Nat.succ_mul,
      Nat.add_comm]

theorem evalPositive_mul_eq_iff (G : FinGroup n) (S : Fin a → Fin n)
    (i : Fin a) (w : PositiveWord a) (g : Fin n) :
    (G.mul (S i) (evalPositive G S w) = g) ↔
      (evalPositive G S w = G.mul (G.inv (S i)) g) := by
  constructor
  · rintro rfl
    rw [← G.mul_assoc, G.inv_mul, G.one_mul]
  · intro h
    rw [h, ← G.mul_assoc, G.mul_inv, G.one_mul]

def inducedNum (G : FinGroup n) (S : Fin a → Fin n) (t : Nat) :
    Fin n → Nat :=
  fun g => wordSum a t
    (fun w => if evalPositive G S w = g then 1 else 0)

theorem inducedNum_walkNum (G : FinGroup n) (S : Fin a → Fin n) (t : Nat) :
    ∀ g : Fin n, inducedNum G S t g = walkNum G S t g := by
  induction t with
  | zero =>
    intro g
    simp [inducedNum, wordSum, evalPositive, walkNum, deltaNum, eq_comm]
  | succ t ih =>
    intro g
    rw [walkNum, ← funext ih]
    simp only [inducedNum, wordSum, stepNum, translate, FinGroup.mulLeft, evalPositive,
      evalPositive_mul_eq_iff]
    rfl

def Generates (G : FinGroup n) (S : Fin a → Fin n) : Prop :=
  ∀ g : Fin n, ∃ w : PositiveWord a, evalPositive G S w = g

theorem ndist_of_le {a b : Nat} (h : a ≤ b) : ndist a b = b - a := by
  simp [ndist, Nat.sub_eq_zero_of_le h]

theorem tvNum_scale {n : Nat} (c : Nat) (p q : Fin n → Nat) :
    tvNum (fun i => c * p i) (fun i => c * q i) = c * tvNum p q := by
  simp only [tvNum, ndist, ← Nat.mul_sub, ← Nat.mul_add, sumFin_mul_const]

end

end SWP.PositiveWalk
