import SWP.S07OrbitRouting.Presentations.AdjacentOpposite
import SWP.S03GroupWords.SimpleGroups.PairCounting

/-! # The explicit doubling by the inversion automorphism

Using `G × C₂`, multiplication is `(g,ε)(h,δ) =
(g σ^ε(h), ε+δ)`.  The old group embeds as a subgroup and the new involution
implements reversal.  The existing constructive product numbering is reused.
-/

namespace SWP.AdjacentSemidirect

open SWP.PositiveWalk SWP.AdjacentPairRules SWP.AdjacentOpposite
open SWP SWP.Counting
open SWP.Gain
open SWP.Extract (pack)

variable {n k : Nat} {G : FinGroup n}

def bitZero : Fin 2 := ⟨0,by decide⟩
def bitOne : Fin 2 := ⟨1,by decide⟩

theorem bit_cases (b : Fin 2) : b = bitZero ∨ b = bitOne := by
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b.isLt) with
  | inl he => exact Or.inr (Fin.ext he)
  | inr hlt => exact Or.inl (Fin.ext (Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ hlt)))

/-- The operation on the two-element group. -/
def join (x y : Fin 2) : Fin 2 :=
  if x = bitZero then y else if y = bitZero then x else bitZero

theorem join_zero_left (x : Fin 2) : join bitZero x = x := rfl

theorem bitOne_ne_zero : bitOne ≠ bitZero := by
  intro e
  exact Nat.noConfusion (congrArg Fin.val e)

theorem join_one_zero : join bitOne bitZero = bitOne := by
  unfold join
  rw [ite_eq_right bitOne_ne_zero, ite_eq_left rfl]

theorem join_one_one : join bitOne bitOne = bitZero := by
  unfold join
  rw [ite_eq_right bitOne_ne_zero, ite_eq_right bitOne_ne_zero]

theorem join_zero_one : join bitZero bitOne = bitOne :=
  join_zero_left bitOne

theorem join_zero_right (x : Fin 2) : join x bitZero = x := by
  rcases bit_cases x with rfl | rfl <;> rfl

theorem join_self (x : Fin 2) : join x x = bitZero := by
  rcases bit_cases x with rfl | rfl <;> rfl

theorem join_assoc (x y z : Fin 2) : join (join x y) z = join x (join y z) := by
  rcases bit_cases x with rfl | rfl <;>
    rcases bit_cases y with rfl | rfl <;>
      rcases bit_cases z with rfl | rfl <;> rfl

/-- Conjugator action, with the twist exactly on the nonzero bit. -/
def twist {a : Nat → Fin n} (T : Twist G a k) (b : Fin 2) (x : Fin n) : Fin n :=
  if b = bitZero then x else T.apply x

theorem twist_zero {a : Nat → Fin n} (T : Twist G a k) (x : Fin n) :
    twist T bitZero x = x := rfl

theorem twist_onebit {a : Nat → Fin n} (T : Twist G a k) (x : Fin n) :
    twist T bitOne x = T.apply x := rfl

theorem twist_mul {a : Nat → Fin n} (T : Twist G a k) (b x y) :
    twist T b (G.mul x y) = G.mul (twist T b x) (twist T b y) := by
  rcases bit_cases b with rfl | rfl
  · rfl
  · exact T.mul x y

theorem twist_join {a : Nat → Fin n} (T : Twist G a k) (b c x) :
    twist T (join b c) x = twist T b (twist T c x) := by
  rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl
  · rfl
  · rfl
  · rfl
  · change x = T.apply (T.apply x)
    exact (T.square x).symm

theorem twist_one {a : Nat → Fin n} (T : Twist G a k) (b) :
    twist T b G.one = G.one := by
  rcases bit_cases b with rfl | rfl
  · rfl
  · exact T.one

/-- Semidirect multiplication uses the flag of the left factor. -/
def rawMul {a : Nat → Fin n} (D : Pair n 2) (T : Twist G a k)
    (x y : Fin (n*2)) : Fin (n*2) :=
  pack (G.mul (D.left x) (twist T (D.right x) (D.left y)))
    (join (D.right x) (D.right y))

def rawInv {a : Nat → Fin n} (D : Pair n 2) (T : Twist G a k)
    (x : Fin (n*2)) : Fin (n*2) :=
  pack (twist T (D.right x) (G.inv (D.left x))) (D.right x)

/-- This theorem is decoupled from the table constructor, making the only
remaining proofs little equations on explicitly numbered pairs. -/
theorem rawMul_assoc {a : Nat → Fin n} (D : Pair n 2) (T : Twist G a k)
    (x y z : Fin (n*2)) :
    rawMul D T (rawMul D T x y) z = rawMul D T x (rawMul D T y z) := by
  unfold rawMul
  rw [D.fst, D.snd, D.fst, D.snd, twist_mul, twist_join,
    G.mul_assoc, join_assoc]

def table {a : Nat → Fin n} (D : Pair n 2) (T : Twist G a k) : FinGroup (n*2) where
  mul := rawMul D T
  one := pack G.one bitZero
  inv := rawInv D T
  mul_assoc := rawMul_assoc D T
  mul_one x := by
    unfold rawMul
    rw [D.fst, D.snd, twist_one, G.mul_one, join_zero_right, D.recover]
  one_mul x := by
    unfold rawMul
    rw [D.fst, D.snd, twist_zero, G.one_mul, join_zero_left, D.recover]
  mul_inv x := by
    unfold rawMul rawInv
    rw [D.fst, D.snd, ← twist_join, join_self, twist_zero, G.mul_inv]
  inv_mul x := by
    unfold rawMul rawInv
    rw [D.fst, D.snd, ← twist_mul, G.inv_mul, twist_one, join_self]

/-- The original group, embedded on the zero bit. -/
def embed (x : Fin n) : Fin (n*2) :=
  pack x bitZero

theorem embed_mul {a : Nat → Fin n} (D : Pair n 2) (T : Twist G a k)
    (x y : Fin n) :
    (table D T).mul (embed x) (embed y) =
      embed (G.mul x y) := by
  change rawMul D T (pack x bitZero) (pack y bitZero) =
    pack (G.mul x y) bitZero
  unfold rawMul
  rw [D.fst, D.snd, twist_zero, D.fst, D.snd, join_zero_left]

def pointing (G : FinGroup n) : Fin (n*2) :=
  pack G.one bitOne

theorem pointing_square {a : Nat → Fin n} (D : Pair n 2) (T : Twist G a k) :
    (table D T).mul (pointing G) (pointing G) =
      (table D T).one := by
  change rawMul D T (pack G.one bitOne) (pack G.one bitOne) =
    pack G.one bitZero
  unfold rawMul
  rw [D.fst, D.snd, twist_one, G.one_mul, join_self]

/-- A left involution factor reduces to the nonzero embedded copy. -/
theorem left_pointing_mul {a : Nat → Fin n} (D : Pair n 2) (T : Twist G a k)
    (x : Fin n) :
    rawMul D T (pack G.one bitOne) (pack x bitZero) = pack (T.apply x) bitOne := by
  unfold rawMul
  rw [D.fst, D.snd, twist_onebit, D.fst, D.snd, G.one_mul, join_one_zero]

theorem right_pointing_mul {a : Nat → Fin n} (D : Pair n 2) (T : Twist G a k)
    (x : Fin n) :
    rawMul D T (pack x bitOne) (pack G.one bitOne) = pack x bitZero := by
  unfold rawMul
  rw [D.fst, D.snd, twist_onebit, D.fst, D.snd, T.one, G.mul_one, join_one_one]

theorem zero_rawInv {a : Nat → Fin n} (D : Pair n 2) (T : Twist G a k)
    (x : Fin n) : rawInv D T (pack x bitZero) = pack (G.inv x) bitZero := by
  unfold rawInv
  rw [D.fst, D.snd, twist_zero]

theorem zero_pointing_mul {a : Nat → Fin n} (D : Pair n 2) (T : Twist G a k)
    (x : Fin n) :
    rawMul D T (pack x bitZero) (pack G.one bitOne) = pack x bitOne := by
  unfold rawMul
  rw [D.fst, D.snd, twist_zero, D.fst, D.snd, G.mul_one, join_zero_one]

/-- Reversal is a direct computation, not a new relation axiom. -/
theorem embed_reversal {a : Nat → Fin n} (D : Pair n 2) (T : Twist G a k)
    (i : Nat) (hi : i < k) :
    (table D T).mul ((table D T).mul (pointing G)
      (embed (a i))) (pointing G) =
        (table D T).inv (embed (a i)) := by
  change rawMul D T (rawMul D T (pack G.one bitOne) (pack (a i) bitZero))
    (pack G.one bitOne) = rawInv D T (pack (a i) bitZero)
  rw [left_pointing_mul, right_pointing_mul, zero_rawInv, T.generators i hi]

theorem embed_inv {a : Nat -> Fin n} (D : Pair n 2) (T : Twist G a k) (x : Fin n) :
    (table D T).inv (embed x) = embed (G.inv x) := by
  change rawInv D T (pack x bitZero) = pack (G.inv x) bitZero
  unfold rawInv
  rw [D.fst, D.snd, twist_zero]

theorem embed_mulPow {a : Nat -> Fin n} (D : Pair n 2) (T : Twist G a k)
    (x : Fin n) (m : Nat) :
    mulPow (table D T) (embed x) m =
      embed (mulPow G x m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [mulPow, mulPow, ih, embed_mul]

/-- The embedded original generators really satisfy all of `Data`. -/
theorem extension_data {a : Nat -> Fin n} (D : Pair n 2) (T : Twist G a k)
    (R : Relators G a k) :
        Data (table D T) (fun i => embed (a i))
          (pointing G) k := {
  first := by rw [R.first]; rfl
  reversal_square := pointing_square D T
  conjugates := embed_reversal D T
  relators i j hi hj hne := by
    calc
      mulPow (table D T)
          ((table D T).mul (embed (a i))
            ((table D T).inv (embed (a j)))) (exponent i j) =
          mulPow (table D T)
            (embed (G.mul (a i) (G.inv (a j)))) (exponent i j) := by
              rw [embed_inv, embed_mul]
      _ = embed
          (mulPow G (G.mul (a i) (G.inv (a j))) (exponent i j)) :=
            embed_mulPow D T _ _
      _ = (table D T).one := by rw [R.products i j hi hj hne]; rfl
}

/-- The pair alphabet used for extension generation. -/
def pairs {a : Nat -> Fin n} (D : Pair n 2) (T : Twist G a k)
    (i : Nat) : Fin (n*2) :=
  (table D T).mul (embed (a i)) (pointing G)

theorem pair_zero {a : Nat -> Fin n} (D : Pair n 2) (T : Twist G a k)
    (U : Universal G a k) : pairs D T 0 = pointing G := by
  unfold pairs
  rw [U.relations.first]
  change (table D T).mul ((table D T).one) (pointing G) = _
  exact (table D T).one_mul _

theorem original_as_pair {a : Nat -> Fin n} (D : Pair n 2) (T : Twist G a k)
    (U : Universal G a k) {i : Nat} (hi : i < k) :
    (table D T).mul (pairs D T i) (pairs D T 0) = embed (a i) := by
  let E := extension_data D T U.relations
  have hz : embed (a 0) = (table D T).one := by
    rw [U.relations.first]; rfl
  calc
    (table D T).mul (pairs D T i) (pairs D T 0) =
        (table D T).mul (embed (a i))
          ((table D T).inv (embed (a 0))) :=
      AdjacentPairRules.pair_product (a := fun i => embed (a i))
        (t := pointing G) E hi (Nat.zero_lt_of_lt hi)
    _ = embed (a i) := by rw [hz, inv_one, (table D T).mul_one]

/-- The inverse original letter uses the two pair symbols in reverse order. -/
theorem inverse_original_as_pair {a : Nat -> Fin n} (D : Pair n 2) (T : Twist G a k)
    (U : Universal G a k) {i : Nat} (hi : i < k) :
    (table D T).mul (pairs D T 0) (pairs D T i) =
      embed (G.inv (a i)) := by
  let E := extension_data D T U.relations
  have hz : embed (a 0) = (table D T).one := by
    rw [U.relations.first]; rfl
  calc
    (table D T).mul (pairs D T 0) (pairs D T i) =
        (table D T).mul (embed (a 0))
          ((table D T).inv (embed (a i))) :=
      AdjacentPairRules.pair_product (a := fun i => embed (a i))
        (t := pointing G) E (Nat.zero_lt_of_lt hi) hi
    _ = (table D T).inv (embed (a i)) := by
      rw [hz, (table D T).one_mul]
    _ = embed (G.inv (a i)) := embed_inv D T _

/-- Original signed letters are uniformly replaceable by two positive pair
letters `b_i b₀`, or `b₀ b_i` for an inverse. -/
def pairWords {a : Nat -> Fin n} (D : Pair n 2) (T : Twist G a k) (z : Fin k) :
    SignedWord k -> SignedWord k
  | [] => []
  | (i,true) :: w => (i,true) :: (z,true) :: pairWords D T z w
  | (i,false) :: w => (z,true) :: (i,true) :: pairWords D T z w

theorem eval_pairWords {a : Nat -> Fin n} (D : Pair n 2) (T : Twist G a k)
    (z : Fin k) (hz : z.val = 0) (U : Universal G a k) (w : SignedWord k) :
    evalWord (table D T) (fun i => pairs D T i.val) (pairWords D T z w) =
      embed (evalWord G (fun i => a i.val) w) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
      obtain ⟨i,s⟩ := l
      cases s with
      | true =>
          change (table D T).mul (pairs D T i) ((table D T).mul (pairs D T z.val)
            (evalWord (table D T) (fun i => pairs D T i.val) (pairWords D T z w))) =
              embed (G.mul (a i.val) (evalWord G (fun i => a i.val) w))
          rw [← (table D T).mul_assoc, hz, original_as_pair D T U i.isLt,
            ih, embed_mul]
      | false =>
          change (table D T).mul (pairs D T z.val) ((table D T).mul (pairs D T i)
            (evalWord (table D T) (fun i => pairs D T i.val) (pairWords D T z w))) =
              embed (G.mul (G.inv (a i.val))
                (evalWord G (fun i => a i.val) w))
          rw [← (table D T).mul_assoc, hz, inverse_original_as_pair D T U i.isLt,
            ih, embed_mul]

/-- Every `(g,0)` is in the even embedding and every `(g,1)` is obtained
after multiplying that word by `b₀`, so the pair letters generate the entire
doubling, not merely its embedded half. -/
theorem extension_generate {a : Nat -> Fin n} (D : Pair n 2) (T : Twist G a k)
    (hk : 0 < k) (U : Universal G a k) (z : Fin (n*2)) :
    ∃ w : SignedWord k, evalWord (table D T) (fun i => pairs D T i.val) w = z := by
  obtain ⟨w,hw⟩ := U.generate (D.left z)
  let z0 : Fin k := ⟨0,hk⟩
  rcases bit_cases (D.right z) with hz | hz
  · have he : pack (D.left z) bitZero = z := by
      calc
        pack (D.left z) bitZero = pack (D.left z) (D.right z) := by rw [hz]
        _ = z := D.recover z
    exact ⟨pairWords D T z0 w, (eval_pairWords D T z0 rfl U w).trans
      ((congrArg embed hw).trans he)⟩
  · refine ⟨pairWords D T z0 w ++ [(z0,true)],?_⟩
    rw [CosetWords.eval_append, eval_pairWords D T z0 rfl U w]
    rw [CosetWords.eval_single]
    change (table D T).mul (embed (evalWord G (fun i => a i.val) w))
      (pairs D T 0) = z
    rw [pair_zero D T U, hw]
    change rawMul D T (pack (D.left z) bitZero) (pack G.one bitOne) = z
    have hp : rawMul D T (pack (D.left z) bitZero) (pack G.one bitOne) =
        pack (D.left z) bitOne := by
      unfold rawMul
      exact zero_pointing_mul D T (D.left z)
    calc
      rawMul D T (pack (D.left z) bitZero) (pack G.one bitOne) =
          pack (D.left z) bitOne := hp
      _ = pack (D.left z) (D.right z) := by rw [hz]
      _ = z := D.recover z

/-- Literal upper half-factorial order bound for the universal presentation. -/
theorem original_twice_order_le {a : Nat -> Fin n} (D : Pair n 2)
    (T : Twist G a k) (hk : 0 < k) (U : Universal G a k) : 2*n ≤ period (k+1) := by
  have bound := AdjacentPairRules.extension_order_le
    (extension_data D T U.relations) (extension_generate D T hk U)
  rw [Nat.mul_comm]
  exact bound

end SWP.AdjacentSemidirect
