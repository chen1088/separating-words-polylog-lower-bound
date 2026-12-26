import SWP.S05SimpleGroups.SignatureDot

/-! # Linear maps separating every small set of signatures -/
namespace SWP.Signature
open SWP.Sampling
variable {m d l k b t a h p : Nat}

def applyMap (A : Matrix m) (x : Vec m) := A.map fun a => dot m a x

theorem value_length (A : Matrix m) (x : Vec m) : (applyMap A x).length = A.length :=
  List.length_map _

theorem equal_rows {A : Matrix m} {x y : Vec m} (e : applyMap A x = applyMap A y) :
    ∀ a, a ∈ A → dot m a x = dot m a y := by
  induction A with
  | nil => exact fun _ h => nomatch h
  | cons b A ih =>
    change dot m b x :: applyMap A x = dot m b y :: applyMap A y at e
    intro a ha
    have h := List.cons.inj e
    cases ha with
    | head => exact h.1
    | tail _ u => exact ih h.2 _ u

/-- A fixed list of matrices works for every subset of every signature
domain, represented by a list of length at most p. The list may also
have repetitions. Each output bit has an explicit XOR circuit. -/
structure Perfect (L : List (Matrix m)) (p d h : Nat) : Prop where
  maps : ∀ A, A ∈ L → (∀ x, (applyMap A x).length = d) ∧ realizes A h
  hit : ∀ {l}, l ≤ p → ∀ v : Fin l → Vec m,
    ∃ A ∈ L, ∀ i j, applyMap A (v i) = applyMap A (v j) → ∀ s, v i s = v j s

theorem Family.perfect {L : List (Matrix m)} (f : Family p d L) (fit : m ≤ 2^h) :
    Perfect L p d h := by
  refine ⟨fun A hA => ⟨fun x => (value_length _ x).trans (f.rows A hA),realized A fit⟩,?_⟩
  intro l le v
  obtain ⟨A,hA,sep⟩ := f.separates le v
  exact ⟨A,hA,fun i j eq => sep i j (equal_rows eq)⟩

/-- Lemma 5.16. Both dimension bounds are explicit. The family is
chosen before the short lists to be separated. -/
theorem signature_maps (big : 2 ≤ k) (size : m ≤ k^b) :
    ∃ t d, k ≤ 2^t ∧ 2^t < 2*k ∧ d ≤ 6+4*t ∧ 40*k^4 ≤ 2^d ∧ 2^d < 80*k^4 ∧
      ∃ L : List (Matrix m), L.length = m*(2*k^2)+1 ∧ L.length ≤ k^(b+4) ∧
        Perfect L (2*k^2) d (t*b) := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  obtain ⟨t,_,le,small⟩ := ceil pos (Growth.le_two_pow k)
  obtain ⟨d,dim,low,high⟩ := dimension pos le
  obtain ⟨L,f⟩ := family m (Nat.le_trans (pair_bound k) low)
  have depth := Nat.le_trans size (Nat.pow_le_pow_left le b)
  rw [← Nat.pow_mul] at depth
  exact ⟨t,d,le,small,dim,low,high,L,f.size,
    Nat.le_trans (Nat.le_of_eq f.size) (polynomial big size),f.perfect depth⟩

end SWP.Signature
