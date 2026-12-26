import SWP.S03GroupWords.SimpleGroups.IntegerAnd

/-! # Uniform words for integer powers from a signed reader -/
namespace SWP.Integer
open SWP.PositiveWalk SWP.Sampling SWP.Alt
variable {a n b l u v : Nat} {G : FinGroup n} {S : Fin a → Fin n} {W : Mixed.Word a} {z : Fin n}

/-- A polynomial in the number of labels and the length of the supplied reader. -/
def price (a l : Nat) := l*(a*rowCost a l+1)

/-- Corollary 3.17. The bound is uniform over all integer exponents. -/
theorem powers (src : Source G S W) (b : Int) :
    FixedCost G (price a W.length) (fun x => Interval.power G x b) := by
  obtain ⟨p,e⟩ := Mixed.residue G b
  unfold price
  apply src.substitute (Nat.succ_pos _)
  intro i
  apply ((src.orbit i p.val).mono (Nat.le_succ _)).congr
  intro x
  rw [e x]
  rfl

theorem product_le {p q : Nat} (x : u ≤ b^p) (y : v ≤ b^q) : u*v ≤ b^(p+q) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul x y

theorem sum_le {p q : Nat} (big : 2 ≤ b) (x : u ≤ b^p) (y : v ≤ b^q) :
    u+v ≤ b^(max p q + 1) := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  have le : p ≤ max p q ∧ q ≤ max p q := by
    rw [Nat.max_def]
    by_cases h : p ≤ q
    · rw [ite_eq_left h]
      exact ⟨h,Nat.le_refl _⟩
    · rw [ite_eq_right h]
      exact ⟨Nat.le_refl _,Nat.le_of_not_ge h⟩
  rw [Nat.pow_succ]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ big)
  rw [Nat.mul_two]
  exact Nat.add_le_add (Nat.le_trans x (Nat.pow_le_pow_right pos le.1))
    (Nat.le_trans y (Nat.pow_le_pow_right pos le.2))

theorem price_le (big : 2 ≤ b) (ha : a ≤ b) (hl : l ≤ b) : price a l ≤ b^37 := by
  have id1 : b ≤ b^1 := Nat.le_of_eq (Nat.pow_one _).symm
  have lab := Nat.le_trans ha id1
  have len := Nat.le_trans hl id1
  have one : 1 ≤ b^0 := Nat.le_refl _
  have two := Nat.le_trans big id1
  have eight : 8 ≤ b^3 := Nat.pow_le_pow_left big 3
  have cube : (2*a)^3 ≤ b^6 := by
    have z := Nat.pow_le_pow_left (product_le two lab) 3
    rw [← Nat.pow_mul] at z
    exact z
  have eqb := product_le cube (sum_le big (sum_le big (sum_le big lab one) lab) one)
  have before := product_le cube (sum_le big one eqb)
  have first := product_le eight (sum_le big (sum_le big eqb before) one)
  have test := product_le eight (sum_le big (sum_le big first eqb) one)
  have part := product_le lab (sum_le big (sum_le big one test) one)
  have out := product_le len (sum_le big (sum_le big part one) part)
  exact product_le len (sum_le big (product_le lab (product_le lab out)) one)

theorem polynomial (src : Source G S W) (b : Int) :
    FixedCost G ((a+W.length)^37) (fun x => Interval.power G x b) := by
  have nonempty : 0 < W.length := by
    cases W with
    | cons _ _ => exact Nat.succ_pos _
    | nil =>
      obtain ⟨x,y,ne⟩ := src.simple.1
      have all (z) : z = G.one := (src.reader z).symm
      exact (ne ((all _).trans (all _).symm)).elim
  exact (powers src b).mono (price_le (Nat.add_le_add src.nonempty nonempty)
    (Nat.le_add_right _ _) (Nat.le_add_left _ _))

end SWP.Integer
