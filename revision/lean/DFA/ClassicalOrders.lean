import DFA.TableChecks

/-!
# The finite list and the classical order formulas
-/

/-! Exact pairs (group order, outer automorphism order) for the finite
list. The entries after the first row are from the ATLAS. -/
namespace DFA.Verification.Catalogue

def finiteCases : List (ℕ × ℕ) :=
  [ -- Alt(5), Alt(6), Alt(7), Alt(8), PSL(2,7)
    (60,2), (360,4), (2520,2), (20160,2), (168,2),
    -- M11, M12, M22, M23, M24
    (7920,1), (95040,2), (443520,2), (10200960,1), (244823040,1),
    -- J1, J2, J3, J4
    (175560,1), (604800,2), (50232960,2), (86775571046077562880,1),
    -- Co1, Co2, Co3
    (4157776806543360000,1), (42305421312000,1), (495766656000,1),
    -- HS, McL, Suz, He, HN
    (44352000,2), (898128000,2), (448345497600,2), (4030387200,2), (273030912000000,2),
    -- Th, O'N, Ru, Ly
    (90745943887872000,1), (460815505920,2), (145926144000,1), (51765179004000000,1),
    -- Fi22, Fi23, Fi24'
    (64561751654400,2), (4089470473293004800,1), (1255205709190661721292800,2),
    -- Baby Monster, Monster
    (4154781481226426191177580544000000,1),
    (808017424794512875886459904961710757005754368000000000,1),
    -- Tits
    (17971200,2) ]

lemma finite_bounds {o b : ℕ} (h : (o,b) ∈ finiteCases) : OrderData o b ∧ o ≤ 2^256 := by
  have ok : ∀ a ∈ finiteCases, 16<a.1 ∧ a.1≤2^256 ∧ a.2≤4 := by decide
  obtain ⟨lo,hi,out⟩ := ok _ h
  exact ⟨.small (.inl ⟨lo,out⟩),hi⟩

end DFA.Verification.Catalogue

/-! Conventions for the order tables. Clear the central denominator
before working in the natural numbers. -/
namespace DFA.Verification.Catalogue
open Finset
variable {q f o b z u v w m n : ℕ}

def primePower (q f : ℕ) : Prop := 0<f ∧ ∃ p : ℕ, p.Prime ∧ q=p^f

lemma primePower.field (h : primePower q f) : fieldSize q f := by
  obtain ⟨pos,p,hp,rfl⟩ := h
  exact ⟨pos,Nat.pow_le_pow_left hp.two_le _⟩

lemma order_lower (q2 : 2≤q) (size : z*o=q^u*m) (h : v≤u) (big : z<m) : q^v<o := by
  apply (Nat.pow_le_pow_right (by omega : 0<q) h).trans_lt
  apply Nat.lt_of_mul_lt_mul_left (a:=z)
  rw [size,Nat.mul_comm z]
  exact Nat.mul_lt_mul_of_pos_left big (by positivity)

lemma order_upper (q2 : 2≤q) (size : z*o=q^u*m) (pos : 0<z)
    (bound : m≤q^v) (sum : u+v≤w) : o≤q^w := by
  apply (Nat.le_mul_of_pos_left o pos).trans
  rw [size]
  apply (Nat.mul_le_mul_left _ bound).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by omega) sum

lemma power_two (q2 : 2≤q) (pos : 1≤n) : 2≤q^n :=
  q2.trans (Nat.le_self_pow (by omega) _)

lemma power_plus (q2 : 2≤q) (n : ℕ) : q^n+1≤q^(n+1) := by
  rw [pow_succ]
  have one : 1≤q^n := Nat.one_le_pow _ _ (by omega)
  exact (show q^n+1≤q^n*2 by omega).trans (Nat.mul_le_mul_left _ q2)

lemma product_upper {a : ℕ → ℕ} (h : ∀ j<n, a j≤q^v) :
    ∏ j ∈ range n, a j ≤ q^(v*n) := by
  rw [pow_mul,←card_range n,← Finset.prod_const,card_range]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => h _ (mem_range.mp hj)

lemma product_prefix {a : ℕ → ℕ} (h : ∀ j, 1≤a j) (le : m≤n) :
    ∏ j ∈ range m, a j ≤ ∏ j ∈ range n, a j := by
  induction n,le using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [Finset.prod_range_succ]
    exact ih.trans (Nat.le_mul_of_pos_right _ (h n))

end DFA.Verification.Catalogue

/-! Linear and unitary order formulas. The Boolean parameter is true
for a unitary group. -/
namespace DFA.Verification.Catalogue
open Finset
variable {q d o b f : ℕ} {tw : Bool}

def linearFactor (q : ℕ) (tw : Bool) (j : ℕ) :=
  if tw=true ∧ j%2=1 then q^j+1 else q^j-1

def linearPart (q : ℕ) (tw : Bool) (d : ℕ) :=
  ∏ j ∈ range (d-1), linearFactor q tw (j+2)

def linearCenter (q : ℕ) (tw : Bool) (d : ℕ) := Nat.gcd d (linearFactor q tw 1)

lemma linear_factor_bounds (q2 : 2≤q) (tw : Bool) {j : ℕ} (p : 1≤j) :
    1≤linearFactor q tw j ∧ linearFactor q tw j≤q^(j+1) := by
  have hi := power_plus q2 j
  have lo := power_two q2 p
  unfold linearFactor
  split <;> omega

lemma linear_center_bounds (q2 : 2≤q) (tw : Bool) (d3 : 3≤d) :
    0<linearCenter q tw d ∧ linearCenter q tw d ≤ d ∧ linearCenter q tw d ≤ q+1 := by
  have a := linear_factor_bounds q2 tw (le_refl 1)
  have h : 0<d := by omega
  refine ⟨Nat.gcd_pos_of_pos_left _ h,Nat.gcd_le_left _ h,(Nat.gcd_le_right (m:=d) _ a.1).trans ?_⟩
  unfold linearFactor
  rw [pow_one]
  split <;> omega

lemma linear_part_lo (q2 : 2≤q) (tw : Bool) (d3 : 3≤d) :
    (q^2-1)*(q^3-1) ≤ linearPart q tw d := by
  have h := product_prefix (a:=fun j => linearFactor q tw (j+2))
    (fun _ => (linear_factor_bounds q2 tw (by omega)).1) (by omega : 2≤d-1)
  apply le_trans _ h
  cases tw <;> simp [prod_range_succ,linearFactor]
  exact Nat.mul_le_mul_left _ (by omega)

lemma linear_part_hi (q2 : 2≤q) (tw : Bool) (d3 : 3≤d) :
    linearPart q tw d ≤ q^((d+1)*(d-1)) := by
  apply product_upper
  intro j hj
  exact (linear_factor_bounds q2 tw (show 1≤j+2 by omega)).2.trans
    (Nat.pow_le_pow_right (by omega) (by omega))

lemma linear_strict (q2 : 2≤q) (tw : Bool) (d3 : 3≤d) :
    linearCenter q tw d < linearPart q tw d := by
  have a : q+1 ≤ q^2-1 := by
    have : 2*q≤q^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ q2
    omega
  have c : 8≤q^3 := Nat.pow_le_pow_left q2 3
  have lt : q+1 < (q+1)*(q^3-1) := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<q^3-1) (by omega : 0<q+1)
  exact (linear_center_bounds q2 tw d3).2.2.trans_lt
    ((lt.trans_le (Nat.mul_le_mul_right _ a)).trans_le (linear_part_lo q2 tw d3))

theorem linear_conditions (pp : primePower q f) (d3 : 3≤d) (start : d=3 → 3≤q)
    (size : linearCenter q tw d*o=q^(d*(d-1)/2)*linearPart q tw d)
    (out : b=2*linearCenter q tw d*f) : linearLower q d o ∧ b≤2*d*f := by
  have q2 := pp.field.two
  obtain ⟨_,le,_⟩ := linear_center_bounds q2 tw d3
  have lower : q^(d*(d-1)/2)<o :=
    order_lower q2 size le_rfl (linear_strict q2 tw d3)
  have extra := size.ge.trans (Nat.mul_le_mul_right o le)
  refine ⟨⟨lower,?_,?_⟩,?_⟩
  · intro e
    refine ⟨start e,?_⟩
    subst d
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (linear_part_lo q2 tw (le_refl 3))).trans extra
  · intro e
    subst d
    rw [Nat.mul_assoc,Nat.mul_assoc]
    apply le_trans _ extra
    apply Nat.mul_le_mul_left
    have h : linearPart q tw 4 = linearPart q tw 3*(q^4-1) := by
      simp [linearPart,prod_range_succ,linearFactor]
    rw [h,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (linear_part_lo q2 tw (by decide : 3≤3))
  rw [out]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)

theorem linear_orders (pp : primePower q f) (d3 : 3≤d) (start : d=3 → 3≤q)
    (size : linearCenter q tw d*o=q^(d*(d-1)/2)*linearPart q tw d)
    (out : b=2*linearCenter q tw d*f) : OrderData o b ∧ o≤q^(2*d^2) := by
  have q2 := pp.field.two
  obtain ⟨lo,hi⟩ := linear_conditions pp d3 start size out
  have pos := (linear_center_bounds q2 tw d3).1
  refine ⟨.linearUnitary q f d pp.field d3 lo hi,
    order_upper q2 size pos (linear_part_hi q2 tw d3) ?_⟩
  have h : d*(d-1) ≤ d^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
  have h' : (d+1)*(d-1) ≤ d^2 := by
    rw [Nat.mul_sub_left_distrib,Nat.add_mul,one_mul,mul_one,pow_two]; omega
  omega

theorem line_orders (pp : primePower q f) (q8 : 8≤q)
    (size : Nat.gcd 2 (q-1)*o=q*(q^2-1))
    (out : b=Nat.gcd 2 (q-1)*f) : OrderData o b ∧ o≤q^(2*2^2) := by
  have le := Nat.gcd_le_left (q-1) (by decide : 0<2)
  refine ⟨.projectiveLine q f pp.field q8 (size.ge.trans (Nat.mul_le_mul_right _ le))
    (out.le.trans (Nat.mul_le_mul_right _ le)),?_⟩
  exact order_upper pp.field.two (u:=1) (m:=q^2-1)
    (by simpa using size) (Nat.gcd_pos_of_pos_left (q-1) (by decide : 0<2))
    (by omega : q^2-1≤q^2) (by decide)

end DFA.Verification.Catalogue

/-! Type B and C have the same order formulas. The extra factor in
rank two and even characteristic comes from the graph-field automorphism.
For type D the Boolean parameter is true for the minus type. -/
namespace DFA.Verification.Catalogue
open Finset
variable {q f t o b : ℕ} {minus : Bool}

def evenPart (q t : ℕ) := ∏ j ∈ range t, (q^(2*(j+1))-1)

lemma even_part_lo (q2 : 2≤q) (pos : 1≤t) : 3 ≤ evenPart q t := by
  have h : 3≤q^2-1 := by have : 4≤q^2 := Nat.pow_le_pow_left q2 2; omega
  have z (j : ℕ) : 1≤q^(2*(j+1))-1 := by
    have := power_two q2 (show 1≤2*(j+1) by omega)
    omega
  have m := product_prefix z pos
  apply le_trans _ m
  simpa using h

lemma even_part_hi (q2 : 2≤q) (t : ℕ) : evenPart q t ≤ q^(2*t*t) := by
  apply product_upper
  intro j hj
  exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))

def sympOuter (q f t : ℕ) :=
  (if t=2 ∧ 2∣q then 2 else 1)*Nat.gcd 2 (q-1)*f

lemma symp_outer_le (q2 : 2≤q) (t f : ℕ) : sympOuter q f t ≤ 2*f := by
  apply Nat.mul_le_mul_right
  split
  · rename_i h
    have a : (2:ℕ).Coprime (q-1) := by
      apply Nat.Coprime.of_dvd_left h.2
      have e : (1+(q-1)).Coprime (q-1) := Nat.coprime_add_self_left.mpr (by simp)
      rwa [Nat.add_comm,Nat.sub_add_cancel (by omega)] at e
    rw [a.gcd_eq_one,mul_one]
  rw [one_mul]
  exact Nat.gcd_le_left _ (by decide)

theorem symp_orders (pp : primePower q f) (rank : 2≤t)
    (size : Nat.gcd 2 (q-1)*o=q^(t^2)*evenPart q t)
    (out : b=sympOuter q f t) : OrderData o b ∧ o≤q^(3*t^2) := by
  have q2 := pp.field.two
  have a := even_part_lo q2 (show 1≤t by omega)
  have h := Nat.gcd_le_left (q-1) (by decide : 0<2)
  exact ⟨.symplectic q f t pp.field rank (order_lower q2 size le_rfl (by omega))
    (out.le.trans (symp_outer_le q2 t f)), order_upper q2 size
    (Nat.gcd_pos_of_pos_left _ (by decide)) (even_part_hi q2 t) (by nlinarith)⟩

def orthFactor (q t : ℕ) (minus : Bool) := if minus then q^t+1 else q^t-1
def orthCenter (q t : ℕ) (minus : Bool) := Nat.gcd 4 (orthFactor q t minus)
def orthOuter (q f t : ℕ) (minus : Bool) :=
  (if t=4 ∧ minus=false then 6 else 2)*orthCenter q t minus*f

lemma orth_part_bounds (q2 : 2≤q) (rank : 4≤t) (minus : Bool) :
    4 < orthFactor q t minus * evenPart q (t-1) ∧
    orthFactor q t minus * evenPart q (t-1) ≤ q^(t+1+2*(t-1)*(t-1)) := by
  have big : 16 ≤ q^t := (Nat.pow_le_pow_left q2 4).trans (Nat.pow_le_pow_right (by omega) rank)
  have z := even_part_lo q2 (show 1≤t-1 by omega)
  constructor
  · apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (show 0<evenPart q (t-1) by omega))
    unfold orthFactor
    split <;> omega
  rw [pow_add]
  apply Nat.mul_le_mul _ (even_part_hi q2 _)
  apply le_trans _ (power_plus q2 t)
  unfold orthFactor
  split <;> omega

theorem orth_conditions (pp : primePower q f) (rank : 4≤t)
    (size : orthCenter q t minus*o=q^(t*(t-1))*(orthFactor q t minus*evenPart q (t-1)))
    (out : b=orthOuter q f t minus) : q^(t*(t-1))<o ∧
      (b≤8*f ∨ (t=4 ∧ b≤24*f ∧ q^12*(q^2-1)*(q^4-1)^2*(q^6-1) ≤ 4*o)) := by
  have q2 := pp.field.two
  have le : orthCenter q t minus≤4 := Nat.gcd_le_left _ (by decide)
  obtain ⟨lo,_⟩ := orth_part_bounds q2 rank minus
  refine ⟨order_lower q2 size le_rfl (le.trans_lt lo),?_⟩
  rw [out,orthOuter]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    refine .inr ⟨rfl,Nat.mul_le_mul_right _ (by omega),?_⟩
    apply le_trans _ (size.ge.trans (Nat.mul_le_mul_right _ le))
    simp [orthFactor,evenPart,prod_range_succ]
    exact le_of_eq (by ring)
  exact .inl (Nat.mul_le_mul_right _ (by omega))

theorem orth_orders (pp : primePower q f) (rank : 4≤t)
    (size : orthCenter q t minus*o=q^(t*(t-1))*(orthFactor q t minus*evenPart q (t-1)))
    (out : b=orthOuter q f t minus) : OrderData o b ∧ o≤q^(3*t^2) := by
  have q2 := pp.field.two
  have pos : 0<orthCenter q t minus := Nat.gcd_pos_of_pos_left _ (by decide)
  obtain ⟨lo,bnd⟩ := orth_conditions pp rank size out
  have hi := (orth_part_bounds q2 rank minus).2
  refine ⟨.orthogonal q f t pp.field rank lo bnd,order_upper q2 size pos hi ?_⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le rank
  rw [show 4+a-1=3+a by omega]
  nlinarith

end DFA.Verification.Catalogue
