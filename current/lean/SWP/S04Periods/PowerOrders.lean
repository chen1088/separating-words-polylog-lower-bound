import SWP.Foundations.FiniteCounting

/-! # Prime valuations and orders of powers in finite groups -/

namespace SWP.Valuation

variable {m n p k l : Nat}

theorem prime_iff : Periods.Prime p ↔ Nat.Prime p := Nat.prime_def.symm

def Floor (p n q : Nat) := q*p ≤ n ∧ n < (q+1)*p

theorem floor_bounds (hp : 0 < p) (n : Nat) : Floor p n (n/p) :=
  ⟨Nat.div_mul_le_self _ _, by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ n hp⟩

noncomputable abbrev vp (p n : Nat) := multiplicity p n

/-- Keep a cofactor for the places where the construction uses the odd part. -/
def Exact (p n k : Nat) := ∃ a, n = p^k * a ∧ ¬p ∣ a

theorem Exact.dvd (h : Exact p n k) : p^k ∣ n := h.imp fun _ e => e.1

theorem pow_divides (p : Nat) (le : k ≤ l) : p^k ∣ p^l := Nat.pow_dvd_pow p le

theorem Exact.maximal (h : Exact p n k) (hp : 0 < p) (dv : p^l ∣ n) : l ≤ k := by
  by_contra! lt
  obtain ⟨a,rfl,nd⟩ := h
  have d := (Nat.pow_dvd_pow p lt).trans dv
  rw [Nat.pow_succ] at d
  exact nd (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp) d)

theorem Exact.eq (h : Exact p n k) (hp : 1 < p) (_hn : 0 < n) : vp p n = k :=
  multiplicity_eq_of_dvd_of_not_dvd h.dvd fun d =>
    (Nat.not_succ_le_self k) (h.maximal (by omega) d)

theorem vp_exact (hp : 1 < p) (hn : 0 < n) : Exact p n (vp p n) := by
  obtain ⟨k,a,nd,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne'
  have x : Exact p n k := ⟨a,e,nd⟩
  rwa [x.eq hp hn]

theorem le_vp (hp : 1 < p) (hn : 0 < n) (dv : p^k ∣ n) : k ≤ vp p n :=
  (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne',hn⟩).pow_dvd_iff_le_multiplicity.mp dv

theorem vp_mul (hp : Periods.Prime p) (hm : 0 < m) (hn : 0 < n) :
    vp p (m*n) = vp p m + vp p n := by
  have : Fact (Nat.Prime p) := ⟨prime_iff.mp hp⟩
  exact Nat.multiplicity_mul hm.ne' hn.ne'

theorem vp_size (hp : 1 < p) (hn : 0 < n) : 2^(vp p n) ≤ n :=
  (Nat.pow_le_pow_left hp _).trans (Nat.le_of_dvd hn (pow_multiplicity_dvd _ _))

end SWP.Valuation

namespace SWP.Affine

open SWP.PositiveWalk SWP.Counting

section

variable {n q i j : Nat} {G : FinGroup n} {W : Fin n → Prop} {x y : Fin n}

def gp (G : FinGroup n) (x : Fin n) : Nat → Fin n
  | 0 => G.one
  | k+1 => G.mul (gp G x k) x

theorem gp_one (G : FinGroup n) (x : Fin n) : gp G x 1 = x := G.one_mul _

theorem gp_add (G : FinGroup n) (x : Fin n) (i j : Nat) :
    gp G x (i+j) = G.mul (gp G x i) (gp G x j) := by
  induction j with
  | zero => exact (G.mul_one _).symm
  | succ j ih => rw [Nat.add_succ,gp,ih,G.mul_assoc]; rfl

theorem gp_mul (G : FinGroup n) (x : Fin n) (i j : Nat) :
    gp G x (i*j) = gp G (gp G x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,gp_add,ih]; rfl

theorem gp_mem (w : FiniteSubgroup G W) (hx : W x) (k : Nat) : W (gp G x k) := by
  induction k with
  | zero => exact w.1
  | succ k ih => exact w.2.1 _ _ ih hx

theorem gp_inv (h : gp G x q = G.one) (le : i ≤ q) :
    G.inv (gp G x i) = gp G x (q-i) := by
  apply cancel_left G (x:=gp G x i)
  rw [G.mul_inv,← gp_add,Nat.add_sub_of_le le,h]

theorem remainder (pos : 0 < i) (j : Nat) : ∃ k l, j = i*k+l ∧ l < i := by
  obtain ⟨lo,hi⟩ := Valuation.floor_bounds pos j
  obtain ⟨l,e⟩ := SWP.gap lo
  refine ⟨j/i,l,by rw [Nat.mul_comm]; exact e.symm,?_⟩
  rw [Nat.succ_mul] at hi
  exact Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq e) hi)

theorem gp_mod (pos : 0 < q) (h : gp G x q = G.one) (j : Nat) :
    ∃ i : Fin q, gp G x j = gp G x i.val := by
  obtain ⟨k,l,e,lt⟩ := remainder pos j
  have one : gp G G.one k = G.one := by
    clear e
    induction k with
    | zero => rfl
    | succ k ih => rw [gp,ih,G.one_mul]
  exact ⟨⟨l,lt⟩,by rw [e,gp_add,gp_mul,h,one,G.one_mul]⟩

theorem least (P : Nat → Prop) [DecidablePred P] (h : P i) :
    ∃ j, P j ∧ ∀ k, P k → j ≤ k := by
  suffices aux : ∀ t, ∀ j ≤ t, P j → ∃ a, P a ∧ ∀ k, P k → a ≤ k from
    aux i i (Nat.le_refl _) h
  intro t
  induction t with
  | zero =>
    intro j le hj
    rw [Nat.eq_zero_of_le_zero le] at hj
    exact ⟨0,hj,fun _ _ => Nat.zero_le _⟩
  | succ t prev =>
    intro j le hj
    rcases casesOf (fun y : Fin (t+1) => P y.val) with ⟨y,hy⟩ | no
    · exact prev y.val (Nat.le_of_lt_succ y.isLt) hy
    · exact ⟨j,hj,fun k hk => Nat.le_trans le
        (Nat.le_of_not_gt (fun lt => no ⟨k,lt⟩ hk))⟩

theorem return_dvd {k : Nat} (w : FiniteSubgroup G W) (p : 0 < k)
    (mem : W (gp G x k)) (first : ∀ i, 0 < i → W (gp G x i) → k ≤ i)
    (ret : W (gp G x q)) : k ∣ q := by
  obtain ⟨a,b,e,lt⟩ := remainder p q
  rw [e,gp_add,gp_mul] at ret
  have hb := (mul_mem w (gp_mem w mem a) _).mp ret
  rcases Nat.eq_zero_or_pos b with eq | pos
  · exact ⟨a,by rw [e,eq,Nat.add_zero]⟩
  · exact (Nat.not_lt_of_ge (first b pos hb) lt).elim

end

end SWP.Affine
