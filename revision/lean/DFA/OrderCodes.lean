import DFA.Families

/-!
# A short list of all relevant simple orders

In a quotient of a subgroup of the symmetric group the defining
characteristic is at most the permutation degree. We enumerate
orders by characteristic, extension degree and rank.
-/
namespace DFA.Verification
noncomputable section
open Classical Catalogue Assembly Reference

/-- The order portion of the finite simple group tables. -/
def OrderCoverage : Prop :=
  ∀ T : Type, ∀ [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x*y ≠ y*x) →
    (∃ m, 9≤m ∧ Nonempty (T ≃* alternatingGroup (Fin m))) ∨
    ∃ F : Family, F.orders (Fintype.card T) (inner T).index

namespace Serial
variable {o b q f z h d r a : ℕ}

lemma consecutive (q : ℕ) : Nat.Coprime q (q+1) :=
  Nat.coprime_self_add_right.mpr (by simp)

lemma predecessor (one : 1≤q) : Nat.Coprime q (q-1) := by
  have e := (consecutive (q-1)).symm
  rwa [Nat.sub_add_cancel one] at e

lemma linear_coprime (q2 : 2≤q) (d : ℕ) (tw : Bool) : Nat.Coprime q (linearCenter q tw d) := by
  apply Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right _ _)
  unfold linearFactor
  rw [pow_one]
  split
  · exact consecutive q
  exact predecessor (by omega)

lemma orth_coprime (q2 : 2≤q) (pos : 0<d) (minus : Bool) :
    Nat.Coprime q (orthCenter q d minus) := by
  apply Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right _ _)
  apply Nat.Coprime.of_dvd_left (dvd_pow_self q pos.ne')
  unfold orthFactor
  split
  · exact consecutive _
  exact predecessor (Nat.pow_pos (by omega))

lemma exceptional_coprime (q2 : 2≤q) (e : Exceptional) : Nat.Coprime q (e.center q) := by
  cases e <;> simp only [Exceptional.center]
  all_goals first
    | exact Nat.coprime_one_right _
    | exact Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right _ _) (predecessor (by omega))
    | exact Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right _ _) (consecutive q)

/-- A code consists of a degree and a field. For alternating groups
we use the degree only. The finite row ignores both parameters. -/
def extended (q : ℕ) (e : Exceptional) :=
  q^e.characteristic*value q e.factors / e.center q

def linear (q d : ℕ) (tw : Bool) :=
  q^(d*(d-1)/2)*linearPart q tw d / linearCenter q tw d

def orth (q t : ℕ) (minus : Bool) :=
  q^(t*(t-1))*(orthFactor q t minus*evenPart q (t-1)) / orthCenter q t minus

def rows (q d : ℕ) : List ℕ :=
  [Nat.factorial d / 2,
   q*(q^2-1)/Nat.gcd 2 (q-1),
   linear q d false, linear q d true,
   q^(d^2)*evenPart q d / Nat.gcd 2 (q-1),
   orth q d false, orth q d true,
   extended q .G2, extended q .triality, extended q .largeRee,
   extended q .F4, extended q .E6, extended q .twistedE6, extended q .E7, extended q .E8,
   q^3*(q^3+1)*(q-1), q^2*(q^2+1)*(q-1)]

def Code (r b o : ℕ) :=
  ∃ p≤2^r, ∃ f≤b, ∃ d≤b+2,
    o ∈ (rows (p^f) d ++ finiteCases.map Prod.fst)

structure Limit (r b o : ℕ) : Prop where
  pos : 0<o
  size : o≤2^b
  dvd : o ∣ Nat.factorial (points r)

lemma Limit.field (u : Limit r b o) (pp : primePower q f) (pow : q^a ∣ o) (one : 1≤a)
    (minor : d≤a) (mem : o∈rows q d) : Code r b o := by
  have qd : q ∣ o := dvd_trans (dvd_pow_self q (by omega)) pow
  have fbound : f≤b := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (pp.field.2.trans ((Nat.le_of_dvd u.pos qd).trans u.size))
  have height : a≤b := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left pp.field.two a).trans ((Nat.le_of_dvd u.pos pow).trans u.size))
  obtain ⟨pos,p,hp,rfl⟩ := pp
  exact ⟨p,hp.dvd_factorial.mp (dvd_trans (dvd_pow_self _ pos.ne') (dvd_trans qd u.dvd)),
    f,fbound,d,by omega,List.mem_append.mpr (.inl mem)⟩

lemma divisor (cop : Nat.Coprime q z) (order : z*o=q^a*h) : q^a ∣ o :=
  (cop.pow_left a).dvd_of_dvd_mul_left (by rw [order]; exact dvd_mul_right _ _)

lemma factorial (d : ℕ) : 2^d ≤ 2*Nat.factorial d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rcases d with _|d
    · decide
    rw [pow_succ',Nat.factorial_succ]
    apply (Nat.mul_le_mul_left 2 ih).trans
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

lemma Limit.alternating (u : Limit r b o) (e : 2*o=Nat.factorial d) :
    Code r b o := by
  have c : 2^d≤2^(b+2) := by
    rw [pow_succ',pow_succ']
    exact (factorial _).trans (Nat.mul_le_mul_left _ (e.ge.trans (Nat.mul_le_mul_left _ u.size)))
  have sm := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp c
  refine ⟨0,Nat.zero_le _,0,Nat.zero_le _,d,sm,List.mem_append.mpr (.inl ?_)⟩
  rw [← Nat.div_eq_of_eq_mul_right (by decide : 0<2) e.symm]
  exact List.mem_cons_self



lemma Limit.family (u : Limit r b o) {out : ℕ} (F : Family) (ord : F.orders o out) :
    Code r b o := by
  cases F with
  | finite =>
    refine ⟨0,Nat.zero_le _,0,Nat.zero_le _,0,Nat.zero_le _,List.mem_append.mpr (.inr ?_)⟩
    exact List.mem_map.mpr ⟨(o,out),ord,rfl⟩
  | line q f =>
    obtain ⟨pp,_,eq,_⟩ := ord
    have cop := Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right 2 (q-1))
      (predecessor (le_trans (by decide : 1≤2) pp.field.two))
    have dv : q^1 ∣ o := by
      rw [pow_one]
      exact cop.dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_right _ _)
    apply u.field pp dv (le_refl _) (Nat.zero_le _)
    rw [← Nat.div_eq_of_eq_mul_right (Nat.gcd_pos_of_pos_left _ (by decide : 0<2)) eq.symm]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  | linear q f d tw =>
    obtain ⟨pp,rank,_,eq,_⟩ := ord
    have minor : d≤d*(d-1)/2 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      exact Nat.mul_le_mul_left d (by omega)
    apply u.field pp (divisor (linear_coprime pp.field.two d tw) eq) (by omega) minor
    have e : linear q d tw=o :=
      Nat.div_eq_of_eq_mul_right (linear_center_bounds pp.field.two tw rank).1 eq.symm
    rw [← e]
    cases tw <;> simp [rows]
  | symplectic q f t odd =>
    obtain ⟨pp,rank,_,eq,_⟩ := ord
    have cop := Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right 2 (q-1))
      (predecessor (le_trans (by decide : 1≤2) pp.field.two))
    have minor : t≤t^2 := Nat.le_self_pow (by decide) t
    apply u.field pp (divisor cop eq) (by omega) minor
    rw [← Nat.div_eq_of_eq_mul_right (Nat.gcd_pos_of_pos_left _ (by decide : 0<2)) eq.symm]
    simp [rows]
  | orthogonal q f t minus =>
    obtain ⟨pp,rank,eq,_⟩ := ord
    have minor : t≤t*(t-1) := Nat.le_mul_of_pos_right _ (by omega)
    apply u.field pp (divisor (orth_coprime pp.field.two (by omega : 0<t) minus) eq)
      (by omega) minor
    have e : orth q t minus=o :=
      Nat.div_eq_of_eq_mul_right (Nat.gcd_pos_of_pos_left _ (by decide : 0<4)) eq.symm
    rw [← e]
    cases minus <;> simp [rows]
  | exceptionalType q f e =>
    obtain ⟨pp,eq,_⟩ := ord
    have a := e.exponents.1
    apply u.field pp (divisor (exceptional_coprime pp.field.two e) eq) (by omega) (Nat.zero_le _)
    have k : extended q e=o :=
      Nat.div_eq_of_eq_mul_right (e.constants q).1 eq.symm
    rw [← k]
    cases e <;> simp [rows]
  | smallRee q f =>
    obtain ⟨pp,eq,_⟩ := ord
    have dv : q^3 ∣ o := by rw [eq,mul_assoc]; exact dvd_mul_right _ _
    apply u.field pp dv (by decide) (Nat.zero_le _)
    rw [eq]
    simp [rows]
  | suzuki q f =>
    obtain ⟨pp,eq,_⟩ := ord
    have dv : q^2 ∣ o := by rw [eq,mul_assoc]; exact dvd_mul_right _ _
    apply u.field pp dv (by decide) (Nat.zero_le _)
    rw [eq]
    simp [rows]

end Serial
end
end DFA.Verification
