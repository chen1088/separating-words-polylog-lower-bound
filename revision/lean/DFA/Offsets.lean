import DFA.SingleCut

/-!
# Periodic lists of offsets

There are 2 ^ r slots. Slot h - 1 stores the residual period h/gcd(h,D)
for each h on the returning side. A single quadratic suffices throughout.
-/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {r p h D z i u : ℕ} {H S B : Finset ℕ}

def width (r s : ℕ) := 32*(r+s+1)

structure Short (r : ℕ) (F : ℕ → ℕ) : Prop where
  pos : ∀ i, 0<F i
  inc : StrictMono F
  cap : ∀ s i, i≤2^s → F i≤2^width r s

lemma add_power {m n a b : ℕ} (u : m≤2^a) (v : n≤2^b) : m+n≤2^(a+b+1) := by
  have x := u.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a b))
  have y := v.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left b a))
  rw [pow_succ]
  omega

def beginAt (r : ℕ) := 2^(6*r)+1

def tag (r D : ℕ) (S : Finset ℕ) (i : ℕ) :=
  let h := i%(2^r)+1
  if h ∈ S then residual D h else 1

def amount (r D : ℕ) (S : Finset ℕ) (z i : ℕ) := affine 1 z*(tag r D S i)^2
def offsets (r D : ℕ) (S : Finset ℕ) (z i : ℕ) := D*((beginAt r+i)^2-amount r D S z i)

lemma tag_le (r D : ℕ) (S : Finset ℕ) (i : ℕ) : tag r D S i ≤ 2^r := by
  have e := Nat.mod_lt i (Nat.two_pow_pos r)
  unfold tag
  dsimp
  split
  · exact (Nat.le_of_dvd (Nat.succ_pos _) (residual_dvd D _)).trans e
  exact Nat.one_le_two_pow

lemma amount_le (hz : z < (2^r)^4) (D : ℕ) (S : Finset ℕ) (i : ℕ) :
    amount r D S z i < beginAt r := by
  have a : affine 1 z≤(2^r)^4 := by unfold affine; omega
  apply lt_of_le_of_lt (Nat.mul_le_mul a (Nat.pow_le_pow_left (tag_le r D S i) 2))
  rw [← pow_add,← pow_mul,mul_comm r]
  exact Nat.lt_succ_self _

lemma room (hz : z < (2^r)^4) (D : ℕ) (S : Finset ℕ) (i : ℕ) :
    amount r D S z i < (beginAt r+i)^2 := by
  have k := amount_le hz D S i
  nlinarith only [k,Nat.zero_le i,Nat.le_add_right (beginAt r) i]

theorem offsets_short (env : Periods r H) (hz : z < (2^r)^4) (S : Finset ℕ) :
    Short r (offsets r (core H) S z) := by
  have pos := core_pos env
  refine ⟨fun i => Nat.mul_pos pos (Nat.sub_pos_of_lt (room hz _ _ _)),?_,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    apply Nat.mul_lt_mul_of_pos_left _ pos
    have a := amount_le hz (core H) S (i+1)
    have k : (beginAt r+i)^2+amount r (core H) S z (i+1)<(beginAt r+(i+1))^2 := by
      nlinarith only [a,Nat.zero_le i,Nat.zero_le (beginAt r)]
    omega
  intro s i hi
  have b : beginAt r ≤ 2^(6*r+1) := by
    rw [pow_succ,beginAt]
    have := Nat.one_le_two_pow (n:=6*r)
    omega
  apply (Nat.mul_le_mul (core_bound env) ((Nat.sub_le _ _).trans
    (Nat.pow_le_pow_left (add_power b hi) 2))).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width; omega)

lemma add_period (r h i : ℕ) : 2^r*h+i ≡ i [MOD h] := by
  rw [mul_comm,Nat.ModEq,Nat.mul_add_mod]

theorem offsets_return (env : Periods r H) (hz : z < (2^r)^4)
    (sub : S ⊆ H) (hh : h∈S) :
    Returns (offsets r (core H) S z) h (2^r*h) := by
  constructor
  · intro i
    apply Nat.ModEq.mul_left
    have t : amount r (core H) S z (2^r*h+i) = amount r (core H) S z i := by
      simp only [amount,tag,Nat.mul_add_mod]
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (amount r (core H) S z i))
    rw [← t,Nat.sub_add_cancel (room hz _ _ _).le,t,Nat.sub_add_cancel (room hz _ _ _).le]
    exact ((add_period r h i).add_left _).pow 2
  have mem := sub hh
  have live := env.pos h mem
  have cop : (2^r).Coprime h :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (env.rough h mem 2 (by omega) Nat.prime_two)).pow_left _
  let a := beginAt r
  let y := h*a-a
  let j := Nat.chineseRemainder cop (h-1) y
  refine ⟨j.val,Nat.chineseRemainder_lt_mul cop _ _ (Nat.two_pow_pos _).ne' live.ne',?_⟩
  have rem : j.val % (2^r) = h-1 :=
    Eq.trans j.property.1 (Nat.mod_eq_of_lt (by have := env.le _ mem; omega))
  have tg : tag r (core H) S j.val = residual (core H) h := by
    simp only [tag,rem,Nat.sub_add_cancel live,if_pos hh]
  have add : a+y=h*a := Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ live)
  have zero : h ∣ beginAt r+j.val := by
    have e := j.property.2.add_left a
    rw [add] at e
    exact (e.dvd_iff dvd_rfl).mpr (dvd_mul_right _ _)
  apply (residual_iff live _ _).mpr
  apply Nat.dvd_sub (dvd_trans (residual_dvd _ _) (dvd_pow zero (by decide : 2≠0)))
  rw [amount,tg]
  exact dvd_mul_of_dvd_right (dvd_pow dvd_rfl (by decide : 2≠0)) _

lemma no_square {a b : ℕ} (hp : p.Prime) (unit : ¬ p ∣ a)
    (bad : failAt 1 p z) (eq : affine 1 z*a^2 ≡ b^2 [MOD p]) : False := by
  obtain ⟨t,et⟩ := Schedule.reciprocal hp.pos (hp.coprime_iff_not_dvd.mpr unit)
  have e := eq.mul_right (t^2)
  rw [mul_assoc,← mul_pow,← mul_pow] at e
  have k := ((et.pow 2).mul_left (affine 1 z)).symm.trans e
  rw [one_pow,mul_one] at k
  apply bad
  rw [show affine 1 z % p=(b*t)^2 % p from k]
  exact in_squares p (b*t) hp.pos

theorem offsets_miss (env : Periods r H) (hz : z < (2^r)^4)
    (sub : B ⊆ blocksAt r z) (hh : h∈marked H B) (i : ℕ) :
    ¬h ∣ offsets r (core H) (H \ marked H B) z i := by
  obtain ⟨mem,p,hp,d⟩ := mem_filter.mp hh
  obtain ⟨prime,bad⟩ := (mem_filter.mp (sub hp)).2
  have unit : ¬p ∣ tag r (core H) (H \ marked H B) i := by
    unfold tag
    dsimp
    split
    · rename_i yes
      intro e
      obtain ⟨inH,out⟩ := mem_sdiff.mp yes
      exact out (mem_filter.mpr ⟨inH,p,hp,e⟩)
    exact prime.not_dvd_one
  intro divides
  have hit := dvd_trans d ((residual_iff (env.pos h mem) _ _).mp divides)
  exact no_square prime unit bad ((Nat.modEq_iff_dvd' (room hz _ _ _).le).mpr hit)

end
end DFA.Splitting
