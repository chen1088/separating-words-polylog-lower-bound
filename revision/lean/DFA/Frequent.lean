import DFA.Residues
import Mathlib.Data.Nat.Factorization.Root

/-!
# A small common multiple for the frequently occurring prime powers

For a nonempty set of n periods take the largest D in the divisibility
order with D ^ n dividing the eighth power of their product. A prime
survives in fewer than n/8 of the residual quotients h/gcd(h,D).
-/
namespace DFA.Splitting
noncomputable section
open Classical Finset
variable {r D h p : ℕ} {H : Finset ℕ}

def core (H : Finset ℕ) := Nat.floorRoot H.card ((∏ h∈H, h)^8)
def residual (D h : ℕ) := h / Nat.gcd h D
def heavy (H : Finset ℕ) := H.filter (· ∣ core H)
def support (D : ℕ) (H : Finset ℕ) (p : ℕ) := H.filter (fun h => p ∣ residual D h)

lemma Periods.card (env : Periods r H) : H.card ≤ 2^r := by
  have sub : H⊆(range (2^r+1)).erase 0 := by
    intro h hh
    exact mem_erase.mpr ⟨(env.pos h hh).ne',mem_range.mpr (Nat.lt_succ_of_le (env.le h hh))⟩
  apply (card_le_card sub).trans
  rw [card_erase_of_mem (mem_range.mpr (Nat.zero_lt_succ _)),card_range]
  exact le_rfl

lemma aggregate (env : Periods r H) : 0 < ∏ h∈H, h := prod_pos env.pos

lemma core_pos (env : Periods r H) : 0<core H :=
  Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr
    ⟨env.nonempty.card_pos.ne',(pow_pos (aggregate env) _).ne'⟩)

lemma core_bound (env : Periods r H) : core H ≤ 2^(8*r) := by
  apply (Nat.pow_le_pow_iff_left env.nonempty.card_pos.ne').mp
  apply (Nat.le_of_dvd (pow_pos (aggregate env) 8) Nat.floorRoot_pow_dvd).trans
  have h := prod_le_prod (s:=H) (f:=id) (g:=fun _ => 2^r) (fun x _ => Nat.zero_le _) env.le
  rw [prod_const] at h
  apply (Nat.pow_le_pow_left h 8).trans
  rw [← pow_mul,← pow_mul,← pow_mul]
  exact le_of_eq (by congr 1; ring)

lemma residual_pos (pos : 0<h) (D : ℕ) : 0<residual D h :=
  Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ pos)

lemma residual_dvd (D h : ℕ) : residual D h ∣ h := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

lemma residual_iff (pos : 0<h) (D x : ℕ) : h ∣ D*x ↔ residual D h ∣ x := by
  have gp := Nat.gcd_pos_of_pos_left D pos
  have cop := Nat.coprime_div_gcd_div_gcd gp
  constructor
  · intro d
    apply cop.dvd_of_dvd_mul_left
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) gp.ne',← Nat.mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right h D)]
    exact d
  intro d
  have e := (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left h D) gp.ne').mp d
  exact dvd_trans e (mul_dvd_mul (Nat.gcd_dvd_right _ _) dvd_rfl)

lemma survives (hp : p.Prime) (pos : 0<h) (live : 0<D) (d : p ∣ residual D h) :
    p^(D.factorization p+1) ∣ h := by
  apply (hp.pow_dvd_iff_le_factorization pos.ne').mpr
  have b := (hp.dvd_iff_one_le_factorization (residual_pos pos D).ne').mp d
  rw [residual,Nat.factorization_div (Nat.gcd_dvd_left h D),
    Nat.factorization_gcd pos.ne' live.ne',Finsupp.tsub_apply,Finsupp.inf_apply] at b
  omega

lemma missing (hp : p.Prime) (live : 0<D) : ¬p^(D.factorization p+1) ∣ D := by
  rw [hp.pow_dvd_iff_le_factorization live.ne']
  omega

theorem support_small (env : Periods r H) (hp : p.Prime) :
    8*(support (core H) H p).card < H.card := by
  let w := p^((core H).factorization p+1)
  let S := support (core H) H p
  have sub : S ⊆ H := filter_subset _ _
  have a (h) (e : h∈S) : w ∣ h :=
    survives hp (env.pos _ (sub e)) (core_pos env) (mem_filter.mp e).2
  have b := prod_dvd_prod_of_dvd (fun _ => w) (fun h => h) a
  rw [prod_const] at b
  have d := dvd_trans b (prod_dvd_prod_of_subset S H id sub)
  by_contra! big
  apply missing hp (core_pos env)
  apply Nat.pow_dvd_iff_dvd_floorRoot.mp
  apply dvd_trans _ (pow_dvd_pow_of_dvd d 8)
  rw [← pow_mul w,mul_comm S.card]
  exact pow_dvd_pow _ big

lemma surviving_prime (env : Periods r H) (hh : h∈H \ heavy H) :
    ∃ p, p.Prime ∧ p ∣ residual (core H) h := by
  obtain ⟨mem,out⟩ := mem_sdiff.mp hh
  have ne : residual (core H) h ≠ 1 := by
    intro e
    have d := (residual_iff (env.pos h mem) (core H) 1).mpr (by rw [e])
    exact out (mem_filter.mpr ⟨mem,by simpa using d⟩)
  exact Nat.exists_prime_and_dvd ne

lemma Periods.large_prime (env : Periods r H) (mem : h∈H) (hp : p.Prime)
    (d : p ∣ residual D h) : 64*(r+1)<p ∧ p≤2^r := by
  have div := dvd_trans d (residual_dvd _ _)
  exact ⟨lt_of_not_ge (fun l => env.rough h mem p l hp div),
    (Nat.le_of_dvd (env.pos h mem) div).trans (env.le h mem)⟩

end
end DFA.Splitting
