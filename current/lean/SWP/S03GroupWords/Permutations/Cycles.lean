import SWP.Foundations.SubgroupNumbering
import SWP.S03GroupWords.Permutations.Alternating
import SWP.S04Periods.FrequentPeriods
import SWP.S04Periods.PowerOrders

/-! # Products of disjoint cycles and their orders -/

namespace SWP.Down

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Support (Action)
variable {n d i : Nat}

section

variable {G : FinGroup n} {A : Action G d}

theorem moved_card (A : Action G d) (g : Fin n) :
    A.moved g = coreCard (fun i => A.act g i ≠ i) := by
  apply Probability.sumFin_congr
  intro i
  by_cases eq : A.act g i = i
  · rw [ite_eq_left eq,ite_eq_right (show ¬ A.act g i ≠ i from fun ne => ne eq)]
  · rw [ite_eq_right eq,ite_eq_left eq]

end

end SWP.Down

namespace SWP.Segment

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Support (Action)
open SWP.CosetWords (Whole)
variable {n m d a b c k r u i j e t P H : Nat} {W : Type} [Zero W] [One W] [Add W] [Mul W] [LE W]
  {B h z : W}

open SWP.Affine (gp gp_add gp_one)
open SWP.Support (Injective)
variable {G : FinGroup n} {J : FinGroup m} {A : Action G d} {ρ : Fin n → Fin m} {x g : Fin n}
  {z₀ : Fin d} {f : Nat}

section

open SWP.Valuation (vp vp_exact vp_mul)
open SWP.Periods (isPrime_iff)

theorem odd_factor (pos : 0 < n) (div : m ∣ n)
    (en : n = 2^(vp 2 n)*a) (em : m = 2^(vp 2 m)*b) : b ∣ a := by
  obtain ⟨c,e⟩ := div
  have pn := pos
  rw [e] at pn
  have pm : 0 < m := Periods.dvd_positive pn (Nat.dvd_mul_right _ _)
  have pc : 0 < c := Periods.dvd_positive pn (Nat.dvd_mul_left _ _)
  obtain ⟨d,ed,_⟩ := vp_exact (show 1 < 2 by decide) pc
  have two : Periods.Prime 2 := isPrime_iff.mp (by decide)
  have eq : 2^(vp 2 n)*a = 2^(vp 2 n)*(b*d) := by
    rw [← en,e,vp_mul two pm pc,Nat.pow_add,Label.swap]
    exact (congrArg (fun u => u*c) em).trans (congrArg (fun u => _*u) ed)
  exact ⟨d,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) eq⟩

end

/-- Rotate the first r letters, fixing the complement. -/
def rot (pos : 0 < r) (fit : r ≤ d) (i : Fin d) : Fin d :=
  if i.val < r then
    if h : i.val+1 < r then ⟨i.val+1,Nat.lt_of_lt_of_le h fit⟩
    else ⟨0,Nat.lt_of_lt_of_le pos fit⟩
  else i

theorem rot_mem (pos : 0 < r) (fit : r ≤ d) (i : Fin d) (h : i.val < r) :
    (rot pos fit i).val < r := by
  rw [rot,ite_eq_left h]
  by_cases lt : i.val+1 < r
  · rw [dite_eq_left lt]; exact lt
  · rw [dite_eq_right lt]; exact pos

theorem rot_inj (pos : 0 < r) (fit : r ≤ d) : Injective (rot pos fit) := by
  intro i j eq
  by_cases hi : i.val < r
  · have hj : j.val < r := by
      have he := rot_mem pos fit i hi
      rw [eq] at he
      by_cases hj : j.val < r
      · exact hj
      · rwa [rot,ite_eq_right hj] at he
    rw [rot,rot,ite_eq_left hi,ite_eq_left hj] at eq
    by_cases ai : i.val+1 < r
    · rw [dite_eq_left ai] at eq
      by_cases aj : j.val+1 < r
      · rw [dite_eq_left aj] at eq
        exact Fin.ext (Nat.succ.inj (congrArg Fin.val eq))
      · rw [dite_eq_right aj] at eq
        exact (Nat.ne_of_gt (Nat.succ_pos _) (congrArg Fin.val eq)).elim
    rw [dite_eq_right ai] at eq
    by_cases aj : j.val+1 < r
    · rw [dite_eq_left aj] at eq
      exact (Nat.ne_of_gt (Nat.succ_pos _) (congrArg Fin.val eq.symm)).elim
    exact Fin.ext (Nat.succ.inj (Nat.le_antisymm (Nat.le_trans hi (Nat.le_of_not_gt aj))
      (Nat.le_trans hj (Nat.le_of_not_gt ai))))
  · rw [rot,ite_eq_right hi] at eq
    by_cases hj : j.val < r
    · exact (hi (eq.symm ▸ rot_mem pos fit j hj)).elim
    · rwa [rot,ite_eq_right hj] at eq

theorem spin (pos : 0 < r) (space : r+2 ≤ d) :
    ∃ f : Fin d → Fin d, Support.Even f ∧
      (∀ i, i.val < r → f i = rot pos (Nat.le_trans (Nat.le_add_right _ _) space) i) ∧
      (∀ i, r ≤ i.val → f (f i) = i) ∧ (∀ i, r+2 ≤ i.val → f i = i) := by
  have fit := Nat.le_trans (Nat.le_add_right _ _) space
  have off (i : Fin d) (out : r ≤ i.val) : rot pos fit i = i := by
    rw [rot,ite_eq_right (Nat.not_lt_of_ge out)]
  rcases Support.parity_of_injective (rot_inj pos fit) with even|odd
  · exact ⟨_,even,fun _ _ => rfl,fun i h => by rw [off i h,off i h],
      fun i h => off _ (Nat.le_trans (Nat.le_add_right _ _) h)⟩
  let t : Support.Flip d := ⟨⟨r,Nat.lt_of_succ_lt space⟩,⟨r+1,space⟩,
    fun e => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Fin.val e)⟩
  have parity : Support.Odd t.act := ⟨[t],0,rfl,fun _ => rfl⟩
  have st (i : Fin d) (out : r ≤ i.val) : r ≤ (t.act i).val := by
    by_cases e : i = t.a
    · rw [e,t.left]; exact Nat.le_succ _
    by_cases e' : i = t.b
    · rw [e',t.right]
    rw [t.fixed e e']
    exact out
  refine ⟨_,parity.mul odd,?_,?_,?_⟩
  · intro i hi
    have mem := rot_mem pos fit i hi
    exact t.fixed (fun e => Nat.ne_of_lt mem (congrArg Fin.val e))
      (fun e => Nat.ne_of_lt (Nat.lt_succ_of_lt mem) (congrArg Fin.val e))
  · intro i hi
    rw [off i hi,off _ (st i hi),t.twice]
  · intro i hi
    rw [off _ (Nat.le_trans (Nat.le_add_right _ _) hi)]
    exact t.fixed (fun e => Nat.ne_of_gt (Nat.lt_of_succ_lt hi) (congrArg Fin.val e))
      (fun e => Nat.ne_of_gt hi (congrArg Fin.val e))

theorem rotate (A : Action G d) (g : Fin n) (i : Fin d) (j : Nat) :
    A.act (gp G g (j+1)) i = A.act g (A.act (gp G g j) i) := by
  rw [Nat.add_comm,gp_add,gp_one,A.mul]

theorem travel (pos : 0 < r) (fit : r ≤ d)
    (law : ∀ i : Fin d, i.val < r → A.act g i = rot pos fit i) (lt : j < r) :
    A.act (gp G g j) ⟨0,Nat.lt_of_lt_of_le pos fit⟩ = ⟨j,Nat.lt_of_lt_of_le lt fit⟩ := by
  induction j with
  | zero => exact A.one _
  | succ j ih =>
    have h := Nat.lt_of_succ_lt lt
    rw [rotate,ih h,law _ h,rot,ite_eq_left h,dite_eq_left lt]

theorem close (pos : 0 < r) (fit : r ≤ d)
    (law : ∀ i : Fin d, i.val < r → A.act g i = rot pos fit i) :
    A.act (gp G g r) ⟨0,Nat.lt_of_lt_of_le pos fit⟩ = ⟨0,Nat.lt_of_lt_of_le pos fit⟩ := by
  cases r with
  | zero => exact (Nat.lt_irrefl _ pos).elim
  | succ r =>
    have h := Nat.lt_succ_self r
    rw [rotate,travel pos fit law h,law _ h,rot,ite_eq_left h,dite_eq_right (Nat.lt_irrefl _)]

theorem repeat_fix (h : A.act (gp G g i) z₀ = z₀) (dv : i ∣ j) :
    A.act (gp G g j) z₀ = z₀ := by
  obtain ⟨k,rfl⟩ := dv
  induction k with
  | zero => exact A.one _
  | succ k ih => rw [Nat.mul_succ,gp_add,A.mul,h,ih]

theorem order_lower (pos : 0 < r) (fit : r ≤ d)
    (law : ∀ i : Fin d, i.val < r → A.act g i = rot pos fit i)
    (eq : gp G g j = G.one) : r ∣ j := by
  let x : Fin d := ⟨0,Nat.lt_of_lt_of_le pos fit⟩
  obtain ⟨a,b,e,lt⟩ := Affine.remainder pos j
  have f := repeat_fix (close pos fit law) (Nat.dvd_mul_right r a)
  have h : A.act (gp G g j) x = x := by rw [eq,A.one]
  rw [e,Nat.add_comm,gp_add,A.mul,f,travel pos fit law lt] at h
  have z : b = 0 := congrArg Fin.val h
  exact ⟨a,by rw [e,z,Nat.add_zero]⟩

theorem order_upper (alt : Pure.Alternating A) (pos : 0 < r) (fit : r ≤ d) (even : 2 ∣ r)
    (law : ∀ i : Fin d, i.val < r → A.act g i = rot pos fit i)
    (rest : ∀ i : Fin d, r ≤ i.val → A.act g (A.act g i) = i) :
    gp G g r = G.one := by
  apply alt.faithful
  intro i
  rw [A.one]
  rcases Nat.lt_or_ge i.val r with lt|ge
  · let x : Fin d := ⟨0,Nat.lt_of_lt_of_le pos fit⟩
    have e : A.act (gp G g i.val) x = i := travel pos fit law lt
    rw [← e,← A.mul,← gp_add,Nat.add_comm r,gp_add,A.mul,close pos fit law]
  · apply repeat_fix _ even
    rw [gp,gp_one,A.mul]
    exact rest _ ge

section

open SWP.Down (moved_card)

theorem support (off : ∀ i : Fin d, r+2 ≤ i.val → A.act g i = i) : A.moved g ≤ r+2 := by
  let f := fun i : Fin d => if h : i.val < r+2 then (⟨i.val,h⟩ : Fin (r+2)) else ⟨0,Nat.succ_pos _⟩
  have e (i : Fin d) (h : A.act g i ≠ i) : (f i).val = i.val := by
    have lt := Nat.lt_of_not_ge (fun ge => h (off _ ge))
    unfold f
    rw [dite_eq_left lt]
  have h := card_inj (H:=fun i => A.act g i ≠ i) (B:=Whole) f (fun _ _ => trivial)
    (fun i j hi hj eq => Fin.ext ((e _ hi).symm.trans ((congrArg Fin.val eq).trans (e _ hj))))
  rwa [card_full (P:=Whole) (fun _ => trivial),← moved_card] at h

def Order (G : FinGroup n) (g : Fin n) (r : Nat) :=
  gp G g r = G.one ∧ ∀ j, gp G g j = G.one → r ∣ j

theorem even_cycle (alt : Pure.Alternating A) (space : 2^(k+1)+2 ≤ d) :
    ∃ g, Order G g (2^(k+1)) ∧ A.moved g ≤ 2^(k+1)+2 := by
  have pos : 0 < 2^(k+1) := Nat.pow_pos (by decide)
  obtain ⟨f,even,cy,rest,off⟩ := spin pos space
  obtain ⟨g,e⟩ := alt.full _ even
  have fit := Nat.le_trans (Nat.le_add_right _ _) space
  have law (i : Fin d) (le : i.val < 2^(k+1)) := (e i).trans (cy i le)
  have dv : 2 ∣ 2^(k+1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  exact ⟨g,⟨order_upper alt pos fit dv law (fun i h => by rw [e,e]; exact rest i h),
    fun _ => order_lower pos fit law⟩,support (fun i h => (e i).trans (off _ h))⟩

theorem gp_map (hom : KernelTests.Hom G J ρ) (x : Fin n) (i : Nat) :
    ρ (gp G x i) = gp J (ρ x) i := by
  induction i with
  | zero => exact hom.one
  | succ i ih => rw [gp,gp,hom,ih]

end

end SWP.Segment
