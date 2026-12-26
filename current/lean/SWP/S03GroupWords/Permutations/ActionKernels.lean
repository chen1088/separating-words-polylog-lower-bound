import SWP.Foundations.SubgroupNumbering

/-! # Action kernels and outer automorphism representatives -/

namespace SWP.Point

open SWP.PositiveWalk SWP.Counting SWP.Section

section

open SWP.SimpleQuotients (NonabelianSimple)
variable {h s : Nat} {T : FinGroup h} {i j : Fin s}

def Remove (S : Fin s → Prop) (i j : Fin s) := S j ∧ j ≠ i

instance removeDec (S : Fin s → Prop) [DecidablePred S] (i : Fin s) : DecidablePred (Remove S i) :=
  fun j => inferInstanceAs (Decidable (S j ∧ j ≠ i))

theorem remove_size {S : Fin s → Prop} [DecidablePred S] (hi : S i) :
    coreCard (Remove S i) + 1 = coreCard S := by
  have e := card_split (P:=S) (Q:=fun j => j = i) (fun j eq => eq ▸ hi)
  rw [card_single i (fun _ => Iff.rfl),Nat.add_comm] at e
  exact e

end

section

open SWP.SimpleQuotients (NonabelianSimple)
variable {h j : Nat} {T : FinGroup h}

theorem regular_degree (hs : NonabelianSimple T) : Degree T h := by
  obtain ⟨x,nx⟩ := Coord.nonidentity hs
  have idx := full_index (CosetWords.unit_subgroup T)
  have s : coreCard (CosetWords.UnitSub T) = 1 := card_single T.one (fun _ => Iff.rfl)
  rw [s,Nat.one_mul] at idx
  exact (congrArg (Degree T) idx).mpr (degree_index (CosetWords.unit_subgroup T) (x:=x) nx)

end

end SWP.Point

namespace SWP.Outer

section

open SWP.PositiveWalk SWP.Counting SWP.Section SWP.Point
open SWP.SimpleQuotients (Normal)
variable {n h s : Nat} {G : FinGroup n} {T : FinGroup h} {M L : Fin n → Prop} {i j : Fin s}

def Transport (G : FinGroup n) (g : Fin n) (L : Fin n → Prop) (x : Fin n) :=
  L (conjugate G g x)

instance transportDec (G : FinGroup n) (g : Fin n) (L : Fin n → Prop) [DecidablePred L] :
    DecidablePred (Transport G g L) := fun x => inferInstanceAs (Decidable (L (conjugate G g x)))

theorem transport_normal (normal : Normal G M) (norm : NormalIn G M L) (g : Fin n) :
    NormalIn G M (Transport G g L) := by
  have hom : KernelTests.Hom G G (conjugate G g) := conjugate_product G g
  refine ⟨⟨?_,?_,?_⟩,fun x hx => (normal.2 g x).mp (norm.sub _ hx),?_⟩
  · unfold Transport; rw [conjugate_identity]; exact norm.group.1
  · intro a b ha hb
    unfold Transport
    rw [conjugate_product]; exact norm.group.2.1 _ _ ha hb
  · intro x hx
    unfold Transport
    rw [conjugate_inverse]; exact norm.group.2.2 _ hx
  · intro a ha x hx
    unfold Transport
    rw [hom.conj]
    exact norm.stable _ ((normal.2 _ _).mpr ha) _ hx

theorem transport_size (G : FinGroup n) (L : Fin n → Prop)
    [DecidablePred L] (g : Fin n) : coreCard (Transport G g L) = coreCard L :=
  sumFin_bijection (Blocks.permutation (conjAction G) g) (fun x => if L x then 1 else 0)

end

section

open SWP.PositiveWalk SWP.Counting SWP.Section SWP.Point
open SWP.Support (Action)
open SWP.SimpleQuotients (Normal)
variable {n h s : Nat} {G : FinGroup n} {T : FinGroup h} {M : Fin n → Prop} {i j k : Fin s}
  {g a : Fin n} {F : Action G s}

def Kernel (F : Action G s) (g : Fin n) := ∀ i, F.act g i = i

instance kernelDec (F : Action G s) : DecidablePred (Kernel F) :=
  fun g => inferInstanceAs (Decidable (∀ i, F.act g i = i))

theorem kernel_group (F : Action G s) : FiniteSubgroup G (Kernel F) := by
  refine ⟨F.one,?_,?_⟩
  · intro a b ha hb i
    rw [F.mul,hb i,ha i]
  · intro a ha i
    have eq := F.undo a i
    rwa [ha i] at eq

end

section

open SWP.PositiveWalk SWP.Counting SWP.Section SWP.Point
open SWP.Support (Action)
variable {n s : Nat} {G : FinGroup n} {F : Action G s}

def Off (F : Action G s) (H : Fin n → Prop) (S : Fin s → Prop) :=
  ∀ g, H g → ∀ i, ¬ S i → F.act g i = i

theorem Off.stable {H : Fin n → Prop} {S : Fin s → Prop} [DecidablePred S]
    (fix : Off F H S) : Stable F H S := by
  intro g hg x hx
  by_cases hy : S (F.act g x)
  · exact hy
  · have eq := F.inj g _ _ (fix _ hg _ hy)
    exact (hy (eq.symm ▸ hx)).elim

theorem perm_divides (F : Action G s) : n ∣ coreCard (Kernel F) * period s := by
  suffices aux : ∀ t, ∀ (S : Fin s → Prop) [DecidablePred S], coreCard S = t →
      ∀ (H : Fin n → Prop) [DecidablePred H], FiniteSubgroup G H →
      (∀ g, Kernel F g → H g) → Off F H S → coreCard H ∣ coreCard (Kernel F) * period t by
    have u := aux s (fun _ => True) (card_full (fun _ => trivial)) CosetWords.Whole
      (CosetWords.whole_subgroup G) (fun _ _ => trivial) (fun _ _ _ no => (no trivial).elim)
    rwa [card_full (P:=CosetWords.Whole) (fun _ => trivial)] at u
  intro t
  induction t with
  | zero =>
    intro S inst eq H test h contain off
    have same : coreCard H = coreCard (Kernel F) := by
      apply card_congr
      exact fun g => ⟨fun hg i => off g hg i (fun hi => Nat.ne_of_gt (card_pos hi) eq),contain g⟩
    rw [same]; exact Nat.dvd_mul_right _ _
  | succ t ih =>
    intro S inst eq H test h contain off
    rw [period,← Nat.mul_assoc]
    have st (x) (hx : S x) : coreCard (Stab F H x) ∣ coreCard (Kernel F) * period t := by
      have e := remove_size hx
      rw [eq] at e
      apply ih _ (Nat.succ.inj e) _ (stabilizer F h x) (fun g kg => ⟨contain _ kg,kg x⟩)
      intro g hg i miss
      by_cases same : i = x
      · rw [same]; exact hg.2
      · exact off g hg.1 i (fun hi => miss ⟨hi,same⟩)
    have d := orbit_divides F h S off.stable st
    rwa [eq] at d

theorem perm_index (F : Action G s) :
    ∃ d, d ∣ period s ∧ n = coreCard (Kernel F) * d := by
  have eq := full_index (kernel_group F)
  have h := perm_divides F
  have a : ∀ v : Nat, n = v → v ∣ coreCard (Kernel F) * period s :=
    fun v e => e ▸ h
  exact ⟨_,Periods.dvd_cancel_left (card_pos (kernel_group F).1) (a _ eq),eq⟩

end

section

open SWP.PositiveWalk SWP.Section
variable {h k m : Nat} {T : FinGroup h}

structure Auto (T : FinGroup h) (f : Fin h → Fin h) : Prop where
  mul : ∀ x y, f (T.mul x y) = T.mul (f x) (f y)
  inj : ∀ x y, f x = f y → x = y
  onto : ∀ y, ∃ x, f x = y

def Covers (T : FinGroup h) (reps : Fin k → Fin h → Fin h) :=
  ∀ f, Auto T f → ∃ j t, ∀ x, f x = conjugate T t (reps j x)

def OuterDegreeInput (T : FinGroup h) : Prop :=
  SimpleQuotients.NonabelianSimple T → ∀ m, Degree T m →
    ∃ k, 2^k ≤ m^3 ∧ ∃ reps : Fin k → Fin h → Fin h, Covers T reps

theorem exp_cancel {j : Nat} (le : 2^k ≤ 2^j) : k ≤ j := by
  apply Nat.le_of_not_gt
  intro gt
  have h := Nat.le_trans (Nat.pow_le_pow_right (show 0 < 2 by decide) gt) le
  rw [Nat.pow_succ] at h
  have lt := Nat.mul_lt_mul_of_pos_left (show 1 < 2 by decide)
    (Nat.pow_pos (n:=j) (show 0 < 2 by decide))
  rw [Nat.mul_one] at lt
  exact Nat.not_lt_of_ge h lt

theorem small_outer (deg : Degree T m) (le : 2^k ≤ m^3) : k ≤ m^2 := by
  apply exp_cancel
  apply Nat.le_trans le
  rcases Nat.eq_or_lt_of_le deg.1 with eq | lt
  · rw [← eq]; decide
  · apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
    rw [← Nat.pow_mul,Nat.pow_two m]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left m lt)

theorem OuterDegreeInput.representatives (inp : OuterDegreeInput T)
    (hs : SimpleQuotients.NonabelianSimple T) (deg : Degree T m) :
    ∃ k, k ≤ m^2 ∧ ∃ reps : Fin k → Fin h → Fin h, Covers T reps := by
  obtain ⟨k,le,rep⟩ := inp hs m deg
  exact ⟨k,small_outer deg le,rep⟩

end

end SWP.Outer

namespace SWP.Primitive

open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.CosetWords (Whole)
variable {n r d : Nat} {G : FinGroup n}

variable {A : Action G r}

theorem faith_order (faith : Faithful A Whole) : n ≤ period r := by
  obtain ⟨d,dv,eq⟩ := Outer.perm_index A
  have e : coreCard (Outer.Kernel A) = 1 := card_single G.one
    (fun x => ⟨faith x trivial,fun h => h ▸ A.one⟩)
  rw [e,Nat.one_mul] at eq
  exact Nat.le_trans (Nat.le_of_eq eq) (Nat.le_of_dvd (period_pos r) dv)

end SWP.Primitive
