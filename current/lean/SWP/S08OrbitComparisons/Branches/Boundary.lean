import SWP.S08OrbitComparisons.Branches.BoundaryBook

/-! # Both directions on an actual universal tour -/

namespace SWP.Boundary
open SWP.PositiveWalk SWP.Counting
open SWP.EdgeRead (target_mul)
open SWP.DyadicCalendar (ceilLog)
variable {a b c d e f h k m n p r s t u v w K R : Nat} {G : FinGroup n} {T : FinGroup m}
  {Y : Fin a → Fin m} {g : Fin n} {ι Ω : Type} {I : Ω → ι → Bool} {i j : Fin d} {x y : Fin a}

section
variable {w : PositiveWord b}

def depth (h k : Nat) := forward (see h k) k+1+k

theorem depth_eq (h k : Nat) : depth h k = h+5*(k+1) := by
  unfold depth forward see
  rw [Nat.add_right_comm (h+k+1+k+1+k+1) 1 k]
  rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,Nat.one_mul]
  repeat rw [Nat.add_assoc]
  rw [Nat.add_comm 1 k]

theorem tables (data : Ω → Network b d T Y) (s : Stops w)
    (p : Transport.Universal K w) (le : d ≤ K) (size : d ≤ 2^k)
    (few : a ≤ 2^k) (short : w.length ≤ 2^k)
    (live : Y y ≠ T.one) (dist : ∀ i j, Y i = Y j → i = j)
    (left : ∀ t, Read I h T Y (fun ω => (data ω).start s t))
    (right : ∀ t, Read I h T Y (fun ω => (data ω).finish s t)) (i) :
    Known I (depth h k) (fun ω => (data ω).table i) ∧
    Known I (depth h k) (fun ω => (data ω).back i) := by
  have v := (Network.actual data s p le).decode
    (fun t => (left t).visible live dist few size)
    (fun t => (right t).visible live dist few size) few short i
  exact ⟨v.mono (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)),
    v.inverse (fun ω => (data ω).inverse i) size⟩

theorem live (simple : SimpleQuotients.NonabelianSimple T) (read : Mixed.Data T Y c) :
    ∃ y, Y y ≠ T.one := by
  rcases ExtraCalls.either (R:=fun i => Y i ≠ T.one) (fun i => Decidable.em _) with h|h
  · exact h
  have one (i) : Y i = T.one := Decidable.byContradiction (fun e => h ⟨i,e⟩)
  have every (v : PositiveWord a) : evalPositive T Y v = T.one := by
    induction v with
    | nil => rfl
    | cons i v ih =>
      change T.mul (Y i) (evalPositive T Y v) = _
      rw [one,ih,T.one_mul]
  obtain ⟨x,y,ne⟩ := simple.1
  obtain ⟨v,_,e⟩ := read.spell x
  exact (ne (by rw [← e,every,T.one_mul,T.mul_one])).elim

theorem choose (K b : Nat) (pk : 0 < K) (pb : 0 < b) :
    ∃ w : PositiveWord b, w.length ≤ Transport.budget b K ∧
      Transport.Universal K w ∧ Nonempty (Stops w) := by
  obtain ⟨w,le,p⟩ := Transport.tour pk pb
  exact ⟨w,le,p,stops w⟩

end

section
open Gate (Bound)

/-! ## Polynomial tour size and logarithmic depth for all probes -/

def degree (s : Nat) :=
  let bits := 2+s+(1+1+1)+1
  let trials := 1+1+(bits+0+1)
  let horizon := 1+(s+0+1)+(2+0+1)+(4+4)
  trials+s+(bits+s+1+0+1)+horizon

theorem budget (big : 2 ≤ K) (alph : b ≤ K^s) : Transport.budget b K ≤ K^(degree s) := by
  have one : Bound K 0 1 := Bound.num big (Nat.le_refl _)
  have two : Bound K 1 2 := Bound.num big (Nat.le_refl _)
  have base : Bound K 1 K := ⟨by rw [Nat.pow_one]⟩
  have alpha : Bound K s b := ⟨alph⟩
  have bits := (((base.exp 2).prod alpha).plus (base.plus base big) big)
  have twice := two.prod base
  have trials := twice.prod (bits.plus one big)
  have square := twice.prod twice
  have horizon := ((two.prod (alpha.plus one big)).prod ((base.exp 2).plus one big)).prod
    (square.prod square)
  exact (((trials.prod alpha).prod ((bits.plus alpha big).plus one big)).prod horizon).le

def width (s t : Nat) := degree s+t+1

theorem fits (big : 2 ≤ K) (alph : b ≤ K^s) (few : a ≤ K^t) (le : d ≤ K) :
    d ≤ 2^(width s t*ceilLog K) ∧ a ≤ 2^(width s t*ceilLog K) ∧
      Transport.budget b K ≤ 2^(width s t*ceilLog K) := by
  have lift (j) (small : j ≤ width s t) := Nat.le_trans
    (Nat.pow_le_pow_right (Nat.le_trans (by decide : 0 < 2) big) small)
    (Successive.scale_le (DyadicCalendar.ceilLog_spec K).1 _)
  have base := lift 1 (Nat.succ_le_succ (Nat.zero_le _))
  rw [Nat.pow_one] at base
  exact ⟨Nat.le_trans le base,Nat.le_trans few (lift _
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))),
    Nat.le_trans (budget big alph) (lift _
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)))⟩

def levels (s t : Nat) := 5*(width s t+1)

theorem logarithmic (big : 2 ≤ K) :
    depth h (width s t*ceilLog K) ≤ h + levels s t*ceilLog K := by
  rw [depth_eq,levels,Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (DyadicCalendar.ceilLog_positive big) _)) _

theorem Known.multiply (data : Ω → Network b d T Y)
    (f g : (ω : Ω) → Fin (data ω).n)
    (u : Known I h (fun ω => (data ω).book.table (f ω)))
    (v : Known I h (fun ω => (data ω).book.table (g ω)))
    (size : d ≤ 2^k) (few : a ≤ 2^k) :
    Known I (h+1+k+1+k)
      (fun ω => (data ω).book.table ((data ω).G.mul (f ω) (g ω))) :=
  (u.compose v size few).same
    (fun ω i => (target_mul (data ω).act (f ω) (g ω) i).symm)
    (fun ω i x => ((data ω).book.turn (f ω) (g ω) i x).symm)

end

section
variable {w : PositiveWord b}

/-! ## Edge tables from singleton readings, both directions (8.7) -/

/-- A single fixed itinerary works for a family of unknown networks. The input
    wires need only recognize each probe label at each actual boundary. -/
theorem recover (data : Ω → Network b d T Y) (s : Stops w)
    (p : Transport.Universal K w) (big : 2 ≤ K) (le : d ≤ K)
    (alph : b ≤ K^c) (few : a ≤ K^t) (short : w.length ≤ Transport.budget b K)
    (simple : SimpleQuotients.NonabelianSimple T) (read : Mixed.Data T Y R)
    (left : ∀ t, Read I h T Y (fun ω => (data ω).start s t))
    (right : ∀ t, Read I h T Y (fun ω => (data ω).finish s t)) (i) :
    Known I (h + levels c t*ceilLog K) (fun ω => (data ω).table i) ∧
    Known I (h + levels c t*ceilLog K) (fun ω => (data ω).back i) := by
  obtain ⟨y,hy⟩ := live simple read
  obtain ⟨size,small,u⟩ := fits big alph few le
  obtain ⟨f,r⟩ := tables data s p le size small (Nat.le_trans short u)
    hy read.distinct left right i
  exact ⟨f.mono (logarithmic big),r.mono (logarithmic big)⟩

end

end SWP.Boundary
