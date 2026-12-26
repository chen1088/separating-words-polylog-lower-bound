import SWP.S03GroupWords.SimpleGroups.AlternatingReader
import SWP.S03GroupWords.Permutations.AlternatingTable

/-! # An admissible odd rotation leaving at most five points -/

namespace SWP.PowerHit
open SWP.PositiveWalk SWP.Sampling SWP.Pure SWP.Counting
open SWP.Support (Action Even)
open SWP.Affine (gp gp_add gp_one gp_mul)
open SWP.Segment (rot travel close repeat_fix)
open SWP.Probability (sumFin)
open SWP.CosetWords (Whole whole_subgroup)
variable {n m d k j l r : Nat} {G : FinGroup n} {A : Action G d} {g h z : Fin n}

theorem closes (pos : 0 < r) (fit : r ≤ d)
    (law : ∀ i, A.act g i = rot pos fit i) (i : Fin d) :
    A.act (gp G g r) i = i := by
  have hit (j : Fin d) (_ : j.val < r) := law j
  rcases Nat.lt_or_ge i.val r with lt|ge
  · let x : Fin d := ⟨0,Nat.lt_of_lt_of_le pos fit⟩
    have e : A.act (gp G g i.val) x = i := travel pos fit hit lt
    rw [← e,← A.mul,← gp_add,Nat.add_comm r,gp_add,A.mul,close pos fit hit]
  · apply repeat_fix (i:=1) _ (Nat.one_dvd _)
    rw [gp_one,law,rot,ite_eq_right (Nat.not_lt_of_ge ge)]

theorem square (A : Action G d) (g) : Support.Even (A.act (G.mul g g)) := by
  rcases Support.parity_of_injective (A.inj g) with h|h
  · exact (h.mul h).congr (fun i => (A.mul g g i).symm)
  · exact (h.mul h).congr (fun i => (A.mul g g i).symm)

/-- A rotation of odd length is the square of one of its powers. -/
theorem odd_rotation (pos : 0 < r) (fit : r ≤ d) (odd : r = j+j+1) : Support.Even (rot pos fit) := by
  obtain ⟨m,Y,B,inj,all⟩ := Gain.symmetric d
  obtain ⟨x,e⟩ := all _ (Segment.rot_inj pos fit)
  have id : gp Y x r = Y.one :=
    inj _ _ (fun i => (closes pos fit e i).trans (B.one i).symm)
  have arith : j+1+(j+1) = r+1 := by rw [odd,Nat.add_succ,Nat.succ_add]
  have eq : Y.mul (gp Y x (j+1)) (gp Y x (j+1)) = x := by
    rw [← gp_add,arith,gp_add,id,Y.one_mul,gp_one]
  have even := square B (gp Y x (j+1))
  rw [eq] at even
  exact even.congr e

theorem choose (pos : 0 < d) (le : d ≤ k) :
    ∃ q : Fin (k+1), 6*q.val+1 ≤ d ∧ d ≤ 6*q.val+1+5 := by
  obtain ⟨a,h⟩ := SWP.gap pos
  obtain ⟨q,r,e,lt⟩ := Affine.remainder (by decide : 0 < 6) a
  have size : d = 6*q+1+r := by rw [← h,e,← Nat.add_assoc, Nat.add_comm 1]
  have low : 6*q+1 ≤ d := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq size.symm)
  have ql := Nat.le_trans (Nat.le_mul_of_pos_left q (by decide : 0 < 6))
    (Nat.le_trans (Nat.le_of_succ_le low) le)
  exact ⟨⟨q,Nat.lt_succ_of_le ql⟩,low,Nat.le_trans (Nat.le_of_eq size)
    (Nat.add_le_add_left (Nat.le_of_lt_succ lt) _)⟩

/-! ## At most sixty choices on the five remaining points -/

theorem count_le {J : FinGroup m} {B : Action J d}
    (alt : Alternating A) (other : Alternating B) : n ≤ m := by
  obtain ⟨f,act⟩ := CosetWords.finite_selection (fun g h => ∀ i, B.act h i = A.act g i)
    (fun g => other.full _ (alt.even g))
  have h := Section.card_inj (H:=Whole) (B:=Whole) f (fun _ _ => True.intro) (by
    intro a b _ _ e
    exact alt.faithful _ _ (fun i => by rw [← act,e,act]))
  rwa [card_full (P:=Whole) (fun _ => trivial),card_full (P:=Whole) (fun _ => trivial)] at h

theorem count (big : 2 ≤ d) (alt : Alternating A) : n = Label.order d := by
  obtain ⟨_,_,other⟩ := Gain.alternating big
  exact Nat.le_antisymm (count_le alt other) (count_le other alt)

def tail (l : Nat) (i : Fin d) := ¬ i.val < l

instance tailDec (l d : Nat) : DecidablePred (tail (d:=d) l) :=
  fun i => inferInstanceAs (Decidable (¬ i.val < l))

theorem tail_size (e : l+5 = d) : coreCard (tail (d:=d) l) = 5 := by
  have h := Alt.partition (fun _ : Fin d => 1) l
  rw [Alt.pre_card _ _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)),
    Probability.sumFin_const,Nat.mul_one] at h
  have eq : coreCard (tail (d:=d) l) = Alt.post (fun _ : Fin d => 1) l := by
    apply Probability.sumFin_congr
    intro i
    by_cases b : i.val < l
    · rw [ite_eq_left b,ite_eq_right (show ¬ tail l i from fun f => f b)]
    · rw [ite_eq_right b,ite_eq_left (show tail l i from b)]
  rw [eq]
  exact Nat.add_left_cancel (h.trans e.symm)

theorem last_five (e : l+5 = d) (alt : Alternating A) :
    coreCard (Extract.Inside A (tail l)) = 60 := by
  have size := tail_size e
  have big := Nat.le_trans (Nat.le_add_left 5 l) (Nat.le_of_eq e)
  rw [Extract.inside_order (count (Nat.le_trans (by decide) big) alt) alt
    (Nat.le_trans (by decide : 2 ≤ 5) (Nat.le_of_eq size.symm)),size]
  decide

def central (G : FinGroup n) (g : Fin n) := Stab (conjAction G) Whole g

instance centDec (G : FinGroup n) (g : Fin n) : DecidablePred (central G g) :=
  fun h => inferInstanceAs (Decidable (Stab (conjAction G) Whole g h))

theorem fixed (mem : central G g h) (i : Fin d) (hi : A.act h i = i) (j) :
    A.act h (A.act (gp G g j) i) = A.act (gp G g j) i := by
  have he : conjugate G h g = g := mem.2
  have eq : conjugate G h (gp G g j) = gp G g j := by
    rw [Segment.gp_map (show KernelTests.Hom G G (conjugate G h) from conjugate_product G h),he]
  have out : A.act (conjugate G h (gp G g j)) (A.act h i) = A.act h (A.act (gp G g j) i) := by
    rw [conjugate,A.mul,A.mul,A.undo]
  rw [eq,hi] at out
  exact out.symm

/-! ## A class with a small centralizer inside the power event -/

theorem central_bound (big : 5 ≤ d) (alt : Alternating A)
    (pos : 0 < r) (fit : r ≤ d) (near : d ≤ r+5) (law : ∀ i, A.act g i = rot pos fit i) :
    coreCard (central G g) ≤ 60*d := by
  obtain ⟨l,el⟩ := SWP.gap big
  rw [Nat.add_comm] at el
  have low : l ≤ r := Nat.le_of_add_le_add_right (Nat.le_trans (Nat.le_of_eq el) near)
  let x : Fin d := ⟨0,Nat.lt_of_lt_of_le pos fit⟩
  have group : FiniteSubgroup G (central G g) := stabilizer (conjAction G) (whole_subgroup G) g
  rw [orbit_stabilizer A group x]
  apply Nat.mul_le_mul _ (coreCard_le_n _)
  rw [← last_five el alt]
  apply card_mono
  intro h hh i mv lt
  have b : i.val < r := Nat.lt_of_lt_of_le lt low
  have t : A.act (gp G g i.val) x = i := travel pos fit (fun i _ => law i) b
  have eq := fixed (A:=A) hh.1 x hh.2 i.val
  rw [t] at eq
  exact mv eq

def Hit (G : FinGroup n) (r : Nat) (x : Fin n) := gp G x r = G.one

instance hitDec (G : FinGroup n) (r : Nat) : DecidablePred (Hit G r) :=
  fun x => inferInstanceAs (Decidable (gp G x r = G.one))

theorem class_hits (power : gp G g r = G.one) :
    coreCard (Orbit (conjAction G) Whole g) ≤ coreCard (Hit G r) := by
  apply card_mono
  rintro _ ⟨y,_,rfl⟩
  change gp G (conjugate G y g) r = G.one
  rw [← Segment.gp_map (show KernelTests.Hom G G (conjugate G y) from conjugate_product G y),
    power,conjugate_identity]

theorem many (big : 5 ≤ d) (alt : Alternating A) (pos : 0 < r) (fit : r ≤ d)
    (near : d ≤ r+5) (odd : r = j+j+1) :
    n ≤ 60*d*coreCard (Hit G r) := by
  obtain ⟨g,law⟩ := alt.full _ (odd_rotation pos fit odd)
  have power := alt.faithful (gp G g r) G.one
    (fun i => (closes pos fit law i).trans (A.one i).symm)
  have h := orbit_stabilizer (conjAction G) (whole_subgroup G) g
  rw [card_full (P:=Whole) (fun _ => trivial)] at h
  exact Nat.le_trans (Nat.le_of_eq h) (Nat.mul_le_mul (central_bound big alt pos fit near law)
    (class_hits power))

/-! ## The random power hits the identity and preserves every listed three-cycle -/

def exponent {k : Nat} (i : Fin (k+1)) := 6*i.val+1

/-- Count successful ordered pairs of a power index and a group element. -/
def successes (G : FinGroup n) (k : Nat) :=
  sumFin (k+1) (fun i => coreCard (Hit G (exponent i)))

theorem power_cost (i : Fin (k+1)) : exponent i ≤ 6*k+1 :=
  Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt))

theorem fixes (h : gp G z 3 = G.one) (i : Fin (k+1)) : gp G z (exponent i) = z := by
  rw [exponent,gp_add,gp_one,show 6 = 3*2 from rfl,Nat.mul_assoc,gp_mul,h,
    Mixed.gp_unit,G.one_mul]

theorem preserves {a : Nat} {S : Fin a → Fin n} (alt : Alternating A) (list : Cycles.Listing A S) (z : Fin a)
    (i : Fin (k+1)) : gp G (S z) (exponent i) = S z := by
  apply fixes _ i
  rw [gp_add G _ 1 2,gp_add G _ 1 1,gp_one]
  exact list.third alt z

theorem good_choice (big : 5 ≤ d) (alt : Alternating A) (le : d ≤ k) :
    ∃ i : Fin (k+1), exponent i ≤ d ∧ d ≤ exponent i+5 ∧
      n ≤ 60*d*coreCard (Hit G (exponent i)) := by
  obtain ⟨i,fit,near⟩ := choose (Nat.lt_of_lt_of_le (by decide) big) le
  have odd : 6*i.val+1 = 3*i.val+3*i.val+1 := by
    rw [← Nat.add_mul]
  exact ⟨i,fit,near,many big alt (Nat.succ_pos _) fit near odd⟩

/-- Lemma 5.1. A uniform element and an independent uniform index
have denominator n*(k+1). The lower bound even holds from degree five. -/
theorem powerhit (big : 5 ≤ d) (alt : Alternating A) (le : d ≤ k) :
    n*(k+1) ≤ (60*k*(k+1))*successes G k := by
  obtain ⟨i,_,_,good⟩ := good_choice big alt le
  have part : coreCard (Hit G (exponent i)) ≤ successes G k :=
    Probability.le_sumFin (fun j => coreCard (Hit G (exponent j))) i
  rw [Nat.mul_right_comm (60*k)]
  exact Nat.mul_le_mul_right _ (Nat.le_trans good (Nat.mul_le_mul (Nat.mul_le_mul_left _ le) part))

end SWP.PowerHit
