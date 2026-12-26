import SWP.S03GroupWords.SimpleGroups.AltCost
import SWP.S03GroupWords.Permutations.Cycles
import SWP.S03GroupWords.Permutations.Restrictions

/-! # Prefix and suffix counts for the insertion ranks -/

namespace SWP.Alt
open SWP.PositiveWalk SWP.Sampling SWP.Pure SWP.Cycles
open SWP.Support (Action Even Odd Injective)
open SWP.Affine (gp gp_add)
variable {n a m d k u v l b r s t p q h : Nat} {G : FinGroup n} {A : Action G d}
  {S : Fin a → Fin n} {F : Fin n → Fin n} {c : Fin n → Fin m}

section
open SWP.Probability (sumFin sumFin_add sumFin_delta sumFin_mono sumFin_congr sumFin_const)

/-- A finite prefix sum in the original point numbering. -/
def pre (f : Fin d → Nat) (k : Nat) :=
  sumFin d fun j => if j.val < k then f j else 0

def post (f : Fin d → Nat) (k : Nat) :=
  sumFin d fun j => if j.val < k then 0 else f j

theorem partition (f : Fin d → Nat) (k) : pre f k + post f k = sumFin d f := by
  rw [pre,post,← sumFin_add]
  apply sumFin_congr
  intro i
  by_cases h : i.val < k
  · rw [ite_eq_left h,ite_eq_left h,Nat.add_zero]
  · rw [ite_eq_right h,ite_eq_right h,Nat.zero_add]

theorem pre_zero (f : Fin d → Nat) : pre f 0 = 0 := by
  have e : pre f 0 = sumFin d (fun _ => 0) :=
    sumFin_congr (fun i => ite_eq_right (Nat.not_lt_zero _))
  rw [e,sumFin_const,Nat.mul_zero]

theorem pre_step (f : Fin d → Nat) (i : Fin d) : pre f (i.val+1) = pre f i.val + f i := by
  have e := sumFin_delta i (f i)
  refine Eq.trans ?_ (congrArg (fun t => pre f i.val + t) e)
  rw [pre,pre,← sumFin_add]
  apply sumFin_congr
  intro j
  by_cases lt : j.val < i.val
  · have ne : i ≠ j := fun h => Nat.ne_of_lt lt (congrArg Fin.val h.symm)
    rw [ite_eq_left (Nat.lt_succ_of_lt lt),ite_eq_left lt,ite_eq_right ne,Nat.add_zero]
  rw [ite_eq_right lt,Nat.zero_add]
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left (Nat.lt_succ_self _)]
  · have no : ¬j.val < i.val+1 := fun h =>
      eq (Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt lt) (Nat.le_of_lt_succ h)))
    rw [ite_eq_right no,ite_eq_right eq]

theorem pre_card (d k : Nat) (le : k ≤ d) : pre (fun _ : Fin d => 1) k = k := by
  induction k with
  | zero => exact pre_zero _
  | succ k ih =>
    have e := pre_step (fun _ => 1) (⟨k,le⟩ : Fin d)
    exact e.trans (congrArg (fun j => j+1) (ih (Nat.le_of_succ_le le)))

theorem pre_bound {f : Fin d → Nat} (le : k ≤ d) (unit : ∀ i, f i ≤ 1) : pre f k ≤ k := by
  apply Nat.le_trans _ (Nat.le_of_eq (pre_card d k le))
  apply sumFin_mono
  intro j
  by_cases lt : j.val < k
  · rw [ite_eq_left lt,ite_eq_left lt]
    exact unit j
  · rw [ite_eq_right lt,ite_eq_right lt]

theorem post_bound {f : Fin d → Nat} (size : k+r = d) (unit : ∀ i, f i ≤ 1) :
    post f k ≤ r := by
  let one := fun _ : Fin d => 1
  have e := partition one k
  have le : k ≤ d := Nat.le_trans (Nat.le_add_right k r) (Nat.le_of_eq size)
  unfold one at e
  rw [pre_card d k le,sumFin_const,Nat.mul_one] at e
  have v := Nat.add_left_cancel (e.trans size.symm)
  apply Nat.le_trans _ (Nat.le_of_eq v)
  apply sumFin_mono
  intro j
  by_cases lt : j.val < k
  · rw [ite_eq_left lt,ite_eq_left lt]
  · rw [ite_eq_right lt,ite_eq_right lt]
    exact unit j

end

section
open SWP.Probability (sumFin)

/-! ## Reading a count using a short rotation -/

/-- Multiplying in input-independent order realizes the sum of the
increments in the exponent. -/
theorem sum_cost (g : Fin n) (f : Fin n → Fin l → Nat)
    (each : ∀ j, Cost G S u (fun x => gp G g (f x j))) :
    Cost G S (l*u) (fun x => gp G g (sumFin l (f x))) := by
  induction l with
  | zero => exact ⟨[],Nat.zero_le _,fun _ => rfl⟩
  | succ l ih =>
    have first := ih (fun x i => f x i.castSucc) (fun i => each i.castSucc)
    rw [Nat.succ_mul l]
    apply (first.mul (each (Fin.last l))).congr
    intro x
    rw [← gp_add,sumFin]

theorem Basis.any_part (base : Basis A S) (i : Fin d) (g : Fin n)
    (f : Fin n → Fin d → Nat)
    (depends : ∀ x y j, inc A i x j = inc A i y j → f x j = f y j) :
    Cost G S (d^(pairCost+1)) (fun x => gp G g (sumFin d (f x))) := by
  rw [Nat.pow_succ,Nat.mul_comm]
  apply sum_cost
  intro j
  apply base.paired i j
  intro x y e q
  exact congrArg (gp G g) (depends x y j (by unfold inc; rw [e,q]))

/-- A point on a rotation of r letters distinguishes the first r powers.
Two spare letters allow the parity correction even when r is even. -/
theorem Basis.counter (base : Basis A S) (pos : 0 < r) (space : r+2 ≤ d) :
    ∃ g, ∀ i j, i < r → j < r → gp G g i = gp G g j → i = j := by
  obtain ⟨f,even,cycle,_,_⟩ := Segment.spin pos space
  obtain ⟨g,act⟩ := base.alt.full _ even
  have le := Nat.le_trans (Nat.le_add_right _ _) space
  have law (i : Fin d) (lt : i.val < r) := (act i).trans (cycle i lt)
  refine ⟨g,?_⟩
  intro i j si sj eq
  have x := Segment.travel pos le law si
  rw [eq,Segment.travel pos le law sj] at x
  exact congrArg Fin.val x.symm

theorem Basis.tally (base : Basis A S) (g : Fin n) (room : r ≤ d)
    (inj : ∀ i j, i < r → j < r → gp G g i = gp G g j → i = j)
    (i : Fin d) (f : Fin n → Fin d → Nat)
    (depends : ∀ x y j, inc A i x j = inc A i y j → f x j = f y j)
    (small : ∀ x, sumFin d (f x) < r) :
    ∃ c : Fin n → Fin d, Probe G S (d^(pairCost+1)) c ∧ ∀ x, (c x).val = sumFin d (f x) := by
  let c := fun x => (⟨sumFin d (f x),Nat.lt_of_lt_of_le (small x) room⟩ : Fin d)
  refine ⟨c,?_,fun _ => rfl⟩
  intro x y ne
  refine ⟨_,base.any_part i g f depends,?_,?_⟩
  · intro z w eq
    exact congrArg (gp G g) (congrArg Fin.val eq)
  · exact fun e => ne (Fin.ext (inj _ _ (small x) (small y) e))

/-! ## Computing the insertion rank with two bounded counts -/

def rank (A : Action G d) (i : Fin d) (x : Fin n) := sumFin d (inc A i x)

def position (A : Action G d) (x : Fin n) (j : Fin d) (p : Nat) :=
  pre (fun i => digit (A.act x i).val (A.act x j).val) p

theorem rank_eq (A : Action G d) (i : Fin d) (x : Fin n) :
    rank A i x = position A x i i.val := rfl

theorem rank_le (A : Action G d) (i : Fin d) (x : Fin n) : rank A i x ≤ i.val :=
  pre_bound (Nat.le_of_lt i.isLt) (fun _ => digit_le _ _)

def label (A : Action G d) (i : Fin d) (x : Fin n) : Fin d :=
  ⟨rank A i x,Nat.lt_of_le_of_lt (rank_le A i x) i.isLt⟩

def rankCost := stepCost 2 (pairCost+1)

/-- Split off the last three comparisons. Counts in both parts lie below
d-2 and hence use one even rotation. This avoids a parity case split on d. -/
theorem Basis.rank_lookup (base : Basis A S) (i : Fin d)
    (f : Factors (label A i) F) : Cost G S (d^rankCost) F := by
  obtain ⟨p,e⟩ := SWP.gap (Nat.le_trans (by decide : 3 ≤ 10) base.big)
  rw [Nat.add_comm] at e
  have le : 7 ≤ p := by
    have h := base.big
    have u : 7+3 ≤ p+3 := Nat.le_trans h (Nat.le_of_eq e.symm)
    exact Nat.le_of_add_le_add_right u
  have space : p+1+2 ≤ d := Nat.le_of_eq e
  obtain ⟨g,inj⟩ := base.counter (Nat.succ_pos p) space
  have room := Nat.le_trans (Nat.le_add_right _ _) space
  let first := fun x (j : Fin d) => if j.val < p then inc A i x j else 0
  let rest := fun x (j : Fin d) => if j.val < p then 0 else inc A i x j
  have small (x) : sumFin d (first x) < p+1 :=
    Nat.lt_succ_of_le (pre_bound (Nat.le_trans (Nat.le_succ _) room) (inc_le A i x))
  have short (x) : sumFin d (rest x) < p+1 :=
    Nat.lt_succ_of_le (Nat.le_trans (post_bound e (inc_le A i x))
      (Nat.le_trans (by decide : 3 ≤ 7) le))
  obtain ⟨u,pu,hu⟩ := base.tally g room inj i first
    (fun _ _ _ h => by unfold first; rw [h]) small
  obtain ⟨v,pv,hv⟩ := base.tally g room inj i rest
    (fun _ _ _ h => by unfold rest; rw [h]) short
  apply (pu.pair pv).polynomial base (Nat.le_of_eq (Nat.pow_two d).symm) (by decide)
  intro x y eq
  have parts (x) : (u x).val + (v x).val = rank A i x := by
    rw [hu,hv]
    exact partition (inc A i x) p
  obtain ⟨a,b⟩ := Extract.unpack eq
  apply f
  apply Fin.ext
  change rank A i x = rank A i y
  rw [← parts,← parts,a,b]

theorem Basis.rank_test (base : Basis A S) (i : Fin d) :
    Probe G S (d^rankCost) (label A i) := base.probe _ fun _ => base.rank_lookup i

end

section

/-! ## A permutation inserting the new image at its rank -/

def bump (r j : Nat) := if j < r then j else j+1

theorem bump_small {r i j : Nat} (h : j < i) : bump r j ≤ i := by
  unfold bump
  by_cases b : j < r
  · rw [ite_eq_left b]; exact Nat.le_of_lt h
  · rw [ite_eq_right b]; exact h

theorem bump_skip (r j : Nat) : bump r j ≠ r := by
  unfold bump
  by_cases b : j < r
  · rw [ite_eq_left b]; exact Nat.ne_of_lt b
  · rw [ite_eq_right b]; exact Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_of_not_lt b))

theorem bump_inj {r i j : Nat} (e : bump r i = bump r j) : i = j := by
  unfold bump at e
  by_cases a : i < r
  · rw [ite_eq_left a] at e
    by_cases b : j < r
    · rwa [ite_eq_left b] at e
    · rw [ite_eq_right b] at e
      exact (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le a (Nat.le_of_not_lt b))) e).elim
  · rw [ite_eq_right a] at e
    by_cases b : j < r
    · rw [ite_eq_left b] at e
      exact (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le b (Nat.le_of_not_lt a))) e.symm).elim
    · rw [ite_eq_right b] at e; exact Nat.succ.inj e

/-- Move i to r, shifting intervening ranks up by one. -/
def insert (i r j : Fin d) : Fin d :=
  if h : j.val < i.val then
    ⟨bump r.val j.val,Nat.lt_of_le_of_lt (bump_small h) i.isLt⟩
  else if j = i then r else j

variable {i j z w : Fin d}

theorem early (r : Fin d) (h : j.val < i.val) :
    (insert i r j).val = bump r.val j.val := by rw [insert,dite_eq_left h]

theorem at_i (i r : Fin d) : insert i r i = r := by
  rw [insert,dite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl]

theorem later (r : Fin d) (h : i.val < j.val) : insert i r j = j := by
  rw [insert,dite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt h)),
    ite_eq_right (show j ≠ i from fun e => Nat.ne_of_lt h (congrArg Fin.val e.symm))]

theorem earlier_only {r : Fin d} (low : j.val < i.val) (e : insert i r j = insert i r w) :
    j = w := by
  have p := (early r low).symm.trans (congrArg Fin.val e)
  rcases Nat.lt_or_ge w.val i.val with h|h
  · rw [early r h] at p
    exact Fin.ext (bump_inj p)
  rcases Nat.eq_or_lt_of_le h with v|v
  · rw [show w = i from Fin.ext v.symm,at_i] at p
    exact (bump_skip _ _ p).elim
  · rw [later r v] at p
    exact (Nat.ne_of_lt (Nat.lt_of_le_of_lt (bump_small low) v) p).elim

theorem insert_inj {r : Fin d} (ok : r.val ≤ i.val) : Injective (insert i r) := by
  intro x y e
  rcases Nat.lt_or_ge x.val i.val with l|a
  · exact earlier_only l e
  rcases Nat.lt_or_ge y.val i.val with l|b
  · exact (earlier_only l e.symm).symm
  rcases Nat.eq_or_lt_of_le a with eq|lt
  · rw [show x = i from Fin.ext eq.symm,at_i] at e
    rcases Nat.eq_or_lt_of_le b with h|h
    · exact Fin.ext (eq.symm.trans h)
    · rw [later r h] at e
      exact (Nat.ne_of_lt (Nat.lt_of_le_of_lt ok h) (congrArg Fin.val e)).elim
  · rw [later r lt] at e
    rcases Nat.eq_or_lt_of_le b with h|h
    · rw [show y = i from Fin.ext h.symm,at_i] at e
      exact (Nat.ne_of_lt (Nat.lt_of_le_of_lt ok lt) (congrArg Fin.val e.symm)).elim
    · rwa [later r h] at e

end

section
open SWP.Probability (sumFin sumFin_congr)

/-! ## The rank invariant for every prefix of the images -/

theorem position_card (A : Action G d) (x : Fin n) (j : Fin d) (p : Nat) :
    position A x j p =
      coreCard (fun i => i.val < p ∧ (A.act x i).val < (A.act x j).val) := by
  apply sumFin_congr
  intro i
  by_cases h : i.val < p
  · rw [ite_eq_left h]
    exact Counting.indicator ⟨fun e => ⟨h,e⟩,fun e => e.2⟩
  · rw [ite_eq_right h,ite_eq_right (fun e => h e.1)]

theorem less (A : Action G d) (x : Fin n) {j i : Fin d} (early : j.val < p)
    (lower : (A.act x j).val < (A.act x i).val) :
    position A x j p < position A x i p := by
  rw [position_card,position_card]
  exact Counting.card_lt (i:=j) (fun _ h => ⟨h.1,Nat.lt_trans h.2 lower⟩)
    ⟨early,lower⟩ (fun h => Nat.lt_irrefl _ h.2)

theorem above (A : Action G d) (x : Fin n) {j i : Fin d}
    (higher : ¬(A.act x j).val < (A.act x i).val) (p : Nat) :
    position A x i p ≤ position A x j p := by
  rw [position_card,position_card]
  exact Counting.card_mono (fun _ h => ⟨h.1,Nat.lt_of_lt_of_le h.2 (Nat.le_of_not_lt higher)⟩)

theorem old_position (A : Action G d) (x : Fin n) {j i : Fin d} (old : j.val < i.val) :
    position A x j (i.val+1) = bump (rank A i x) (position A x j i.val) := by
  have e : position A x j (i.val+1) =
      position A x j i.val + digit (A.act x i).val (A.act x j).val :=
    pre_step (fun s => digit (A.act x s).val (A.act x j).val) i
  rw [e,rank_eq,bump,digit]
  by_cases lo : (A.act x j).val < (A.act x i).val
  · rw [ite_eq_left (less A x old lo),ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt lo)),Nat.add_zero]
  · have ne : (A.act x i).val ≠ (A.act x j).val := fun h =>
      Nat.ne_of_lt old (congrArg Fin.val (A.inj x _ _ (Fin.ext h)).symm)
    have hi := Nat.lt_of_le_of_ne (Nat.le_of_not_lt lo) ne
    rw [ite_eq_left hi,ite_eq_right (Nat.not_lt_of_ge (above A x lo i.val))]

theorem new_position (A : Action G d) (x : Fin n) (i : Fin d) :
    position A x i (i.val+1) = rank A i x := by
  have e : position A x i (i.val+1) =
      rank A i x + digit (A.act x i).val (A.act x i).val :=
    pre_step (fun s => digit (A.act x s).val (A.act x i).val) i
  rw [e,digit,ite_eq_right (Nat.lt_irrefl _),Nat.add_zero]

theorem end_position (A : Action G d) (x : Fin n) (j : Fin d) :
    position A x j d = (A.act x j).val := by
  let b : FinBij d := ⟨A.act x,A.act (G.inv x),A.redo x,A.undo x⟩
  let f := fun i : Fin d => digit i.val (A.act x j).val
  have eq : position A x j d = sumFin d (fun i => f (b.toFun i)) :=
    sumFin_congr (fun i => ite_eq_left i.isLt)
  rw [eq,sumFin_bijection]
  exact pre_card d _ (Nat.le_of_lt (A.act x j).isLt)

end

/-! ## The product of the actual rank insertions -/

theorem live_position (A : Action G d) (x : Fin n) {j : Fin d} (old : j.val < p)
    (le : p ≤ d) : position A x j p < p := by
  rw [position_card]
  have lt := Counting.card_lt (P := fun i => i.val < p ∧ (A.act x i).val < (A.act x j).val)
    (Q := fun i : Fin d => i.val < p) (i:=j) (fun _ h => h.1) old
    (fun h => Nat.lt_irrefl _ h.2)
  exact Nat.lt_of_lt_of_eq lt (pre_card d p le)

/-- Permutation after the first p insertions, fixing all later positions. -/
def initial (A : Action G d) (x : Fin n) (p : Nat) (j : Fin d) :=
  if h : j.val < p ∧ p ≤ d then
    (⟨position A x j p,Nat.lt_of_lt_of_le (live_position A x h.1 h.2) h.2⟩ : Fin d)
  else j

theorem first (A : Action G d) (x : Fin n) (j) : initial A x 0 j = j := by
  rw [initial,dite_eq_right (fun h => Nat.not_lt_zero _ h.1)]

theorem inside (A : Action G d) (x : Fin n) {j : Fin d} (old : j.val < p) (le : p ≤ d) :
    (initial A x p j).val = position A x j p := by
  rw [initial,dite_eq_left (And.intro old le)]

theorem outside (A : Action G d) (x : Fin n) {j : Fin d} (late : p ≤ j.val) :
    initial A x p j = j := by
  rw [initial,dite_eq_right (fun h => Nat.not_lt_of_le late h.1)]

theorem final_value (A : Action G d) (x : Fin n) (j) : initial A x d j = A.act x j :=
  Fin.ext ((inside A x j.isLt (Nat.le_refl d)).trans (end_position A x j))

theorem insertion (A : Action G d) (x : Fin n) (i j : Fin d) :
    initial A x (i.val+1) j = insert i (label A i x) (initial A x i.val j) := by
  rcases Nat.lt_or_ge j.val i.val with lt|ge
  · have ei := inside A x lt (Nat.le_of_lt i.isLt)
    have h := Nat.lt_of_le_of_lt (Nat.le_of_eq ei) (live_position A x lt (Nat.le_of_lt i.isLt))
    apply Fin.ext
    rw [inside A x (Nat.lt_succ_of_lt lt) i.isLt,old_position A x lt,early _ h,ei]
    rfl
  rw [outside A x ge]
  rcases Nat.eq_or_lt_of_le ge with eq|lt
  · rw [show j = i from Fin.ext eq.symm,at_i]
    exact Fin.ext ((inside A x (Nat.lt_succ_self _) i.isLt).trans (new_position A x i))
  · rw [outside A x lt,later _ lt]

section

/-! ## A signed insertion table and the parity of every prefix -/

def Sign (f : Fin d → Fin d) (b : Bool) := if b then Support.Odd f else Support.Even f

variable {f g : Fin d → Fin d} {e z : Bool}

theorem Sign.congr (h : Sign f e) (eq : ∀ i, f i = g i) : Sign g e := by
  cases e with
  | false => exact (show Support.Even f from h).congr eq
  | true =>
    obtain ⟨xs,j,len,ev⟩ := (show Support.Odd f from h)
    exact ⟨xs,j,len,fun i => (ev i).trans (eq i)⟩

theorem Sign.mul (a : Sign f e) (b : Sign g z) :
    Sign (fun i => f (g i)) (Bool.xor e z) := by
  cases e <;> cases z
  · exact (show Support.Even f from a).mul b
  · obtain ⟨xs,j,ex,hx⟩ := (show Support.Even f from a)
    obtain ⟨ys,k,ey,hy⟩ := (show Support.Odd g from b)
    refine ⟨xs++ys,j+k,?_,fun i => by rw [Support.run_append,hx,hy]⟩
    rw [List.length_append,ex,ey,← Nat.add_assoc (j+j),Nat.add_add_add_comm]
  · obtain ⟨xs,j,ex,hx⟩ := (show Support.Odd f from a)
    obtain ⟨ys,k,ey,hy⟩ := (show Support.Even g from b)
    refine ⟨xs++ys,j+k,?_,fun i => by rw [Support.run_append,hx,hy]⟩
    rw [List.length_append,ex,ey,Nat.add_right_comm (j+j) 1,Nat.add_add_add_comm]
  · exact (show Support.Odd f from a).mul b

abbrev Signs (d : Nat) := Fin d → Fin d → Bool

def Valid (s : Signs d) := ∀ i j, j.val ≤ i.val → Sign (insert i j) (s i j)

theorem signs (d : Nat) : ∃ s : Signs d, Valid s := by
  let P (i j : Fin d) (t : Bool) := j.val ≤ i.val → Sign (insert i j) t
  refine CosetWords.finite_selection (fun i (s : Fin d → Bool) => ∀ j, P i j (s j)) ?_
  intro i
  apply CosetWords.finite_selection (P i)
  intro j
  by_cases h : j.val ≤ i.val
  · rcases Support.parity_of_injective (insert_inj h) with yes|no
    · exact ⟨false,fun _ => yes⟩
    · exact ⟨true,fun _ => no⟩
  · exact ⟨false,fun e => (h e).elim⟩

def next_sign (A : Action G d) (s : Signs d) (x : Fin n) (k : Nat) : Bool :=
  if h : k < d then
    let i : Fin d := ⟨k,h⟩
    s i (label A i x)
  else false

def carry (A : Action G d) (s : Signs d) (x : Fin n) : Nat → Bool
  | 0 => false
  | k+1 => Bool.xor (next_sign A s x k) (carry A s x k)

variable {tags : Signs d}

theorem carry_step (A : Action G d) (tags : Signs d) (x : Fin n) (i : Fin d) :
    carry A tags x (i.val+1) = Bool.xor (tags i (label A i x)) (carry A tags x i.val) := by
  rw [carry,next_sign,dite_eq_left i.isLt]

theorem Valid.prefix_sign (ok : Valid tags) (A : Action G d) (x : Fin n) (le : p ≤ d) :
    Sign (initial A x p) (carry A tags x p) := by
  induction p with
  | zero => exact (Sign.congr (e:=false) (f:=fun i => i) Support.even_id
      (fun j => (first A x j).symm))
  | succ p ih =>
    let i : Fin d := ⟨p,le⟩
    have a := ok i (label A i x) (rank_le A i x)
    have e := (a.mul (ih (Nat.le_of_succ_le le))).congr (fun j => (insertion A x i j).symm)
    rw [← carry_step] at e
    exact e

theorem Valid.final_sign (ok : Valid tags) (alt : Alternating A) (x : Fin n) :
    carry A tags x d = false := by
  have e := (ok.prefix_sign A x (Nat.le_refl d)).congr (final_value A x)
  cases eq : carry A tags x d with
  | false => rfl
  | true =>
    rw [eq] at e
    exact (EvenStabilizer.different (alt.even x) e).elim

end

end SWP.Alt
