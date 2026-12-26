import SWP.S07OrbitRouting.Routing.OrbitCycles
import SWP.S08OrbitComparisons.Assembly.Isolate

/-! # Selecting a tested power and obtaining its exact period on the right action -/

namespace SWP.Row
open SWP.PositiveWalk SWP.Counting
open SWP.Affine (gp gp_mul)
open SWP.AltInvert (Dictionary expand evaluate)
open SWP.EdgeRead (target target_perm)
open SWP.Trials (pos Period Fixed Accept)
open SWP.Boundary (Stops)
open SWP.OrbitPull (Node)
open SWP.Transport (Universal Reach Traverses)
open SWP.Gate (Bound)
open SWP.Abelian (cycleLen cycleLen_le cycleLen_pos cycleLen_fix)
variable {a b c d e h k l m n p q r s t u v K L : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {A₀ : Support.Action G d} {g x y z : Fin n} {i j : Fin d}
  {w : PositiveWord a} {V : PositiveWord b}
variable {H₀ : Fin n → Prop} {A : FinGroup a} {P : FinGroup r} {ψ : Fin n → Fin a}
  {θ : Fin n → Fin r} {o : Node G H₀ A ψ P θ}

theorem walk_eq (A : Support.Action G d) (g i s) :
    walk (target A g) i s = pos A g i s := by
  induction s with
  | zero => exact (Trials.start _ _ _).symm
  | succ s ih => rw [walk,ih,Trials.step]

theorem power_walk (A : Support.Action G d) (g i s t) :
    walk (OrbitCycles.stepPow (target A g) s) i t = pos A (gp G g s) i t := by
  rw [OrbitCycles.walk_stepPow,walk_eq,pos,pos,gp_mul]

theorem period (e : cycleLen (OrbitCycles.stepPow (target A₀ g) s) i = p) :
    Period A₀ (gp G g s) i p := by
  have a := OrbitCycles.stepPow_injective (target_perm A₀ g) s
  rw [← e]
  refine ⟨cycleLen_pos a _,?_,?_⟩
  · rw [← power_walk]; exact cycleLen_fix a _
  intro t ht lt
  rw [← power_walk]
  exact fun h => lt.not_ge (OrbitCycles.cycleLen_le_of_walk a ht h)

theorem right_positive {a b : Nat} (h : 0 < a*b) : 0 < b := by
  cases b with
  | zero =>
    rw [Nat.mul_zero] at h
    exact h
  | succ b => exact Nat.succ_pos _

theorem select (pp : 0 < p) (h : cycleLen (target A₀ g) i = p*s) :
    0 < s ∧ s ≤ d ∧ Period A₀ (gp G g s) i p := by
  have a := target_perm A₀ g
  have h₁ := cycleLen_pos a i
  have h₂ := cycleLen_le a i
  rw [h] at h₁ h₂
  have ps := right_positive h₁
  refine ⟨ps,Nat.le_trans (Nat.le_mul_of_pos_left _ pp) h₂,?_⟩
  exact period (OrbitCycles.cycleLen_stepPow_of_eq_mul a pp ps h)

/-! ## Prime thresholds separate all tested powers -/

theorem hit (pr : Periods.Prime p) (h : p^(e+1) ∣ cycleLen (target A₀ g) i) :
    ∃ s, 0 < s ∧ s ≤ d ∧ p^e ∣ s ∧ Period A₀ (gp G g s) i p := by
  obtain ⟨q,u⟩ := h
  rw [Nat.pow_succ,Nat.mul_comm _ p,Nat.mul_assoc] at u
  obtain ⟨ps,le,t⟩ := select pr.pos u
  exact ⟨_,ps,le,⟨q,rfl⟩,t⟩

theorem synchronized (A : Support.Action G d) (z i j) :
    ∃ l, 0 < l ∧ l ≤ d*d ∧ pos A z i l = i ∧ pos A z j l = j := by
  have a := target_perm A z
  obtain ⟨e,h⟩ := OrbitCycles.simultaneous_return a i j
  rw [walk_eq] at e h
  exact ⟨_,Nat.mul_pos (cycleLen_pos a _) (cycleLen_pos a _),
    OrbitCycles.simultaneous_return_le a _ _,e,h⟩

/-! ## Finding the visible cycle from the order of the point image -/

def Returns (A : Support.Action G d) (g : Fin n) (L : Nat) :=
  ∀ i, pos A g i L = i

structure PointOrder (A : Support.Action G d) (g : Fin n) (L : Nat) : Prop where
  positive : 0 < L
  returns : Returns A g L
  least : ∀ l, 0 < l → Returns A g l → L ≤ l

theorem quotient (o : Node G H₀ A ψ P θ) (g l) :
    gp P (θ g) l = P.one ↔ Returns o.F g l := by
  have e : θ (gp G g l) = gp P (θ g) l :=
    ThirdBound.map_gp (CosetWords.whole_subgroup _)
      (show Section.Hom G CosetWords.Whole P θ from fun a b _ _ => o.point.map_mul a b)
      (show CosetWords.Whole g from trivial) _
  rw [← e]
  constructor
  · intro h i
    have a := (o.fixed _).mp h i
    unfold pos target
    rw [← a,← o.F.mul,G.inv_mul,o.F.one,a]
  intro h
  apply (o.fixed _).mpr
  intro i
  exact (congrArg (o.F.act _) (h i)).symm.trans (EdgeRead.target_cancel o.F _ i)

theorem of_order (o : Node G H₀ A ψ P θ) (g) (h : 0 < L)
    (a : gp P (θ g) L = P.one) (b : ∀ l, 0 < l → gp P (θ g) l = P.one → L ≤ l) :
    PointOrder o.F g L :=
  ⟨h,(quotient o _ _).mp a,fun l hl c => b l hl ((quotient o _ _).mpr c)⟩

theorem divides (h : Returns A₀ g L) (i) : cycleLen (target A₀ g) i ∣ L :=
  OrbitCycles.cycleLen_dvd_walk (target_perm A₀ _) ((walk_eq _ _ _ _).trans (h i))

theorem detect (pr : Periods.Prime p) (ord : PointOrder A₀ g L) (dv : p^(e+1) ∣ L) :
    ∃ i, p^(e+1) ∣ cycleLen (target A₀ g) i := by
  rcases casesOf (fun i => p^(e+1) ∣ cycleLen (target A₀ g) i) with yes|no
  · exact yes
  obtain ⟨t,eq⟩ := dv
  rw [Nat.pow_succ,Nat.mul_comm _ p,Nat.mul_assoc] at eq
  let u := p^e*t
  have pos : 0 < u := right_positive (Nat.lt_of_lt_of_eq ord.positive eq)
  have small : u < L := by
    rw [eq]
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.one_mul u).symm) (Nat.mul_lt_mul_of_pos_right pr.1 pos)
  apply False.elim (Nat.not_le_of_gt small (ord.least u pos ?_))
  intro i
  obtain ⟨v,ev⟩ := divides ord.returns i
  have q : p ∣ v := by
    by_cases h : p ∣ v
    · exact h
    apply False.elim (no i (pr.power_cancel h ?_))
    rw [Nat.mul_comm v,← ev]
    exact ⟨t,by rw [Nat.pow_succ,Nat.mul_comm _ p,Nat.mul_assoc,← eq]⟩
  obtain ⟨k,rfl⟩ := q
  rw [Nat.mul_left_comm] at ev
  have e' : u = cycleLen (target A₀ g) i*k :=
    Nat.eq_of_mul_eq_mul_left pr.pos (eq.symm.trans ev)
  rw [e',← walk_eq]
  exact walk_mul_cycle (cycleLen_fix (target_perm A₀ _) i) k

/-! ## A successful return with every intermediate comparison -/

theorem returns_two (A : Support.Action G d) (z g i) :
    ∃ l, 0 < l ∧ l ≤ d*d ∧ Fixed A (gp G z l) g i 2 := by
  obtain ⟨l,h,le,u,v⟩ := synchronized A z i (pos A g i 1)
  refine ⟨l,h,le,?_⟩
  intro t lt
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with e|e
  · rw [e]; exact v
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e),Trials.start]
  exact u

def ReturnBound (A : Support.Action G d) (z : Fin n) (K p : Nat) :=
  p = 2 ∨ ∃ l, 0 < l ∧ l ≤ K^10 ∧ Returns A z l

theorem accepted (big : 2 ≤ K) (size : d ≤ K^2) (h : Period A₀ g i p)
    (ret : ReturnBound A₀ z K p) :
    ∃ l, 0 < l ∧ l ≤ K^10 ∧ Accept A₀ (gp G z l) g i i p := by
  have a : ∃ l, 0 < l ∧ l ≤ K^10 ∧ Fixed A₀ (gp G z l) g i p := by
    rcases ret with rfl|⟨l,hl,le,u⟩
    · obtain ⟨l,hl,le,u⟩ := returns_two A₀ z g i
      have t : Bound K 2 d := ⟨size⟩
      exact ⟨l,hl,Nat.le_trans le (Nat.le_trans (t.prod t).le
        (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) big) (by decide))),u⟩
    exact ⟨l,hl,le,fun _ _ => u _⟩
  obtain ⟨l,hl,le,u⟩ := a
  exact ⟨l,hl,le,Trials.complete_iff.mpr ⟨h,⟨⟨0,h.1⟩,Trials.start _ _ _⟩,u⟩⟩

theorem live (big : 2 ≤ K) (size : d ≤ K^2) (pr : Periods.Prime p)
    (ord : PointOrder A₀ g L) (dv : p^(e+1) ∣ L) (ret : ReturnBound A₀ z K p) :
    ∃ i, ∃ s, 0 < s ∧ s ≤ K^2 ∧ p^e ∣ s ∧
    ∃ l, 0 < l ∧ l ≤ K^10 ∧ Accept A₀ (gp G z l) (gp G g s) i i p := by
  obtain ⟨i,h⟩ := detect pr ord dv
  obtain ⟨s,ps,le,t,w⟩ := hit pr h
  exact ⟨i,s,ps,Nat.le_trans le size,t,accepted big size w ret⟩

section
open SWP.Batch.Sum (left right rest)
variable {F : Dictionary b t} {W : PositiveWord (t+b)} {α : Type}

/-! ## Cutting off exactly the unused final spacer -/

def trim : PositiveWord (t+b) → PositiveWord (t+b)
  | [] => []
  | i::w => match trim w with
    | [] => if i.val < t then [i] else []
    | j::v => i::j::v

theorem retained (u : PositiveWord (t+b)) (i : Fin t) (w) :
    trim (u++(left b i::w)) = u++(left b i::trim w) := by
  induction u with
  | nil =>
    rw [List.nil_append,List.nil_append,trim]
    cases trim w with
    | nil => exact ite_eq_left i.isLt
    | cons => rfl
  | cons j u ih =>
    rw [List.cons_append,List.cons_append,trim,ih]
    cases u <;> rfl

def Ends (w : PositiveWord (t+b)) :=
  w = [] ∨ ∃ u i, w = u++[left b i]

theorem ends (w : PositiveWord (t+b)) : Ends (trim w) := by
  induction w with
  | nil => exact .inl rfl
  | cons i w ih =>
    rw [trim]
    rcases ih with eq|⟨u,j,eq⟩
    · rw [eq]
      dsimp only
      by_cases h : i.val < t
      · rw [ite_eq_left h]
        exact .inr ⟨[],⟨i.val,h⟩,rfl⟩
      exact .inl (ite_eq_right h)
    rw [eq]
    exact .inr ⟨i::u,j,by cases u <;> rfl⟩

theorem cut (w : PositiveWord (t+b)) : ∃ v, w = trim w ++ v ∧ ∀ j ∈ v, t ≤ j.val := by
  induction w with
  | nil => exact ⟨[],rfl,fun _ h => nomatch h⟩
  | cons i w ih =>
    obtain ⟨v,eq,h⟩ := ih
    rw [trim]
    cases e : trim w with
    | nil =>
      rw [e] at eq
      dsimp only
      by_cases l : i.val < t
      · rw [ite_eq_left l]
        exact ⟨v,congrArg (List.cons i) eq,h⟩
      rw [ite_eq_right l,eq]
      refine ⟨i::v,rfl,?_⟩
      intro j hj
      cases hj with
      | head => exact Nat.le_of_not_lt l
      | tail _ k => exact h _ k
    | cons j u =>
      rw [e] at eq
      exact ⟨v,congrArg (List.cons i) eq,h⟩

theorem short (w : PositiveWord (t+b)) : (trim w).length ≤ w.length := by
  obtain ⟨v,e,_⟩ := cut w
  have h := congrArg List.length e
  rw [List.length_append] at h
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h.symm)

/-! ## Raw navigation letters and every trial reference in one alphabet -/

def mix (U : Fin t → α) (V : Fin b → α) (x : Fin (t+b)) :=
  if h : x.val < t then U ⟨x.val,h⟩ else V ⟨x.val-t,rest h⟩

theorem first (U : Fin t → α) (V : Fin b → α) (i : Fin t) : mix U V (left b i) = U i :=
  dite_eq_left i.isLt

theorem last (U : Fin t → α) (V : Fin b → α) (i : Fin b) : mix U V (right t i) = V i := by
  have le : t ≤ (right t i).val := Nat.le_add_right _ _
  rw [mix,dite_eq_right (Nat.not_lt_of_ge le)]
  apply congrArg V
  exact Fin.ext (Nat.add_left_cancel (Nat.add_sub_of_le le))

def alphabet (F : Dictionary b t) : Dictionary b (t+b) := mix F (fun i => [i])

def values (G : FinGroup n) (S : Fin b → Fin n) (F : Dictionary b t) :=
  AltInvert.val G S (alphabet F)

theorem raw (G : FinGroup n) (S : Fin b → Fin n) (F : Dictionary b t) (i) :
    values G S F (right t i) = S i := by
  rw [values,AltInvert.val,alphabet,last,evalPositive,evalPositive,G.mul_one]

theorem lift_path (F : Dictionary b t) (p : Reach (EdgeRead.arrows A₀ S) i j) :
    Reach (EdgeRead.arrows A₀ (values G S F)) i j := by
  have e (j x) :
      EdgeRead.arrows A₀ (values G S F) (right t j) x = EdgeRead.arrows A₀ S j x := by
    rw [EdgeRead.arrows,raw]; rfl
  induction p with
  | start => exact .start
  | step l _ ih =>
    rw [← e]
    exact .step (right t l) ih
  | back l _ ih =>
    rw [← e] at ih
    exact .back (right t l) ih

/-! ## Every reachable trial edge keeps its original transporting prefix -/

theorem transitive (o : Node G H₀ A ψ P θ) : Blocks.Transitive o.F := by
  intro i j
  obtain ⟨g,h⟩ := o.coord.orbit i j
  refine ⟨g,OrbitAction.Sends.unique o.coord ?_ h⟩
  intro z hz
  rw [← o.law _ _ _ hz]
  have u := o.wreath.auto g i
  have e : o.σ g i o.T.one = o.T.one := (show KernelTests.Hom o.T o.T _ from u.mul).one
  exact ⟨fun a => u.inj _ _ (a.trans e.symm),fun b => by rw [b,e]⟩

def Navigates (A : Support.Action G d) (S : Fin b → Fin n) :=
  ∀ i j, Reach (EdgeRead.arrows A S) i j

theorem navigation (o : Node G H₀ A ψ P θ) (gen : EdgeRead.Generated G S) :
    Navigates o.F S := by
  intro i j
  obtain ⟨g,h⟩ := transitive o j i
  obtain ⟨w,rfl⟩ := gen g
  have a := EdgeRead.reach_word o.F S w i i .start
  have e : target o.F (evalWord G S w) i = j := by
    rw [← h,target,← o.F.mul,G.inv_mul,o.F.one]
  rw [e] at a
  exact a

def Crosses (K : Nat) (W : PositiveWord (t+b)) :=
  ∀ (d) (T : Transport.Table (t+b) d), d ≤ K → Transport.Permutes T →
    ∀ i j, Reach T i j → ∀ x : Fin t, Traverses T W i j (left b x)

theorem retain (u : Universal K W) : Crosses K (trim W) := by
  intro d T le perm i j reach x
  obtain ⟨p,z,e,h⟩ := u d T le perm i j reach (left b x)
  exact ⟨p,trim z,by rw [e,retained],h⟩

def before (F : Dictionary b t) (s : Stops W) (i) := expand (alphabet F) (s.left i)

theorem visits (u : Crosses K W) (st : Stops W) (F : Dictionary b t)
    (le : d ≤ K) (nav : Navigates A₀ S) (i j) (x : Fin t) :
    ∃ h, st.label h = left b x ∧ target A₀ (evalPositive G S (before F st h)) i = j := by
  obtain ⟨p,z,e,k⟩ := u d _ le (fun _ => target_perm _ _) i j (lift_path F (nav i j)) x
  obtain ⟨h,a,c⟩ := st.covers p _ z e
  refine ⟨h,c,?_⟩
  rw [before,evaluate,a,Boundary.run]
  exact k

def tourDegree (s e : Nat) := 2*Boundary.degree (s+e+1)

theorem tour (big : 2 ≤ K) (letters : b ≤ K^e) (tests : t ≤ K^s)
    (nonempty : 0 < b) :
    ∃ W : PositiveWord (t+b), W.length ≤ K^tourDegree s e ∧ Ends W ∧ Crosses (K^2) W := by
  have a : Bound K e b := ⟨letters⟩
  have x : Bound K s t := ⟨tests⟩
  have y := (x.plus a big).le
  have h : K ≤ K^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide) big)
  have z := Nat.le_trans y (Nat.pow_le_pow_left h _)
  have g := Nat.le_trans big h
  obtain ⟨w,l,u⟩ := Transport.tour (Nat.lt_of_lt_of_le (by decide) g)
    (Nat.lt_of_lt_of_le nonempty (Nat.le_add_left _ t))
  have le := Nat.le_trans l (Boundary.budget g z)
  rw [← Nat.pow_mul] at le
  exact ⟨_,Nat.le_trans (short w) le,ends _,retain u⟩

end

end SWP.Row
