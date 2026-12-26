import SWP.S08OrbitComparisons.Assembly.Names

/-! # Three colors for a successor permutation without fixed points -/

namespace SWP.Isolate
open SWP.Names
open SWP.PositiveWalk SWP.Counting
open SWP.Affine (gp)
open SWP.Mixed (applyCoeffs)
open SWP.WordMerge (DegreeZero signCount)
open SWP.CosetWords (eval_append eval_single)
variable {a b c d e f h k l m n p r s t u v C L M N Q R : Nat} {T : FinGroup m} {Y : Fin a → Fin m}
  {i j : Fin p} {w z : SignedWord b} {x y : Fin m}
variable {D : Code m p b} {σ : Cycle p} {X : Model T p} {F : Model T p → Vec m p}
variable {A : FinGroup a} {P : FinGroup r}
open SWP.WordMerge (Candidate Coefficients arity ShortCoefficients Succeeds merged merge_length)
variable {cs : List (Fin m)} {P₀ P₁ : Candidate b}

def red : Fin 3 := ⟨0,by decide⟩
def blue : Fin 3 := ⟨1,by decide⟩
def gold : Fin 3 := ⟨2,by decide⟩

theorem third (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  by_cases h : red = i
  · by_cases e : blue = j
    · rw [← h,← e]; exact ⟨gold,by decide,by decide⟩
    rw [← h]; exact ⟨blue,by decide,e⟩
  by_cases k : red = j
  · by_cases e : blue = i
    · rw [← k,← e]; exact ⟨gold,by decide,by decide⟩
    rw [← k]; exact ⟨blue,e,by decide⟩
  exact ⟨red,h,k⟩

def Proper (σ : Cycle p) (c : Fin p → Fin 3) := ∀ i, c i ≠ c (σ.next i)

theorem colors (σ : Cycle p) : ∃ c, Proper σ c := by
  have existsPart (t) (le : t ≤ p) : ∃ c : Fin p → Fin 3, ∀ i : Fin p, i.val < t →
      (σ.next i).val < t → c i ≠ c (σ.next i) := by
    induction t with
    | zero => exact ⟨fun _ => red,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ t ih =>
      let j : Fin p := ⟨t,le⟩
      obtain ⟨c,u⟩ := ih (Nat.le_trans (Nat.le_succ _) le)
      obtain ⟨v,a,b⟩ := third (c (σ.prev j)) (c (σ.next j))
      refine ⟨fun i => if i = j then v else c i,?_⟩
      intro i hi hn
      dsimp only
      by_cases e : i = j
      · rw [e,ite_eq_left rfl,ite_eq_right (σ.moves j)]
        exact b
      rw [ite_eq_right e]
      by_cases d : σ.next i = j
      · rw [ite_eq_left d]
        rw [← d,σ.back] at a
        exact Ne.symm a
      rw [ite_eq_right d]
      exact u i ((Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)).resolve_left
        (fun k => e (Fin.ext k))) ((Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn)).resolve_left
          (fun k => d (Fin.ext k)))
  obtain ⟨c,h⟩ := existsPart p (Nat.le_refl _)
  exact ⟨c,fun i => h i i.isLt (σ.next i).isLt⟩

def paint (T : FinGroup m) (c : Fin p → Fin 3) (j : Fin 3) (x : Fin m) : Vec m p :=
  fun i => if c i = j then x else T.one

theorem painted {c : Fin p → Fin 3} (pc : Proper σ c) (D : Code m p b)
    (X : Model T p) (i x) :
    letters X σ D i (D.tag (paint T c (c i) x)) = T.mul x (X.base i) := by
  rw [tagged,block,paint,paint,ite_eq_left rfl,ite_eq_right (Ne.symm (pc i)),X.off,T.mul_one]

section
variable {c₀ : Fin p → Fin 3} {S : Fin b → Fin m}

/-! ## Positive inverse spellings on one color -/

def spelling (f : Fin m → PositiveWord b) (t : Fin b) : List (Fin m) → PositiveWord b
  | [] => []
  | v::vs => f v ++ (t::spelling f t vs)

theorem spelling_length (f : Fin m → PositiveWord b) (len : ∀ x, (f x).length = C)
    (t : Fin b) (cs : List (Fin m)) :
    (spelling f t cs).length = cs.length*(C+1) := by
  induction cs with
  | nil => exact (Nat.zero_mul _).symm
  | cons v vs ih =>
    rw [spelling,List.length_append,len,List.length_cons,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm C,Nat.add_right_comm,
      Nat.add_assoc]

theorem spelling_eval (f : Fin m → PositiveWord b) (eq : ∀ x, evalPositive T S (f x) = x)
    (t : Fin b) (cs : List (Fin m)) :
    T.mul (S t) (evalPositive T S (spelling f t cs)) =
      applyCoeffs T (S t) (cs++[T.one]) := by
  induction cs with
  | nil =>
    change T.mul (S t) T.one = T.mul (T.mul (S t) T.one) T.one
    rw [T.mul_one (T.mul _ _)]
  | cons v vs ih =>
    rw [spelling,word_eval_append,eq,evalPositive,ih,List.cons_append,applyCoeffs,T.mul_assoc]

theorem color_eval (a : Fin m → Fin b) (eq : ∀ x, S (a x) = T.mul x y)
    (cs : List (Fin m)) :
    T.mul y (evalPositive T S (cs.map a)) = applyCoeffs T y (cs++[T.one]) := by
  induction cs with
  | nil =>
    change T.mul y T.one = T.mul (T.mul y T.one) T.one
    rw [T.mul_one (T.mul _ _)]
  | cons v vs ih =>
    rw [List.map_cons,evalPositive,eq,T.mul_assoc v,ih,List.cons_append,applyCoeffs,T.mul_assoc]

def byColor (T : FinGroup m) (D : Code m p b) (c : Fin p → Fin 3) (cs : List (Fin m))
    (j : Fin 3) : Candidate b :=
  let a := fun x => D.tag (paint T c j x)
  fun t => spelling (fun x => a x::cs.map a) t cs

theorem color_length (T : FinGroup m) (D : Code m p b) (c : Fin p → Fin 3)
    (len : cs.length+1 = C) (j t) : (byColor T D c cs j t).length ≤ C*(C+1) := by
  unfold byColor
  dsimp only
  rw [spelling_length _ (C := C) (fun _ => by rw [List.length_cons,List.length_map,len])]
  exact Nat.mul_le_mul_right _ (Nat.le_of_succ_le (Nat.le_of_eq len))

theorem color_success (pc : Proper σ c₀) (law : Law T (cs++[T.one])) (D : Code m p b)
    (X : Model T p) (i) : Succeeds T (letters X σ D i) (byColor T D c₀ cs (c₀ i)) := by
  intro t
  refine (spelling_eval _ ?_ t cs).trans (law _)
  intro x
  dsimp only
  rw [evalPositive,painted pc,T.mul_assoc,color_eval _ (painted pc D X i),law,T.mul_one]

end

section
variable {S : Fin c → Fin n}

/-! ## Diagonal coefficients and constant inverse length -/

theorem law_reader (S : Fin b → Fin m) (f : Fin m → SignedWord b)
    (e : ∀ x, evalWord T S (f x) = x) (y : Fin m) (cs : List (Fin m)) :
    WordMerge.product T (evalWord T S) y (cs.map f) = applyCoeffs T y cs := by
  induction cs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.map_cons,WordMerge.product,e,ih,applyCoeffs,T.mul_assoc]

theorem diagonal (data : Mixed.Data T Y C) (σ : Cycle p) (D : Code m p b)
    (len : cs.length+1 = C) (law : Law T (cs++[T.one])) :
    ∃ A : Coefficients b, arity A = C ∧ ShortCoefficients A (cost C p) ∧
      (∀ w ∈ A.1::A.2, DegreeZero w) ∧
      ∀ (X : Model T p) i, WordMerge.Mixed T (letters X σ D i) A := by
  obtain ⟨f,h⟩ := CosetWords.finite_selection (fun z (w : SignedWord b) =>
    w.length ≤ cost C p ∧ DegreeZero w ∧
      ∀ (X : Model T p) i, evalWord T (letters X σ D i) w = z)
      (fun z => tuple data σ D (fun _ => z))
  have eq : ((cs++[T.one]).map f).length = C := by
    rw [List.length_map,List.length_append]; exact len
  cases d : (cs++[T.one]).map f with
  | nil =>
    rw [d] at eq
    exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_of_eq (len.trans eq.symm)))).elim
  | cons z zs =>
    rw [d] at eq
    refine ⟨(z,zs),eq,?_,?_,?_⟩
    · intro w hw
      change w ∈ z::zs at hw
      rw [← d] at hw
      obtain ⟨x,_,rfl⟩ := Sweep.mem_map_cases hw
      exact (h x).1
    · intro w hw
      change w ∈ z::zs at hw
      rw [← d] at hw
      obtain ⟨x,_,rfl⟩ := Sweep.mem_map_cases hw
      exact (h x).2.1
    intro X i x
    change WordMerge.product T _ x (z::zs) = _
    rw [← d,law_reader _ f (fun y => (h y).2.2 X i),law]

theorem common (A : Coefficients b) (P Q : Candidate b) (i j) :
    (merged A A P Q i).length = (merged A A P Q j).length := by
  rw [← WordMerge.weight_one,← WordMerge.weight_one (merged _ _ _ _ j),merged,merged,
    WordMerge.merge_weight_nat _ _ _ _ _ _ rfl,WordMerge.merge_weight_nat _ _ _ _ _ _ rfl]
  rfl

theorem tricolor (i : Fin 3) : i = red ∨ i = blue ∨ i = gold := by
  obtain ⟨v,h⟩ := i
  cases v with
  | zero => exact .inl rfl
  | succ v =>
    cases v with
    | zero => exact .inr (.inl rfl)
    | succ v =>
      cases v with
      | zero => exact .inr (.inr rfl)
      | succ v => exact (Nat.not_lt_of_ge (Nat.succ_le_succ
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))) h).elim

def mergedCost (C L M : Nat) := 2*C^2*(L+1)*(M+1)

theorem small (A : Coefficients b) (eq : arity A = C) (short : ShortCoefficients A L)
    (a : ∀ i, (P₀ i).length ≤ M) (b : ∀ i, (P₁ i).length ≤ M) (i) :
    (merged A A P₀ P₁ i).length ≤ mergedCost C L M := by
  rw [← eq]
  exact merge_length _ _ _ _ rfl short short a b i

end

/-! ## One positive inverse table for all responses -/

def inverseCost (C p : Nat) :=
  let M := C*(C+1)
  mergedCost C (cost C p) (M+mergedCost C (cost C p) M)

theorem inverse_table (data : Mixed.Data T Y C) (σ : Cycle p) (D : Code m p b) :
    ∃ P : Candidate b, ∃ l, l ≤ inverseCost C p ∧ (∀ i, (P i).length = l) ∧
      ∀ (X : Model T p) i, Succeeds T (letters X σ D i) P := by
  obtain ⟨cs,len,law⟩ := data.identities C (Nat.le_refl _)
  obtain ⟨A,eq,short,_,mixed⟩ := diagonal data σ D len law
  obtain ⟨c,pc⟩ := colors σ
  let R := byColor T D c cs
  let U := merged A A (R red) (R blue)
  let P := merged A A U (R gold)
  have a := color_length T D c len
  have t := small A eq short (a red) (a blue)
  have u : ∀ i, (P i).length ≤ inverseCost C p :=
    small A eq short (P₀ := U) (P₁ := R gold)
      (fun i => Nat.le_trans (t i) (Nat.le_add_left _ _))
      (fun i => Nat.le_trans (a gold i) (Nat.le_add_right _ _))
  refine ⟨P,_,u (unit T D),fun _ => common _ _ _ _ _,?_⟩
  intro X i
  have h : Succeeds T (letters X σ D i) (R (c i)) := color_success pc law D X i
  have j := mixed X i
  apply WordMerge.merge_succeeds T _ _ _ _ _ j j
  rcases tricolor (c i) with e|e|e
  · rw [e] at h
    exact .inl (WordMerge.merge_succeeds T _ _ _ _ _ j j (.inl h))
  · rw [e] at h
    exact .inl (WordMerge.merge_succeeds T _ _ _ _ _ j j (.inr h))
  rw [e] at h
  exact .inr h

/-! ## Degree-zero reading of the unknown default -/

def wrap (t : Fin b) (w : SignedWord b) : SignedWord b :=
  ([(t,true)]++w)++[(t,false)]

theorem wrap_zero (t : Fin b) (h : DegreeZero w) : DegreeZero (wrap t w) := by
  unfold DegreeZero wrap at *
  rw [sign_append,sign_append,sign_append,sign_append,h]
  change 1+signCount false w+0 = 0+signCount false w+1
  rw [Nat.zero_add,Nat.add_comm 1]

theorem conjugated (a : Name T σ D L F) :
    Name T σ D (L+2) (fun X i => conjugate T (X.base i) (F X i)) := by
  obtain ⟨w,len,zero,h⟩ := a
  refine ⟨wrap (unit T D) w,?_,wrap_zero _ zero,?_⟩
  · rw [wrap,List.length_append,List.length_append]
    change 1+w.length+1 ≤ _
    rw [Nat.add_comm 1]
    exact Nat.add_le_add_right len 2
  intro X i
  rw [wrap,eval_append,eval_append,eval_single,eval_single,h]
  change conjugate T (letters X σ D i (unit T D)) _ = _
  rw [unmarked]

theorem mixed_atom (data : Mixed.Data T Y C) (σ : Cycle p) (D : Code m p b)
    (l : Mixed.Letter a) :
    Name T σ D (cost C p+2) (fun X i => Mixed.readLetter T Y (X.base i) l) := by
  obtain ⟨j,r,d⟩ := l
  have z := tuple data σ D (fun _ => Y j)
  cases r <;> cases d
  · exact (z.mono (Nat.le_add_right _ _)).inv
  · exact z.mono (Nat.le_add_right _ _)
  · exact (conjugated z).inv
  · exact conjugated z

theorem mixed_name (data : Mixed.Data T Y C) (σ : Cycle p) (D : Code m p b)
    (w : Mixed.Word a) :
    Name T σ D (w.length*(cost C p+2)) (fun X i => Mixed.eval T Y (X.base i) w) := by
  induction w with
  | nil => exact Name.one T σ D _
  | cons l w ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (mixed_atom data σ D l).mul ih

def readCost (C p : Nat) := C*(cost C p+2)

theorem read_default (data : Mixed.Data T Y C) (σ : Cycle p) (D : Code m p b) :
    Name T σ D (readCost C p) (fun X => X.base) := by
  obtain ⟨w,le,reads⟩ := data.reads
  exact ((mixed_name data σ D w).mono (Nat.mul_le_mul_right _ le)).change
    (fun _ _ => reads _)

/-! ## Uniform power words in the block alphabet -/

theorem assign (h : Name T σ D L F) (data : Mixed.Data T Y C) (j : Fin (m+1)) :
    Name T σ D (L+cost C p) (fun X i => Alt.assign (F X i) j) := by
  rcases Coord.split j with rfl|⟨j,rfl⟩
  · exact (h.mono (Nat.le_add_right _ _)).change (fun _ _ => (Interval.last _ _).symm)
  exact ((tuple data σ D (fun _ => j)).mono (Nat.le_add_left _ _)).change
    (fun _ _ => (Interval.earlier id _ _).symm)

theorem plain (h : Name T σ D L F) (data : Mixed.Data T Y C) (w : Alt.Plain m) :
    Name T σ D (w.length*(L+cost C p)) (fun X i => Alt.value T (F X i) w) := by
  induction w with
  | nil => exact Name.one _ _ _ _
  | cons a w ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    obtain ⟨j,d⟩ := a
    cases d with
    | false => exact (assign h data j).inv.mul ih
    | true => exact (assign h data j).mul ih

theorem powers (h : Name T σ D L F) (data : Mixed.Data T Y C)
    (u : ClassicalPowers.Uniform T Q) (N) :
    Name T σ D (Q*(L+cost C p)) (fun X i => gp T (F X i) N) := by
  obtain ⟨w,r⟩ := u
  obtain ⟨le,e⟩ := r (.ofNat N)
  exact ((plain h data _).mono (Nat.mul_le_mul_right _ le)).change (fun _ _ => e _)

def signedCost (C p Q : Nat) := cost C p + Q*(readCost C p+cost C p)

def Desired (T : FinGroup m) (W : Vec m p) (N : Nat) (X : Model T p) (i : Fin p) :=
  T.mul (W i) (gp T (X.base i) N)

theorem request (data : Mixed.Data T Y C) (u : ClassicalPowers.Uniform T Q)
    (σ : Cycle p) (D : Code m p b) (W : Vec m p) (N) :
    Name T σ D (signedCost C p Q) (Desired T W N) :=
  (tuple data σ D W).mul (powers (read_default data σ D) data u N)

/-! ## Positive requests of any sufficiently large common length -/

def threshold (C p Q : Nat) :=
  let M := inverseCost C p
  signedCost C p Q * (M+1) + M*(1+readCost C p*(M+1)) + 1

def Realizes (T : FinGroup m) (σ : Cycle p) (D : Code m p b) (W : Vec m p)
    (N : Nat) (w : PositiveWord b) :=
  w.length = N ∧ ∀ X i, evalPositive T (letters X σ D i) w = Desired T W N X i

theorem positive (data : Mixed.Data T Y C) (powers : ClassicalPowers.Uniform T Q)
    (σ : Cycle p) (D : Code m p b) (W : Vec m p) (le : threshold C p Q ≤ N) :
    ∃ w, Realizes T σ D W N w := by
  obtain ⟨P,s,lim,len,ok⟩ := inverse_table data σ D
  obtain ⟨v,lv,dv,hv⟩ := (read_default data σ D).inv
  obtain ⟨w,lw,_,hw⟩ := request data powers σ D W N
  have bound (z : SignedWord b) := WordMerge.expand_length_le P _ (fun i =>
    Nat.le_trans (Nat.le_of_eq (len i)) lim) z
  have req := Nat.le_trans (bound w) (Nat.mul_le_mul_right _ lw)
  have pad := Nat.le_trans (bound v) (Nat.mul_le_mul_right _ lv)
  have room := Nat.le_trans (Nat.add_le_add req
      (Nat.mul_le_mul lim (Nat.add_le_add_left pad 1))) (Nat.le_trans (Nat.le_succ _) le)
  obtain ⟨z,l,h⟩ := WordMerge.exact_length P s len (unit T D) v dv w N room
  refine ⟨z,l,fun X i => (h m T _ (ok X i) ?_).trans (hw X i)⟩
  rw [unmarked,hv]

theorem batch (data : Mixed.Data T Y C) (powers : ClassicalPowers.Uniform T Q)
    (σ : Cycle p) (D : Code m p b) (W : Fin r → Vec m p) (le : threshold C p Q ≤ N) :
    ∃ w : Fin r → PositiveWord b, ∀ j, Realizes T σ D (W j) N (w j) :=
  CosetWords.finite_selection (fun j => Realizes T σ D (W j) N)
    (fun j => positive data powers σ D (W j) le)

end SWP.Isolate
