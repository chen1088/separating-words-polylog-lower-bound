import SWP.S03GroupWords.PositiveMerge
import SWP.S05SimpleGroups.Naming

/-! # One positive inverse program for a family of inputs -/

namespace SWP.Inverse
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.WordMerge (Candidate Succeeds Coefficients ShortCoefficients arity merged)
open SWP.Gate (Bound Modelled)
open SWP.Support (Action)
open SWP.Pure (Alternating)
open SWP.Affine (gp gp_add gp_one)
variable {n m d b a k r h l t u v Q j s p : Nat} {G : FinGroup n} {F : FinGroup m}
  {S : Fin a → Fin n} {ord : Fin b → Nat} {M : ∀ i, FinGroup (ord i)} {A : Action G d}
  {C : Coefficients a} {P R : Candidate a}
set_option exponentiation.threshold 1000

abbrev Inputs (a : Nat) := ∀ n, FinGroup n → (Fin a → Fin n) → Prop

def Common (X : Inputs a) (u : Nat) :=
  ∃ P : Candidate a, (∀ i, (P i).length = u) ∧
    ∀ n (G : FinGroup n) S, X n G S → ∀ i, evalPositive G S (P i) = G.inv (S i)

def Good (X : Inputs a) (C : Coefficients a) :=
  ∀ n (G : FinGroup n) S, X n G S → WordMerge.Mixed G S C

def SomeHit (G : FinGroup n) (S : Fin a → Fin n) (xs : List (Candidate a)) :=
  ∃ P ∈ xs, Succeeds G S P

def Short (P : Candidate a) (u : Nat) := ∀ i, (P i).length+1 ≤ u
def factor (m s : Nat) := 2*m^2*(s+1)+1

theorem Short.weaken (h : Short P (u+1)) : ∀ i, (P i).length ≤ u :=
  fun i => Nat.le_of_succ_le_succ (h i)

theorem merge_bound (short : ShortCoefficients C s) (hp : Short P u) (hr : Short R u)
    (pos : 0 < u) : Short (merged C C P R) (factor (arity C) s*u) := by
  cases u with
  | zero => exact (Nat.not_lt_zero _ pos).elim
  | succ u =>
    intro i
    rw [factor,Nat.succ_mul]
    exact Nat.add_le_add (WordMerge.merge_length C C P R rfl short short hp.weaken hr.weaken i) pos

def length (C : Coefficients a) (P R : Candidate a) :=
  let f := fun _ : Fin a => 1
  arity C*(WordMerge.coefficientWeight f C P + WordMerge.coefficientWeight f C R) + ((arity C)^2-1)

theorem exact_weight (C : Coefficients a) (P R : Candidate a) (i) :
    (merged C C P R i).length = length C P R := by
  rw [← WordMerge.weight_one,WordMerge.merged,WordMerge.merge_weight_nat _ C C P R _ rfl,
      WordMerge.weight_one]
  change _ + _*1 = _
  rw [Nat.mul_one]
  rfl

theorem success (h : Succeeds G S P) (i) : evalPositive G S (P i) = G.inv (S i) := by
  have e := congrArg (G.mul (G.inv (S i))) (h i)
  rwa [← G.mul_assoc,G.inv_mul,G.one_mul,G.mul_one] at e

section
variable {X : Inputs a} {xs : List (Candidate a)}

/-! ## Balanced merging, including empty sublists and a final uniform merge -/

theorem tree (good : Good X C) (short : ShortCoefficients C s)
    (fit : xs.length ≤ 2^t) (small : ∀ P ∈ xs, Short P (u+1)) :
    ∃ P, Short P (factor (arity C) s ^ t * (u+1)) ∧
      ∀ n (G : FinGroup n) S, X n G S → SomeHit G S xs → Succeeds G S P := by
  induction t generalizing xs with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    cases xs with
    | nil =>
      refine ⟨fun _ => [],fun _ => Nat.succ_le_succ (Nat.zero_le _),?_⟩
      rintro _ _ _ _ ⟨_,bad,_⟩
      exact (List.not_mem_nil bad).elim
    | cons p ys =>
      cases ys with
      | nil =>
        refine ⟨p,small _ (.head _),?_⟩
        rintro _ _ _ _ ⟨q,hq,hit⟩
        cases hq with
        | head => exact hit
        | tail _ bad => exact (List.not_mem_nil bad).elim
      | cons q qs =>
        exact (Nat.not_le_of_lt (Nat.succ_lt_succ (Nat.succ_pos _)) fit).elim
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_two] at fit
    obtain ⟨ys,zs,rfl,ly,lz⟩ := Signature.halve xs fit
    obtain ⟨P,hp,left⟩ := ih ly (fun x h => small x (mem_append_left h))
    obtain ⟨R,hr,right⟩ := ih lz (fun x h => small x (mem_append_right ys h))
    rw [Nat.pow_succ,Nat.mul_comm (_^t),Nat.mul_assoc]
    refine ⟨_,merge_bound short hp hr (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _))
      (Nat.succ_pos _)),?_⟩
    rintro n G S h ⟨p,mem,ok⟩
    apply WordMerge.merge_succeeds G S C C P R (good n G S h) (good n G S h)
    rcases List.mem_append.mp mem with l|r
    · exact .inl (left _ _ _ h ⟨p,l,ok⟩)
    · exact .inr (right _ _ _ h ⟨p,r,ok⟩)

theorem finish (good : Good X C) (short : ShortCoefficients C s)
    (fit : xs.length ≤ 2^t) (small : ∀ P ∈ xs, Short P (u+1))
    (hit : ∀ n (G : FinGroup n) S, X n G S → SomeHit G S xs) :
    ∃ v, v+1 ≤ factor (arity C) s ^ (t+1) * (u+1) ∧ Common X v := by
  obtain ⟨P,hp,on⟩ := tree good short fit small
  have pos : 0 < factor (arity C) s ^ t * (u+1) :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)
  rw [Nat.pow_succ,Nat.mul_comm (_^t),Nat.mul_assoc]
  by_cases live : 0 < a
  · have size := merge_bound short hp hp pos ⟨0,live⟩
    rw [exact_weight] at size
    refine ⟨_,size,_,exact_weight C P P,?_⟩
    intro n G S h
    exact success (WordMerge.merge_succeeds G S C C P P (good n G S h) (good n G S h)
      (.inl (on n G S h (hit n G S h))))
  · have no (i : Fin a) : False := live (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    exact ⟨0,Nat.mul_pos (Nat.succ_pos _) pos,fun _ => [],fun _ => rfl,
      fun _ _ _ _ i => (no i).elim⟩

/-! ## A logarithmic-square bound for any polynomial candidate family -/

def step (m s : Nat) := 1+m*2+(s+0+1)+0+1
def total (m s p u : Nat) := step m s * (p+1) + (u+0+1)

theorem step_bound (big : 2 ≤ Q) (arity' : Bound Q m (arity C)) (size : Bound Q s l) :
    Bound Q (step m s) (factor (arity C) l) := by
  have one : Bound Q 0 1 := .num big (by decide)
  have two : Bound Q 1 2 := .num big (by decide)
  exact (((two.prod (arity'.exp 2)).prod (size.plus one big)).plus one big)

theorem logs (bits : Q ≤ 2^k) (live : 1 ≤ k) (large : 2 ≤ Q)
    (cost : Bound Q m l) (start : Bound Q j u) (p) :
    l^(k*p+1)*(u+1) ≤ 2^((m*(p+1)+(j+0+1))*(k*k)) := by
  have one : Bound Q 0 1 := .num large (by decide)
  have price := (cost.exp (k*p+1)).prod (start.plus one large)
  have rounds : k*p+1 ≤ (p+1)*k := by
    rw [Nat.succ_mul,Nat.mul_comm p]
    exact Nat.add_le_add_left live _
  have le : m*(k*p+1)+(j+0+1) ≤ (m*(p+1)+(j+0+1))*k := by
    rw [Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ rounds) (Nat.le_mul_of_pos_right _ live)
  have bound := Nat.le_trans price.le (Nat.pow_le_pow_left bits _)
  rw [← Nat.pow_mul,Nat.mul_comm k (m*(_+1)+_)] at bound
  rw [← Nat.mul_assoc]
  exact Nat.le_trans bound (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ le))

def Uniform (X : Inputs a) (c k : Nat) :=
  ∃ v, v+1 ≤ 2^(c*(k*k)) ∧ Common X v

theorem uniform (big : 2 ≤ Q) (bits : Q ≤ 2^k)
    (good : Good X C) (short : ShortCoefficients C l)
    (arity' : Bound Q m (arity C)) (size : Bound Q s l) (start : Bound Q j u)
    (count : Bound Q p xs.length) (small : ∀ P ∈ xs, Short P (u+1))
    (hit : ∀ n (G : FinGroup n) S, X n G S → SomeHit G S xs) :
    Uniform X (total m s p j) k := by
  have pos : 1 ≤ k := by
    cases k with
    | zero => exact False.elim (Nat.not_le_of_lt (show 2^0 < 2 by decide) (Nat.le_trans big bits))
    | succ _ => exact Nat.succ_pos _
  have fit := Nat.le_trans count.le (Nat.pow_le_pow_left bits p)
  rw [← Nat.pow_mul] at fit
  obtain ⟨v,len,ok⟩ := finish good short fit small hit
  exact ⟨v,Nat.le_trans len (logs bits pos big (step_bound big arity' size) start p),ok⟩

end

/-! ## One candidate per possible group order -/

theorem copies_eval (G : FinGroup n) (S : Fin a → Fin n) (w : PositiveWord a) (k) :
    evalPositive G S (WordMerge.copies w k) = gp G (evalPositive G S w) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [WordMerge.copies,word_eval_append,ih,gp]

def repeatAt (a : Nat) (j : Fin Q) : Candidate a := fun i => WordMerge.copies [i] j.val

def orderList (a Q : Nat) := (Catalog.points Q).map (repeatAt a)

theorem order_count (a Q : Nat) : Bound Q 1 (orderList a Q).length := by
  rw [orderList,List.length_map,catalog_points_length]
  exact Naming.unit_bound _

theorem order_small (P : Candidate a) (h : P ∈ orderList a Q) : Short P (Q+1) := by
  obtain ⟨j,_,rfl⟩ := Sweep.mem_map_cases h
  intro i
  rw [repeatAt,WordMerge.copies_length,List.length_singleton,Nat.mul_one]
  exact Nat.succ_le_succ (Nat.le_of_lt j.isLt)

theorem order_hit (G : FinGroup n) (S : Fin a → Fin n) (bound : n ≤ Q) :
    SomeHit G S (orderList a Q) := by
  cases n with
  | zero => exact G.one.elim0
  | succ n =>
    let j : Fin Q := ⟨n,bound⟩
    refine ⟨_,Sweep.mem_map_of (Catalog.point j) (repeatAt a),?_⟩
    intro i
    rw [repeatAt,copies_eval,evalPositive,evalPositive,G.mul_one]
    have e := Mixed.period G (S i)
    calc
      _ = gp G (S i) (1+n) := by rw [gp_add,gp_one]
      _ = _ := by rw [Nat.add_comm 1 n]; exact e

/-! ## Cyclic rotation about a designated letter -/

theorem split_at {i : Fin a} {w : PositiveWord a} (mem : i ∈ w) :
    ∃ p q : PositiveWord a, w = p ++ (i::q) := by
  induction mem with
  | head xs => exact ⟨[],xs,rfl⟩
  | tail x _ ih =>
    obtain ⟨p,q,rfl⟩ := ih
    exact ⟨x::p,q,rfl⟩

theorem flip {x y : Fin n} (h : G.mul x y = G.one) : G.mul y x = G.one := by
  have e := congrArg (G.mul (G.inv x)) h
  rw [← G.mul_assoc,G.inv_mul,G.one_mul,G.mul_one] at e
  rw [e,G.inv_mul]

theorem rotate {p q v : PositiveWord a} {i : Fin a}
    (ok : evalPositive G S (p ++ (i::q) ++ v) = G.one) :
    G.mul (S i) (evalPositive G S (q ++ v ++ p)) = G.one := by
  rw [word_eval_append,word_eval_append,G.mul_assoc] at ok
  have e := flip ok
  change G.mul (G.mul (G.mul (S i) (evalPositive G S q)) _) _ = _ at e
  rw [G.mul_assoc,G.mul_assoc] at e
  rw [word_eval_append,word_eval_append,G.mul_assoc]
  exact e

theorem rotation_length {p q v : PositiveWord a} (i : Fin a) :
    (q ++ v ++ p).length+1 = (p ++ (i::q) ++ v).length := by
  rw [List.length_append,List.length_append,
    List.length_append,List.length_append,List.length_cons,
    Nat.add_comm _ p.length,← Nat.add_assoc,Nat.add_right_comm _ v.length,
    Nat.add_assoc p.length]

set_option genInjectivity false in
structure Cuts (a : Nat) where
  left : Fin a → PositiveWord a
  right : Fin a → PositiveWord a
  eq : ∀ i, Catalog.points a = left i ++ (i::right i)

theorem cuts (a : Nat) : Nonempty (Cuts a) := by
  have ex (i : Fin a) : ∃ x : PositiveWord a × PositiveWord a,
      Catalog.points a = x.1 ++ (i::x.2) := by
    obtain ⟨p,q,h⟩ := split_at (Catalog.point i)
    exact ⟨(p,q),h⟩
  obtain ⟨f,h⟩ := CosetWords.finite_selection _ ex
  exact ⟨⟨fun i => (f i).1,fun i => (f i).2,h⟩⟩

def Cuts.row (L : Cuts a) (v : PositiveWord a) : Candidate a :=
  fun i => L.right i ++ v ++ L.left i

theorem Cuts.hit (L : Cuts a) {v : PositiveWord a}
    (ok : evalPositive G S (Catalog.points a ++ v) = G.one) :
    Succeeds G S (L.row v) := by
  intro i
  rw [L.eq i] at ok
  exact rotate ok

theorem Cuts.size (L : Cuts a) (v : PositiveWord a) (i) :
    (L.row v i).length+1 = a+v.length := by
  rw [Cuts.row,rotation_length i,← L.eq,List.length_append,catalog_points_length]

section
open SWP.PowerHit (exponent Hit)

/-! ## Turning a successful sampled power into inverses for the whole list -/

def Cuts.power (L : Cuts a) (w : PositiveWord a) (j : Fin (Q+1)) :=
  L.row (w ++ WordMerge.copies (Catalog.points a ++ w) (6*j.val))

theorem Cuts.power_hit (L : Cuts a) {w : PositiveWord a} {j : Fin (Q+1)}
    (h : Hit G (exponent j) (G.mul (evalPositive G S (Catalog.points a)) (evalPositive G S w))) :
    Succeeds G S (L.power w j) := by
  apply L.hit
  rw [word_eval_append,word_eval_append,copies_eval,word_eval_append,← G.mul_assoc]
  unfold Hit exponent at h
  rw [Nat.add_comm _ 1,gp_add,gp_one] at h
  exact h

def candidateLength (a Q : Nat) := (6*Q+1)*(a+Gate.limit a Q)

theorem Cuts.power_short (L : Cuts a) {w : PositiveWord a} (len : w.length ≤ Gate.limit a Q)
    (j : Fin (Q+1)) : Short (L.power w j) (candidateLength a Q+1) := by
  intro i
  rw [Cuts.power,L.size,List.length_append,WordMerge.copies_length,
    List.length_append,catalog_points_length,← Nat.add_assoc,Nat.add_comm (a+w.length),
    ← Nat.succ_mul]
  exact Nat.le_trans (Nat.mul_le_mul (PowerHit.power_cost j) (Nat.add_le_add_left len _))
    (Nat.le_succ _)

theorem spell (cover : Error.Covers A S) (cs : List (Cycles.Three d)) :
    ∃ w, w.length ≤ cs.length ∧ ∀ i, A.act (evalWord G S w) i = Cycles.product cs i := by
  induction cs with
  | nil => exact ⟨[],Nat.le_refl _,A.one⟩
  | cons c cs ih =>
    obtain ⟨i,e⟩ := cover c
    obtain ⟨w,len,ok⟩ := ih
    refine ⟨Readout.letter i ++ w,?_,?_⟩
    · rw [List.length_append,Nat.add_comm]
      exact Nat.succ_le_succ len
    · intro j
      rw [CosetWords.eval_append,Readout.letter_eval,A.mul,ok,e]
      rfl

theorem diameter (cover : Error.Covers A S) (alt : Alternating A) (le : d ≤ Q) :
    SignedDiameterLe G S (4*Q) := by
  intro g
  obtain ⟨cs,len,eq⟩ := Cycles.width (alt.even g)
  obtain ⟨w,size,act⟩ := spell cover cs
  exact ⟨w,Nat.le_trans size (Nat.le_trans len (Nat.le_trans le (Nat.le_mul_of_pos_left Q
    (by decide : 0 < 4)))),alt.faithful _ _ (fun i => (act i).trans (eq i))⟩

end

/-! ## One list of candidates for every alternating input -/

def Natural (a Q : Nat) : Inputs a :=
  fun _ G S => ∃ d, ∃ A : Action G d, 10 ≤ d ∧ d ≤ Q ∧ Alternating A ∧ Error.Covers A S

def Order (a : Nat) (M : ∀ i, FinGroup (ord i)) : Inputs a :=
  fun _ G S => Modelled M G ∧ SimpleQuotients.NonabelianSimple G ∧ CosetWords.SignedGenerates G S

theorem sample (big : 10 ≤ Q) (a : Nat) :
    ∃ xs : List (Candidate a), xs.length = Gate.walks a Q * (Q+1) ∧
      (∀ P ∈ xs, Short P (candidateLength a Q+1)) ∧
      ∀ n (G : FinGroup n) S, Natural a Q n G S → SomeHit G S xs := by
  obtain ⟨F,_⟩ := Naming.five
  obtain ⟨M,model,all⟩ := Gate.degrees (Nat.le_trans (show 5 ≤ 10 by decide) big)
  have fam := Gate.natural_family (Mixed.gp_unit F 3) (Nat.lt_of_lt_of_le (by decide) big)
      (Nat.le_refl _) model
  obtain ⟨xs,len,short,hit⟩ := Gate.sample fam a
  obtain ⟨L⟩ := cuts a
  refine ⟨Gate.grid (L.power (Q:=Q)) xs,?_,?_,?_⟩
  · rw [Gate.grid_length,len]
  · intro P hp
    obtain ⟨w,hw,i,rfl⟩ := Gate.grid_mem.mp hp
    exact L.power_short (short w hw) i
  · rintro n G S ⟨d,A,low,le,alt,cover⟩
    have iso := all n G d A (Nat.le_trans (by decide) low) le alt
    obtain ⟨w,hw,j,yes⟩ := hit n G iso S (diameter cover alt le)
      (evalPositive G S (Catalog.points a))
    rw [Gate.power,ite_eq_left (Mixed.gp_unit F (PowerHit.exponent j))] at yes
    exact ⟨L.power w j,Gate.grid_mem.mpr ⟨w,hw,j,rfl⟩,L.power_hit yes⟩

def countExp (r : Nat) :=
  let b := 1+(1+1+(r+0+1))+1
  1+(6+1)+(b+0+1)+(1+0+1)

def lengthExp (r : Nat) :=
  let v := 2+(6+1)+(2+1)
  let d := 1+(r+0+1)+(1+1+0+1)+(v+v)
  (3+1+0+1)+(r+d+1)

theorem bounds (big : 2 ≤ Q) (list : a ≤ Q^r) :
    Bound Q (countExp r) (Gate.walks a Q*(Q+1)) ∧
    Bound Q (lengthExp r) (candidateLength a Q) := by
  have one : Bound Q 0 1 := .num big (by decide)
  have two : Bound Q 1 2 := .num big (by decide)
  have four : Bound Q 2 4 := .num big (by decide)
  have six : Bound Q 3 6 := .num big (by decide)
  have sixty : Bound Q 6 60 := .num big (by decide)
  have q := Naming.unit_bound Q
  have l : Bound Q r a := ⟨list⟩
  have b := q.plus ((q.prod q).prod (l.plus one big)) big
  have c := ((two.prod (sixty.prod q)).prod (b.plus one big)).prod (q.plus one big)
  have v := (four.prod (sixty.prod q)).prod (four.prod q)
  have lim := ((two.prod (l.plus one big)).prod ((q.prod q).plus one big)).prod (v.prod v)
  exact ⟨c, ((six.prod q).plus one big).prod (l.plus lim big)⟩

section
variable {α : Type}

/-! ## Fixed-length coefficient rows and mixed identities -/

def tab : (k : Nat) → (Fin k → α) → List α
  | 0, _ => []
  | k+1, c => c ⟨0,Nat.succ_pos _⟩ :: tab k (fun i => c i.succ)

theorem tab_length (c : Fin k → α) : (tab k c).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tab,List.length_cons,ih]

def addFirst (x : α) (c : Fin k → α) : Fin (k+1) → α
  | ⟨0,_⟩ => x
  | ⟨i+1,h⟩ => c ⟨i,Nat.lt_of_succ_lt_succ h⟩

theorem tab_exists (xs : List α) (h : xs.length = k) : ∃ f, tab k f = xs := by
  induction xs generalizing k with
  | nil =>
    subst k
    exact ⟨Fin.elim0,rfl⟩
  | cons x xs ih =>
    subst k
    obtain ⟨c,hc⟩ := ih rfl
    exact ⟨addFirst x c,congrArg (List.cons x) hc⟩

theorem tab_mem {c : Fin k → α} {y} (mem : y ∈ tab k c) : ∃ i, y = c i := by
  induction k with
  | zero => exact (List.not_mem_nil mem).elim
  | succ k ih =>
    rw [tab] at mem
    cases mem with
    | head => exact ⟨⟨0,Nat.succ_pos _⟩,rfl⟩
    | tail _ h =>
      obtain ⟨i,e⟩ := ih h
      exact ⟨i.succ,e⟩

theorem tab_all (c : Fin k → α) (i) : c i ∈ tab k c := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [tab]
    match i with
    | ⟨0,_⟩ => exact .head _
    | ⟨j+1,h⟩ => exact .tail _ (ih (fun i => c i.succ) ⟨j,Nat.lt_of_succ_lt_succ h⟩)

def Row (G : FinGroup n) (c : Fin k → Fin n) :=
  ∀ x, Mixed.applyCoeffs G x (tab k c) = G.one

theorem row (h : Mixed.Identity G k) : ∃ c : Fin k → Fin n, Row G c := by
  obtain ⟨cs,len,ok⟩ := h
  have all : (cs++[G.one]).length = k := by rw [List.length_append]; exact len
  obtain ⟨c,hc⟩ := tab_exists _ all
  exact ⟨c,fun x => by rw [hc,ok]⟩

def coeff (T : Fin (k+1) → SignedWord a) : Coefficients a :=
  (T ⟨0,Nat.succ_pos _⟩,tab k (fun i => T i.succ))

theorem coeff_arity (T : Fin (k+1) → SignedWord a) : arity (coeff T) = k+1 := by
  unfold arity coeff
  dsimp only
  rw [tab_length]

theorem coeff_short {T : Fin (k+1) → SignedWord a} (small : ∀ i, (T i).length ≤ s) :
    ShortCoefficients (coeff T) s := by
  intro y h
  obtain ⟨i,rfl⟩ := tab_mem (c:=T) h
  exact small i

end

end SWP.Inverse
