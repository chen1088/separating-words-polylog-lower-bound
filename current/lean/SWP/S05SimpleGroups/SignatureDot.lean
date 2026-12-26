import SWP.S02Identities.Requirements

/-! # Binary signatures and parity rows over the two-element field -/

namespace SWP.Signature
open SWP.Sampling
variable {n m d l r k b t a h p : Nat}

abbrev Vec (m : Nat) := Fin m → Bool
abbrev Matrix (m : Nat) := List (Vec m)

def plus (x y : Vec m) : Vec m := fun i => Bool.xor (x i) (y i)

def dot : (m : Nat) → Vec m → Vec m → Bool
  | 0, _, _ => false
  | m+1, a, x => Bool.xor (dot m (fun i => a i.castSucc) (fun i => x i.castSucc))
      (a (Fin.last m) && x (Fin.last m))

theorem dot_congr {a b x y : Vec m} (left : ∀ i, a i = b i) (right : ∀ i, x i = y i) :
    dot m a x = dot m b y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [dot,dot,left,right,ih (fun i => left i.castSucc) (fun i => right i.castSucc)]

theorem step (s t a x y : Bool) :
    Bool.xor (Bool.xor s t) (a && Bool.xor x y) =
      Bool.xor (Bool.xor s (a && x)) (Bool.xor t (a && y)) := by
  cases s <;> cases t <;> cases a <;> cases x <;> cases y <;> rfl

theorem linear (a x y : Vec m) :
    dot m a (plus x y) = Bool.xor (dot m a x) (dot m a y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [dot,dot,dot]
    have h := ih (fun i => a i.castSucc) (fun i => x i.castSucc) (fun i => y i.castSucc)
    unfold plus at *
    rw [h,step]

theorem dot_zero (a : Vec m) : dot m a (fun _ => false) = false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [dot,ih]
    cases a (Fin.last m) <;> rfl

def rows (m : Nat) := Catalog.vectors [false,true] m

theorem available (x : Vec m) : ∃ v ∈ rows m, ∀ i, v i = x i := by
  apply Catalog.vector _ x
  intro z
  cases z with
  | false => exact .head _
  | true => exact .tail _ (.head _)

theorem count (m) : (rows m).length = 2^m := catalog_vectors_length _ _

theorem snoc (v : Vec m) (b : Bool) (x : Vec (m+1)) :
    dot (m+1) (Catalog.snoc v b) x =
      Bool.xor (dot m v (fun i => x i.castSucc)) (b && x (Fin.last m)) := by
  rw [dot]
  have last : Catalog.snoc v b (Fin.last m) = b := by
    unfold Catalog.snoc; rw [dite_eq_right (show ¬ (Fin.last m).val < m from Nat.lt_irrefl m)]
  have earlier (i : Fin m) : Catalog.snoc v b i.castSucc = v i := by
    unfold Catalog.snoc; rw [dite_eq_left (show i.castSucc.val < m from i.isLt)]
    rfl
  rw [last,dot_congr earlier (fun i => rfl)]

/-! ## A single parity row separates exactly half the samples -/

def sep (x y : Vec m) (a : Vec m) := Bool.xor (dot m a x) (dot m a y)

def miss (x y a : Vec m) : Nat := match notBool (sep x y a) with
  | true => 1
  | false => 0

theorem fold (f : Vec (m+1) → Nat) :
    wsum f (rows (m+1)) =
      wsum (fun a => f (Catalog.snoc a false) + f (Catalog.snoc a true)) (rows m) := by
  unfold rows
  rw [Catalog.vectors]
  generalize Catalog.vectors [false,true] m = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [Catalog.expand,wsum_append,ih,wsum_cons]
    change _ + (_ + 0) + _ = _
    rw [Nat.add_zero]

theorem last_equal (x y : Vec (m+1)) (eq : x (Fin.last m) = y (Fin.last m)) (a : Vec m) :
    miss x y (Catalog.snoc a false) + miss x y (Catalog.snoc a true) =
      2 * miss (fun i => x i.castSucc) (fun i => y i.castSucc) a := by
  unfold miss sep
  rw [snoc,snoc,snoc,snoc,eq]
  cases y (Fin.last m) <;> cases dot m a (fun i => x i.castSucc) <;>
    cases dot m a (fun i => y i.castSucc) <;> rfl

theorem last_ne (x y : Vec (m+1)) (ne : x (Fin.last m) ≠ y (Fin.last m)) (a : Vec m) :
    miss x y (Catalog.snoc a false) + miss x y (Catalog.snoc a true) = 1 := by
  unfold miss sep
  rw [snoc,snoc,snoc,snoc]
  cases e : x (Fin.last m) <;> cases f : y (Fin.last m) <;> rw [e,f] at ne
  · exact (ne rfl).elim
  · cases dot m a (fun i => x i.castSucc) <;> cases dot m a (fun i => y i.castSucc) <;> rfl
  · cases dot m a (fun i => x i.castSucc) <;> cases dot m a (fun i => y i.castSucc) <;> rfl
  · exact (ne rfl).elim

theorem before {x y : Vec (m+1)} (ne : ¬∀ i, x i = y i)
    (eq : x (Fin.last m) = y (Fin.last m)) : ¬∀ i : Fin m, x i.castSucc = y i.castSucc := by
  intro h
  apply ne
  intro i
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with last|lt
  · rw [show i = Fin.last m from Fin.ext last]; exact eq
  · exact h ⟨i.val,lt⟩

theorem half (x y : Vec m) (ne : ¬∀ i, x i = y i) :
    2 * wsum (miss x y) (rows m) = 2^m := by
  induction m with
  | zero => exact (ne fun i => (Nat.not_lt_zero _ i.isLt).elim).elim
  | succ m ih =>
    rw [fold,Nat.pow_succ,Nat.mul_comm (2^m)]
    by_cases eq : x (Fin.last m) = y (Fin.last m)
    · rw [wsum_congr (fun a _ => last_equal x y eq a),wsum_mul_const_left]
      exact congrArg (fun j => 2*j) (ih _ _ (before ne eq))
    · rw [wsum_congr (fun a _ => last_ne x y eq a),wsum_const,Nat.one_mul,count]

section
variable {X : Type} {w : X → Nat} {support : List X} {reqs : List (X → Bool)}

/-! ## Two applications of a finite sampling bound -/

def Half (w : X → Nat) (support : List X) (reqs : List (X → Bool)) :=
  ∀ p, p ∈ reqs → 2 * failureWeight w support p ≤ wsum w support

/-- Clear the denominator in the union bound. This applies first to
pairs and then to the lists that need to be separated. -/
theorem union (half : Half w support reqs) (d : Nat) :
    2^d * masked (tupleWeight w) (anyFailReq reqs) (seqs support d) ≤
      reqs.length * (wsum w support)^d := by
  have h := Nat.mul_le_mul_left (2^d)
    (masked_union_le (tupleWeight w) reqs (seqs support d))
  rw [← wsum_mul_const_left] at h
  apply Nat.le_trans h
  rw [Nat.mul_comm,← wsum_const]
  apply wsum_le
  intro p hp
  rw [productFailureWeight,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (half p hp) d

theorem pick (half : Half w support reqs) (pos : 0 < wsum w support)
    (small : reqs.length < 2^d) :
    ∃ xs : List X, xs.length = d ∧ (∀ x, x ∈ xs → x ∈ support) ∧ Covers reqs xs := by
  have lt := Nat.lt_of_le_of_lt (union half d)
    (Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos pos))
  rw [← wsum_tupleWeight_seqs] at lt
  obtain ⟨xs,hx,e,_⟩ := exists_false_of_masked_lt_wsum _ _ _ (Nat.lt_of_mul_lt_mul_left lt)
  obtain ⟨len,mem⟩ := seqs_mem_inv hx
  exact ⟨xs,len,mem,exists_true_of_anyFailReq_false reqs xs e⟩

theorem small (half : Half w support reqs) (fit : 2*reqs.length ≤ 2^d) :
    2 * masked (tupleWeight w) (anyFailReq reqs) (seqs support d) ≤
      wsum (tupleWeight w) (seqs support d) := by
  have up := Nat.mul_le_mul_left 2 (union half d)
  rw [← Nat.mul_assoc 2 reqs.length] at up
  have up := up.trans (Nat.mul_le_mul_right _ fit)
  rw [← Nat.mul_assoc,Nat.mul_comm 2 (2^d),Nat.mul_assoc] at up
  rw [wsum_tupleWeight_seqs]
  exact Nat.le_of_mul_le_mul_left up (Nat.pow_pos (by decide))

end

/-! ## A matrix separates a fixed list with probability at least one half -/

theorem mask {X : Type} (w : X → Nat) (p : X → Bool) (x : X) :
    maskWeight w p x = (if p x then w x else 0) := by
  unfold maskWeight
  cases p x <;> rfl

def test (x y : Vec m) (a : Vec m) : Bool :=
  if ∀ i, x i = y i then true else sep x y a

theorem weight (m : Nat) : wsum (fun _ => 1) (rows m) = 2^m := by
  rw [wsum_const,Nat.one_mul,count]

theorem pair (x y : Vec m) :
    2 * failureWeight (fun _ => 1) (rows m) (test x y) ≤ wsum (fun _ => 1) (rows m) := by
  rw [weight]
  by_cases eq : ∀ i, x i = y i
  · have e : failureWeight (fun _ => 1) (rows m) (test x y) = 0 := by
      apply Eq.trans _ (wsum_zero (rows m))
      apply wsum_congr
      intro a _
      rw [mask]
      unfold test
      rw [ite_eq_left eq]
      rfl
    rw [e,Nat.mul_zero]; exact Nat.zero_le _
  · have e : failureWeight (fun _ => 1) (rows m) (test x y) = wsum (miss x y) (rows m) := by
      apply wsum_congr
      intro a _
      rw [mask]
      unfold test
      rw [ite_eq_right eq]
      unfold miss
      cases sep x y a <;> rfl
    rw [e,half x y eq]

def tests (v : Fin p → Vec m) :=
  (allPairs (Catalog.points p)).map fun z => test (v z.1) (v z.2)

theorem halves (v : Fin p → Vec m) : Half (fun _ => 1) (rows m) (tests v) := by
  intro req h
  obtain ⟨z,_,rfl⟩ := Sweep.mem_map_cases h
  exact pair _ _

def good (v : Fin p → Vec m) (A : Matrix m) := notBool (anyFailReq (tests v) A)

theorem list_bound (v : Fin p → Vec m) (fit : 2*(p*p) ≤ 2^d) :
    2 * failureWeight (tupleWeight (fun _ => 1)) (seqs (rows m) d) (good v) ≤
      wsum (tupleWeight (fun _ => 1)) (seqs (rows m) d) := by
  have len : (tests v).length = p*p := by
    unfold tests; rw [List.length_map,allPairs_length,catalog_points_length]
  have e : failureWeight (tupleWeight (fun _ => 1)) (seqs (rows m) d) (good v) =
      masked (tupleWeight (fun _ => 1)) (anyFailReq (tests v)) (seqs (rows m) d) := by
    apply wsum_congr
    intro A _
    rw [mask,mask]
    unfold good
    cases anyFailReq (tests v) A <;> rfl
  rw [e]
  exact small (halves v) (by rw [len]; exact fit)

/-! ## Pad arbitrary short lists and transfer pointwise separation -/

def Separates (A : Matrix m) (v : Fin p → Vec m) :=
  ∀ i j, (∀ a, a ∈ A → dot m a (v i) = dot m a (v j)) → ∀ s, v i s = v j s

theorem good_sep {v : Fin p → Vec m} {A : Matrix m} (ok : good v A = true) :
    Separates A v := by
  have h : anyFailReq (tests v) A = false := by
    unfold good at ok
    cases e : anyFailReq (tests v) A
    · rfl
    · rw [e] at ok; cases ok
  intro i j same
  have mem := (mem_allPairs (Catalog.points p) (i,j)).mpr ⟨Catalog.point i,Catalog.point j⟩
  have req : test (v i) (v j) ∈ tests v :=
    Sweep.mem_map_of mem (fun z => test (v z.1) (v z.2))
  obtain ⟨a,ha,e⟩ := exists_true_of_anyFailReq_false _ _ h _ req
  by_cases eq : ∀ s, v i s = v j s
  · exact eq
  · unfold test sep at e
    rw [ite_eq_right eq,same _ ha] at e
    cases h : dot m a (v j) <;> rw [h] at e <;> cases e

def samples (m p : Nat) := Catalog.vectors (rows m) p

theorem represent (v : Fin p → Vec m) : ∃ u ∈ samples m p, ∀ i j, u i j = v i j := by
  induction p with
  | zero => exact ⟨_,.head _,fun i => (Nat.not_lt_zero _ i.isLt).elim⟩
  | succ p ih =>
    obtain ⟨u,mem,e⟩ := ih (fun i => v i.castSucc)
    obtain ⟨x,hx,ex⟩ := available (v (Fin.last p))
    refine ⟨Catalog.snoc u x,?_,?_⟩
    · unfold samples
      rw [Catalog.vectors]
      apply Catalog.member mem
      exact Catalog.member (f:=fun y => [Catalog.snoc u y]) hx (.head _)
    intro i j
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with last|lt
    · rw [show i = Fin.last p from Fin.ext last]
      unfold Catalog.snoc
      rw [dite_eq_right (show ¬ (Fin.last p).val < p from Nat.lt_irrefl p)]
      exact ex j
    · unfold Catalog.snoc
      rw [dite_eq_left lt]
      exact e ⟨i.val,lt⟩ j

theorem extend (v : Fin l → Vec m) (le : l ≤ p) :
    ∃ u ∈ samples m p, ∀ A, Separates A u → Separates A v := by
  let f : Fin l → Fin p := fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩
  let z : Fin p → Vec m :=
    fun i => if h : i.val < l then v ⟨i.val,h⟩ else fun _ => false
  obtain ⟨u,mem,hu⟩ := represent z
  have e (i j) : u (f i) j = v i j := by
    rw [hu]
    unfold z
    rw [dite_eq_left (show (f i).val < l from i.isLt)]
  refine ⟨u,mem,?_⟩
  intro A ok i j same s
  have law (a : Vec m) (i) : dot m a (u (f i)) = dot m a (v i) :=
    dot_congr (fun _ => rfl) (e i)
  exact (e i s).symm.trans ((ok (f i) (f j)
    (fun a ha => by rw [law,law,same a ha]) s).trans (e j s))

/-! ## One finite family for every short list of binary signatures -/

structure Family (p d : Nat) (L : List (Matrix m)) : Prop where
  size : L.length = m*p+1
  rows : ∀ A, A ∈ L → A.length = d
  separates : ∀ {l}, l ≤ p → ∀ v : Fin l → Vec m, ∃ A ∈ L, Separates A v

/-- Enumerate full lists only, then pad the shorter ones. No extra
blank symbol is needed, so m·p+1 matrices suffice. -/
theorem family (m : Nat) (fit : 2*(p*p) ≤ 2^d) :
    ∃ L : List (Matrix m), Family p d L := by
  let reqs := (samples m p).map good
  have len : reqs.length = 2^(m*p) := by
    unfold reqs samples
    rw [List.length_map,catalog_vectors_length,count,← Nat.pow_mul]
  have bound : reqs.length < 2^(m*p+1) := by
    rw [len,Nat.pow_succ]
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by decide)))
  let support := seqs (rows m) d
  let w : Matrix m → Nat := tupleWeight (fun _ => 1)
  have ok : Half w support reqs := by
    intro f hf
    obtain ⟨v,_,rfl⟩ := Sweep.mem_map_cases hf
    exact list_bound v fit
  have pos : 0 < wsum w support := by
    unfold w support
    rw [wsum_tupleWeight_seqs,weight]
    exact Nat.pow_pos (Nat.pow_pos (by decide))
  obtain ⟨L,sz,mem,hit⟩ := pick ok pos bound
  refine ⟨L,sz,fun A hA => (seqs_mem_inv (mem A hA)).1,?_⟩
  intro l le v
  obtain ⟨u,hu,works⟩ := extend v le
  obtain ⟨A,hA,h⟩ := hit _ (Sweep.mem_map_of hu good)
  exact ⟨A,hA,works A (good_sep h)⟩

/-! ## Balanced gates for each parity output -/

/- A parity circuit of depth at most h with constants and input
gates at depth zero. The matrix entries are fixed before the input. -/
set_option genInjectivity false in
inductive Circuit (m : Nat) : Nat → Type where
  | zero {h : Nat} : Circuit m h
  | bit {h : Nat} (i : Fin m) : Circuit m h
  | gate {h : Nat} (s t : Circuit m h) : Circuit m (h+1)

def Circuit.eval {h : Nat} : Circuit m h → Vec m → Bool
  | .zero, _ => false
  | .bit i, x => x i
  | .gate s t, x => Bool.xor (s.eval x) (t.eval x)

def sum : List (Option (Fin m)) → Vec m → Bool
  | [], _ => false
  | none::xs, x => sum xs x
  | some i::xs, x => Bool.xor (x i) (sum xs x)

theorem assoc (x y z : Bool) :
    Bool.xor x (Bool.xor y z) = Bool.xor (Bool.xor x y) z := by
  cases x <;> cases y <;> cases z <;> rfl

theorem sum_append (xs ys : List (Option (Fin m))) (x : Vec m) :
    sum (xs ++ ys) x = Bool.xor (sum xs x) (sum ys x) := by
  induction xs with
  | nil => change sum ys x = Bool.xor false (sum ys x); cases sum ys x <;> rfl
  | cons a xs ih =>
    cases a with
    | none => exact ih
    | some i =>
      change Bool.xor (x i) (sum (xs ++ ys) x) = Bool.xor (Bool.xor _ _) _
      rw [ih,assoc]

theorem halve {X : Type} (xs : List X) (fit : xs.length ≤ a+b) :
    ∃ ys zs, xs = ys ++ zs ∧ ys.length ≤ a ∧ zs.length ≤ b := by
  induction a generalizing xs with
  | zero =>
    rw [Nat.zero_add] at fit
    exact ⟨[],xs,rfl,Nat.le_refl _,fit⟩
  | succ a ih =>
    cases xs with
    | nil => exact ⟨[],[],rfl,Nat.zero_le _,Nat.zero_le _⟩
    | cons y xs =>
      rw [Nat.succ_add] at fit
      obtain ⟨l,r,e,le,ri⟩ := ih xs (Nat.le_of_succ_le_succ fit)
      exact ⟨y::l,r,by rw [e]; rfl,Nat.succ_le_succ le,ri⟩

theorem balance (xs : List (Option (Fin m))) (fit : xs.length ≤ 2^h) :
    ∃ c : Circuit m h, ∀ x, c.eval x = sum xs x := by
  induction h generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨.zero,fun _ => rfl⟩
    | cons i xs =>
      cases xs with
      | cons _ _ => exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ fit)).elim
      | nil =>
        cases i with
        | none => exact ⟨.zero,fun _ => rfl⟩
        | some i =>
          refine ⟨.bit i,?_⟩
          intro x
          change x i = Bool.xor (x i) false
          cases x i <;> rfl
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_comm,Nat.two_mul] at fit
    obtain ⟨ys,zs,rfl,le,ri⟩ := halve xs fit
    obtain ⟨s,es⟩ := ih ys le
    obtain ⟨t,et⟩ := ih zs ri
    exact ⟨.gate s t,fun x => by rw [Circuit.eval,es,et,sum_append]⟩

/-! ## Implement the selected linear maps row by row -/

def terms : (n : Nat) → (Fin n → Fin m) → Vec n → List (Option (Fin m))
  | 0, _, _ => []
  | n+1, f, a => (if a (Fin.last n) then some (f (Fin.last n)) else none) ::
      terms n (fun i => f i.castSucc) (fun i => a i.castSucc)

theorem terms_count (f : Fin n → Fin m) (a : Vec n) : (terms n f a).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [terms,List.length_cons,ih]

theorem terms_eval (f : Fin n → Fin m) (a : Vec n) (x : Vec m) :
    sum (terms n f a) x = dot n a (fun i => x (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let z := dot n (fun i => a i.castSucc) (fun i => x (f i.castSucc))
    rw [terms,dot]
    cases a (Fin.last n) with
    | false =>
      rw [ite_eq_right (by decide : ¬ false = true),sum,ih]
      change z = Bool.xor z (false && x (f (Fin.last n)))
      cases z <;> rfl
    | true =>
      rw [ite_eq_left rfl,sum,ih]
      change Bool.xor (x (f (Fin.last n))) z = Bool.xor z (true && x (f (Fin.last n)))
      cases z <;> cases x (f (Fin.last n)) <;> rfl

theorem implement (a : Vec m) (fit : m ≤ 2^h) :
    ∃ c : Circuit m h, ∀ x, c.eval x = dot m a x := by
  obtain ⟨c,ok⟩ := balance (terms m id a) (by rw [terms_count]; exact fit)
  exact ⟨c,fun x => (ok x).trans (terms_eval id a x)⟩

def realizes (A : Matrix m) (h : Nat) :=
  ∀ a, a ∈ A → (∀ x y, dot m a (plus x y) = Bool.xor (dot m a x) (dot m a y)) ∧
    dot m a (fun _ => false) = false ∧ ∃ c : Circuit m h, ∀ x, c.eval x = dot m a x

theorem realized (A : Matrix m) (fit : m ≤ 2^h) : realizes A h :=
  fun a _ => ⟨linear a,dot_zero a,implement a fit⟩

/-! ## Polynomial family size and logarithmic output and gate depth -/

theorem ceil (pos : 0 < k) (le : k ≤ 2^t) : ∃ d, d ≤ t ∧ k ≤ 2^d ∧ 2^d < 2*k := by
  induction t with
  | zero =>
    have gt := Nat.mul_le_mul_left 2 pos
    exact ⟨0,Nat.le_refl _,le,Nat.lt_of_lt_of_le (by decide : 2^0 < 2*1) gt⟩
  | succ t ih =>
    rcases Nat.lt_or_ge (2^t) k with lo|hi
    · refine ⟨t+1,Nat.le_refl _,le,?_⟩
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_lt_mul_of_pos_left lo (by decide)
    · obtain ⟨d,h,up,low⟩ := ih hi
      exact ⟨d,Nat.le_succ_of_le h,up,low⟩

theorem dimension (pos : 0 < k) (le : k ≤ 2^t) :
    ∃ d, d ≤ 6+4*t ∧ 40*k^4 ≤ 2^d ∧ 2^d < 80*k^4 := by
  have up := Nat.mul_le_mul (by decide : 40 ≤ 2^6) (Nat.pow_le_pow_left le 4)
  rw [← Nat.pow_mul,Nat.mul_comm t 4,← Nat.pow_add] at up
  obtain ⟨d,h,fit,small⟩ := ceil (Nat.mul_pos (by decide) (Nat.pow_pos pos)) up
  rw [← Nat.mul_assoc] at small
  exact ⟨d,h,fit,small⟩

theorem pair_bound (k : Nat) : 2*((2*k^2)*(2*k^2)) ≤ 40*k^4 := by
  have eq : (2*k^2)*(2*k^2) = (2*2)*(k^2*k^2) := by
    rw [Nat.mul_assoc 2 (k^2),← Nat.mul_assoc (k^2),Nat.mul_comm (k^2) 2,
      Nat.mul_assoc,← Nat.mul_assoc 2 2]
  rw [eq,← Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

theorem polynomial (big : 2 ≤ k) (size : m ≤ k^b) :
    m*(2*k^2)+1 ≤ k^(b+4) := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  have up := Nat.mul_le_mul size (Nat.mul_le_mul_right (k^2) big)
  rw [Nat.mul_comm k (k^2),← Nat.pow_succ,← Nat.pow_add] at up
  have h := Nat.add_le_add up (show 1 ≤ k^(b+3) from Nat.pow_pos pos)
  rw [← Nat.two_mul] at h
  have step := Nat.le_trans h (Nat.mul_le_mul_right _ big)
  rw [Nat.mul_comm k,← Nat.pow_succ] at step
  exact step

end SWP.Signature
