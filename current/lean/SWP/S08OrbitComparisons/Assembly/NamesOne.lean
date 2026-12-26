import SWP.S08OrbitComparisons.Branches.Erase

/-! # Formal cycle letters before the functions or the default are known -/

namespace SWP.Names
open SWP.PositiveWalk SWP.Counting
open SWP.Affine (gp gp_mul)
open SWP.Mixed (applyCoeffs)
open SWP.WordMerge (DegreeZero signCount)
open SWP.CosetWords (inverse eval_inverse eval_append inverse_length)
variable {a b c d e f h k l m n p q r s t u C K L M Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {Y : Fin a → Fin m} {i j : Fin p} {w z : SignedWord b} {x y g : Fin m}

abbrev Vec (m p : Nat) := Fin p → Fin m

set_option genInjectivity false in
structure Code (m p b : Nat) where
  row : Fin b → Vec m p
  tag : Vec m p → Fin b
  read : ∀ Q i, row (tag Q) i = Q i

theorem label (T : FinGroup m) (p) : ∃ b, Nonempty (Code m p b) := by
  obtain ⟨b,V,h⟩ := Readings.finite_list (Catalog.vectors (Catalog.points m) p)
  have all (Q : Vec m p) : ∃ i, ∀ j, V i j = Q j := by
    obtain ⟨u,a,eq⟩ := Catalog.vector (fun j => Catalog.point j) Q
    obtain ⟨i,b⟩ := h u a
    exact ⟨i,fun j => by rw [b,eq]⟩
  obtain ⟨o,_⟩ := all (fun _ => T.one)
  let same (Q : Vec m p) (i) := ∀ j, V i j = Q j
  let _ : ∀ Q, DecidablePred (same Q) := fun Q i => Prepare.all_dec (fun j => V i j = Q j)
  let tag := fun Q => Prepare.scan (fun i => decide (same Q i)) o (Catalog.points b)
  refine ⟨b,⟨⟨V,tag,?_⟩⟩⟩
  intro Q
  obtain ⟨i,e⟩ := all Q
  exact Prepare.scanned (same Q) o e (Catalog.point i)

set_option genInjectivity false in
structure Cycle (p : Nat) where
  next : Fin p → Fin p
  prev : Fin p → Fin p
  forward : ∀ i, next (prev i) = i
  back : ∀ i, prev (next i) = i
  moves : ∀ i, next i ≠ i

theorem Cycle.apart (c : Cycle p) (i) : c.prev i ≠ i := by
  intro h
  exact c.moves i ((congrArg c.next h).symm.trans (c.forward _))

theorem Cycle.other (c : Cycle p) (i j) (h : j ≠ c.prev i) : c.next j ≠ i :=
  fun e => h ((c.back j).symm.trans (congrArg _ e))

set_option genInjectivity false in
structure Model (T : FinGroup m) (p : Nat) where
  base : Vec m p
  later : Fin p → Fin m → Fin m
  off : ∀ i, later i T.one = T.one

def block (X : Model T p) (c : Cycle p) (i : Fin p) (Q : Vec m p) :=
  T.mul (T.mul (Q i) (X.later i (Q (c.next i)))) (X.base i)

def letters (X : Model T p) (c : Cycle p) (D : Code m p b) (i : Fin p) (t : Fin b) :=
  block X c i (D.row t)

def unit (T : FinGroup m) (D : Code m p b) := D.tag (fun _ => T.one)

theorem tagged (X : Model T p) (c : Cycle p) (D : Code m p b) (i Q) :
    letters X c D i (D.tag Q) = block X c i Q := by
  unfold letters block
  rw [D.read,D.read]

theorem unmarked (X : Model T p) (c : Cycle p) (D : Code m p b) (i) :
    letters X c D i (unit T D) = X.base i := by
  rw [unit,tagged,block,X.off,T.one_mul,T.one_mul]

section
variable {D : Code m p b} {σ : Cycle p} {X : Model T p} {F F' : Model T p → Vec m p}

/-! ## Equal positive and negative counts under products and inversion -/

theorem sign_append (w z : SignedWord b) (s) :
    signCount s (w++z) = signCount s w + signCount s z := by
  induction w with
  | nil => exact (Nat.zero_add _).symm
  | cons l w ih =>
    rw [List.cons_append,signCount,signCount,ih]
    by_cases e : l.2 = s
    · rw [ite_eq_left e,ite_eq_left e,Nat.add_right_comm]
    rw [ite_eq_right e,ite_eq_right e]

theorem zero_add (h : DegreeZero w) (u : DegreeZero z) : DegreeZero (w++z) := by
  unfold DegreeZero at *
  rw [sign_append,sign_append,h,u]

theorem reversed (w : SignedWord b) (s) :
    signCount s (inverse w) = signCount (!s) w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [inverse,sign_append,ih]
    obtain ⟨i,a⟩ := l
    cases a <;> cases s <;> rfl

theorem zero_inv (h : DegreeZero w) : DegreeZero (inverse w) := by
  unfold DegreeZero
  rw [reversed,reversed]
  exact Eq.symm h

def Name (T : FinGroup m) (σ : Cycle p) (D : Code m p b) (L : Nat)
    (F : Model T p → Vec m p) :=
  ∃ w : SignedWord b, w.length ≤ L ∧ DegreeZero w ∧
    ∀ X i, evalWord T (letters X σ D i) w = F X i

theorem Name.mono (h : Name T σ D L F) (le : L ≤ M) : Name T σ D M F := by
  obtain ⟨w,l,d,e⟩ := h
  exact ⟨w,Nat.le_trans l le,d,e⟩

theorem Name.change (h : Name T σ D L F) (eq : ∀ X i, F X i = F' X i) :
    Name T σ D L F' := by
  obtain ⟨w,l,d,e⟩ := h
  exact ⟨w,l,d,fun X i => (e X i).trans (eq X i)⟩

theorem Name.one (T : FinGroup m) (σ : Cycle p) (D : Code m p b) (l) :
    Name T σ D l (fun _ _ => T.one) := ⟨[],Nat.zero_le _,rfl,fun _ _ => rfl⟩

theorem Name.mul (h : Name T σ D L F) (q : Name T σ D M F') :
    Name T σ D (L+M) (fun X i => T.mul (F X i) (F' X i)) := by
  obtain ⟨w,l,d,e⟩ := h
  obtain ⟨z,k,g,a⟩ := q
  exact ⟨w++z,by rw [List.length_append]; exact Nat.add_le_add l k,
    zero_add d g,fun X i => by rw [eval_append,e,a]⟩

theorem Name.inv (h : Name T σ D L F) :
    Name T σ D L (fun X i => T.inv (F X i)) := by
  obtain ⟨w,l,d,e⟩ := h
  exact ⟨inverse w,by rw [inverse_length]; exact l,zero_inv d,fun X i => by rw [eval_inverse,e]⟩

end

section
variable {D : Code m p b} {σ : Cycle p} {X : Model T p} {F F' : Model T p → Vec m p}
open SWP.ReadingShift (singleton)

/-! ## A pair of block letters exposes one conjugate on the predecessor -/

def both (T : FinGroup m) (σ : Cycle p) (i : Fin p) (z α : Fin m) : Vec m p :=
  fun j => if j = i then z else singleton T (σ.prev i) α j

def pair (T : FinGroup m) (σ : Cycle p) (D : Code m p b) (i : Fin p) (z α : Fin m) : SignedWord b :=
  [(D.tag (both T σ i z α),true),(D.tag (singleton T (σ.prev i) α),false)]

theorem pair_degree (T : FinGroup m) (σ : Cycle p) (D : Code m p b) (i z α) :
    DegreeZero (pair T σ D i z α) := rfl

theorem common (T : FinGroup m) (x y a) :
    T.mul (T.mul x a) (T.inv (T.mul y a)) = T.mul x (T.inv y) := by
  rw [inv_mul_rev,T.mul_assoc,← T.mul_assoc a,T.mul_inv,T.one_mul]

theorem pair_value (X : Model T p) (σ : Cycle p) (D : Code m p b) (i j z α) :
    evalWord T (letters X σ D j) (pair T σ D i z α) =
      T.mul (T.mul (both T σ i z α j) (X.later j (both T σ i z α (σ.next j))))
        (T.inv (T.mul (singleton T (σ.prev i) α j)
          (X.later j (singleton T (σ.prev i) α (σ.next j))))) := by
  have e (S : Fin b → Fin m) (i j) :
      evalWord T S [(i,true),(j,false)] = T.mul (S i) (T.inv (S j)) := by
    change T.mul (S i) (T.mul (T.inv (S j)) T.one) = _
    rw [T.mul_one]
  rw [pair,e,tagged,tagged,block,block,common]

/-- This uses only that the successor differs from i. In particular its
    later response cancels even when the successor is the predecessor. -/
theorem here (X : Model T p) (σ : Cycle p) (D : Code m p b) (i z α) :
    evalWord T (letters X σ D i) (pair T σ D i z α) = z := by
  rw [pair_value,both,both,ite_eq_left rfl,ite_eq_right (σ.moves i),common]
  unfold ReadingShift.singleton
  rw [ite_eq_right (Ne.symm (σ.apart i)),inv_one,T.mul_one]

theorem before (X : Model T p) (σ : Cycle p) (D : Code m p b) (i z α) :
    evalWord T (letters X σ D (σ.prev i)) (pair T σ D i z α) =
      conjugate T α (X.later (σ.prev i) z) := by
  rw [pair_value,σ.forward,both,both,ite_eq_right (σ.apart i),ite_eq_left rfl]
  unfold ReadingShift.singleton
  rw [ite_eq_right (Ne.symm (σ.apart i)),ite_eq_left rfl,X.off,T.mul_one]
  rfl

theorem elsewhere (X : Model T p) (σ : Cycle p) (D : Code m p b) (i j z α)
    (h : j ≠ i) (q : j ≠ σ.prev i) :
    evalWord T (letters X σ D j) (pair T σ D i z α) = T.one := by
  rw [pair_value,both,both,ite_eq_right h,ite_eq_right (σ.other i j q),T.mul_inv]

/-! ## Multiplication in coefficient order with prefix conjugators -/

def series (T : FinGroup m) (σ : Cycle p) (D : Code m p b) (i : Fin p) (z : Fin m) :
    List (Fin m) → Fin m → SignedWord b
  | [],_ => []
  | c::cs,g => pair T σ D i z g ++ series T σ D i z cs (T.mul g c)

theorem length (T : FinGroup m) (σ : Cycle p) (D : Code m p b) (i z cs g) :
    (series T σ D i z cs g).length = cs.length*2 := by
  induction cs generalizing g with
  | nil => exact (Nat.zero_mul _).symm
  | cons c cs ih =>
    rw [series,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rfl

theorem degree (T : FinGroup m) (σ : Cycle p) (D : Code m p b) (i z cs g) :
    DegreeZero (series T σ D i z cs g) := by
  induction cs generalizing g with
  | nil => rfl
  | cons c cs ih => exact zero_add (pair_degree _ _ _ _ _ _) (ih _)

theorem keep (X : Model T p) (σ : Cycle p) (D : Code m p b) (i z cs g) :
    evalWord T (letters X σ D i) (series T σ D i z cs g) = gp T z cs.length := by
  induction cs generalizing g with
  | nil => rfl
  | cons c cs ih => rw [series,eval_append,here,ih,List.length_cons,Erase.front]

theorem skip (X : Model T p) (σ : Cycle p) (D : Code m p b) (i j z cs g)
    (h : j ≠ i) (q : j ≠ σ.prev i) :
    evalWord T (letters X σ D j) (series T σ D i z cs g) = T.one := by
  induction cs generalizing g with
  | nil => rfl
  | cons c cs ih => rw [series,eval_append,elsewhere _ _ _ _ _ _ _ h q,ih,T.one_mul]

theorem carry (T : FinGroup m) (q g c) :
    T.mul (conjugate T g q) (T.mul g c) = T.mul g (T.mul q c) := by
  unfold conjugate
  rw [T.mul_assoc _ (T.inv g),← T.mul_assoc (T.inv g),T.inv_mul,T.one_mul,T.mul_assoc]

theorem initial_coeff (T : FinGroup m) (g c cs) :
    T.mul g (applyCoeffs T T.one (c::cs)) = T.mul (T.mul g c) (applyCoeffs T T.one cs) := by
  rw [applyCoeffs,T.one_mul,T.mul_assoc]

theorem prior (X : Model T p) (σ : Cycle p) (D : Code m p b) (i z cs g) :
    T.mul (evalWord T (letters X σ D (σ.prev i)) (series T σ D i z cs g))
      (T.mul g (applyCoeffs T T.one cs)) =
      T.mul g (applyCoeffs T (X.later (σ.prev i) z) cs) := by
  induction cs generalizing g with
  | nil => exact T.one_mul _
  | cons c cs ih =>
    rw [series,eval_append,before,initial_coeff,T.mul_assoc,ih,← T.mul_assoc,carry,
      T.mul_assoc,applyCoeffs]

/-! ## Spelling one fixed singleton independently of the later responses -/

def Law (T : FinGroup m) (cs : List (Fin m)) :=
  ∀ x, applyCoeffs T x cs = T.one

theorem vanish {cs : List (Fin m)} (h : Law T cs) (X : Model T p)
    (σ : Cycle p) (D : Code m p b) (i z) :
    evalWord T (letters X σ D (σ.prev i)) (series T σ D i z cs T.one) = T.one := by
  have b := prior X σ D i z cs T.one
  rw [h,h,T.mul_one,T.mul_one] at b
  exact b

theorem isolated {cs : List (Fin m)} (h : Law T cs)
    (z) (ret : gp T z cs.length = z) (σ : Cycle p) (D : Code m p b) (i) :
    Name T σ D (cs.length*2) (fun _ => singleton T i z) := by
  refine ⟨_,Nat.le_of_eq (length T σ D i z cs T.one),degree _ _ _ _ _ _ _,?_⟩
  intro X j
  dsimp only [ReadingShift.singleton]
  by_cases e : j = i
  · rw [ite_eq_left e,e,keep,ret]
  rw [ite_eq_right e]
  by_cases b : j = σ.prev i
  · rw [b,vanish h]
  exact skip _ _ _ _ _ _ _ _ e b

theorem coefficients (data : Mixed.Data T Y C) :
    ∃ cs, C ≤ cs.length ∧ cs.length ≤ 2*C ∧ Law T cs ∧
      ∀ i, gp T (Y i) cs.length = Y i := by
  obtain ⟨l,lo,hi,r⟩ := data.returns
  obtain ⟨cs,h,e⟩ := data.identities l lo
  have eq : (cs++[T.one]).length = l := by rw [List.length_append]; exact h
  exact ⟨cs++[T.one],by rw [eq]; exact lo,by rw [eq]; exact hi,e,by rw [eq]; exact r⟩

def probeCost (C : Nat) := (2*C)*2

theorem probe (data : Mixed.Data T Y C) (σ : Cycle p) (D : Code m p b) (i j) :
    Name T σ D (probeCost C) (fun _ => singleton T i (Y j)) := by
  obtain ⟨cs,_,hi,h,e⟩ := coefficients data
  exact (isolated h _ (e j) σ D i).mono (Nat.mul_le_mul_right _ hi)

theorem local_word (data : Mixed.Data T Y C) (σ : Cycle p) (D : Code m p b)
    (i) (w : PositiveWord a) :
    Name T σ D (w.length*probeCost C) (fun _ => singleton T i (evalPositive T Y w)) := by
  induction w with
  | nil =>
    apply (Name.one T σ D _).change
    intro X j
    unfold ReadingShift.singleton
    by_cases e : j = i
    · rw [ite_eq_left e]; rfl
    rw [ite_eq_right e]
  | cons y w ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply ((probe data σ D i y).mul ih).change
    intro X j
    unfold ReadingShift.singleton
    by_cases e : j = i
    · rw [ite_eq_left e,ite_eq_left e,ite_eq_left e]; rfl
    rw [ite_eq_right e,ite_eq_right e,ite_eq_right e,T.one_mul]

theorem one (data : Mixed.Data T Y C) (σ : Cycle p) (D : Code m p b) (i z) :
    Name T σ D (C*probeCost C) (fun _ => singleton T i z) := by
  obtain ⟨w,le,rfl⟩ := data.spell z
  exact (local_word data σ D i w).mono (Nat.mul_le_mul_right _ le)

/-! ## An arbitrary tuple as a product of the named axes -/

def covered (T : FinGroup m) (Q : Vec m p) (l : Nat) : Vec m p :=
  fun i => if i.val < l then Q i else T.one

theorem more (T : FinGroup m) (Q : Vec m p) (l : Nat) (h : l < p) (i) :
    T.mul (covered T Q l i) (singleton T ⟨l,h⟩ (Q ⟨l,h⟩) i) = covered T Q (l+1) i := by
  unfold covered ReadingShift.singleton
  by_cases e : i = ⟨l,h⟩
  · rw [e,ite_eq_left rfl,ite_eq_right (show ¬l < l from Nat.lt_irrefl _),
      ite_eq_left (show l < l+1 from Nat.lt_succ_self _),T.one_mul]
  rw [ite_eq_right e,T.mul_one]
  by_cases lt : i.val < l
  · rw [ite_eq_left lt,ite_eq_left (Nat.lt_succ_of_lt lt)]
  have ne : ¬i.val < l+1 := by
    intro h'
    exact e (Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h') (Nat.le_of_not_lt lt)))
  rw [ite_eq_right lt,ite_eq_right ne]

theorem portion (data : Mixed.Data T Y C) (σ : Cycle p) (D : Code m p b) (Q : Vec m p)
    (l) (le : l ≤ p) : Name T σ D (l*(C*probeCost C)) (fun _ => covered T Q l) := by
  induction l with
  | zero =>
    exact (Name.one T σ D _).change (fun _ i =>
      (ite_eq_right (Nat.not_lt_zero i.val)).symm)
  | succ l ih =>
    rw [Nat.succ_mul]
    exact ((ih (Nat.le_trans (Nat.le_succ _) le)).mul
      (one data σ D ⟨l,le⟩ (Q ⟨l,le⟩))).change (fun _ => more T Q l le)

def cost (C p : Nat) := p*(C*probeCost C)

theorem tuple (data : Mixed.Data T Y C) (σ : Cycle p) (D : Code m p b) (Q : Vec m p) :
    Name T σ D (cost C p) (fun _ => Q) :=
  (portion data σ D Q p (Nat.le_refl _)).change (fun _ i => ite_eq_left i.isLt)

theorem polynomial (big : 2 ≤ K) (l : C ≤ K^s) (n : p ≤ K^e) :
    cost C p ≤ K^(e+(s+(1+s+1))) := by
  have a : Gate.Bound K s C := ⟨l⟩
  have b : Gate.Bound K e p := ⟨n⟩
  have t : Gate.Bound K 1 2 := Gate.Bound.num big (by decide)
  exact (b.prod (a.prod ((t.prod a).prod t))).le

end

section
variable {D : Code m p b} {σ : Cycle p} {X : Model T p} {F F' : Model T p → Vec m p}
open SWP.ReadingShift (singleton)
open SWP.EdgeRead (target frame frame_mul frame_auto)
open SWP.OrbitPull (Node)
variable {H₀ : Fin n → Prop} {A : FinGroup a} {P : FinGroup r} {ψ : Fin n → Fin a}
  {θ : Fin n → Fin r} {o : Node G H₀ A ψ P θ}

/-! ## Deriving the inner action of a default cycle block from the outer quotient -/

def action (o : Node G H₀ A ψ P θ) (h i) := frame o.F o.σ h i

theorem fixes (o : Node G H₀ A ψ P θ) {z} (hz : H₀ z) (i) : target o.F z i = i :=
  o.inside (o.coord.normal.group.2.2 _ hz) _

theorem base_frame (o : Node G H₀ A ψ P θ) {z} (hz : H₀ z) (i x) :
    action o z i x = conjugate o.T (o.π i z) x := by
  unfold action frame
  rw [fixes o hz,o.inner hz]

theorem acts (o : Node G H₀ A ψ P θ) {h i} (fix : target o.F h i = i) (k x) :
    action o (gp G h k) i x = Erase.iterate (action o h i) k x := by
  induction k generalizing x with
  | zero => exact o.wreath.one _ _
  | succ k ih =>
    unfold action
    rw [gp,frame_mul o.wreath,Trials.repeat_fix fix]
    exact ih _

theorem implies (simple : SimpleQuotients.NonabelianSimple T) (eq : ∀ z, conjugate T x z = conjugate T y z) :
    x = y := by
  have h : T.mul (T.inv y) x = T.one := Mixed.center simple (fun z => by
    rw [conjugate_mul,eq,← conjugate_mul,T.inv_mul,conjugate_one])
  exact cancel_left T (x:=T.inv y) (h.trans (T.inv_mul y).symm)

def Default (o : Node G H₀ A ψ P θ) (g : Fin n) (u : Fin p → Fin o.b)
    (b : Vec o.d p) :=
  ∀ i, target o.F g (u i) = u i ∧ ∀ x, action o g (u i) x = conjugate o.T (b i) x

theorem default_at {w : Fin n} {u : Fin p → Fin o.b}
    (turn : ∀ i, target o.F (gp G w p) (u i) = u i) (ex : Erase.Exponent o.T s) :
    ∃ b, Default o (gp G w (p*s)) u b ∧
      ∀ b', Default o (gp G w (p*s)) u b' → ∀ i, b i = b' i := by
  have q (i) : ∃ b, ∀ x,
      action o (gp G w (p*s)) (u i) x = conjugate o.T b x := by
    obtain ⟨b,e⟩ := ex _ (frame_auto o.wreath (gp G w p) (u i))
    rw [gp_mul]
    exact ⟨b,fun x => (acts o (turn i) _ _).trans (e x)⟩
  obtain ⟨b,f⟩ := CosetWords.finite_selection (fun i b => ∀ x,
    action o (gp G w (p*s)) (u i) x = conjugate o.T b x) q
  refine ⟨b,fun i => ⟨by rw [gp_mul,Trials.repeat_fix (turn i)],f i⟩,?_⟩
  exact fun b' h i => implies o.coord.simple (fun x => (f i x).symm.trans ((h i).2 x))

theorem default_action {w : Fin n} {u : Fin p → Fin o.b} {z : Fin k → Fin o.d → Fin o.d}
    (turn : ∀ i, target o.F (gp G w p) (u i) = u i) (cover : Outer.Covers o.T z) :
    ∃ s, 0 < s ∧ s ≤ k ∧ ∃ b, Default o (gp G w (p*s)) u b ∧
      ∀ b', Default o (gp G w (p*s)) u b' → ∀ i, b i = b' i := by
  obtain ⟨s,ps,le,ex⟩ := Erase.exponent cover
  exact ⟨s,ps,le,default_at turn ex⟩

end

end SWP.Names
