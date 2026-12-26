import SWP.S05SimpleGroups.NamingLift

/-! # Applying the conditional table theorem to each five-point table -/

namespace SWP.Naming
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.Gate (Test Bounded val)
open SWP.Readout (Covers Models First)
open SWP.Support (Action Injective Even)
open SWP.Pure (Alternating)
open SWP.Cycles (Three)
variable {n m d b a k r h l t u v Q j N : Nat} {G : FinGroup n} {F : FinGroup m}
  {Y : Fin a → Fin n} {T : Fin m → SignedWord a} {X : Fin l → Fin n} {ord : Fin b → Nat}
  {M : ∀ i, FinGroup (ord i)} {B : Test l} {D : Fin a → SignedWord l} {A : Action G d}

section
variable {C : Points.Circuit a Q}

def callCost (r Q t h k u : Nat) :=
  (t+100)*Q^(30*r+251)*4^(h+chooseDepth u k r+1)

def Entry (C : Points.Circuit a Q) (le : d ≤ Q) (c : Three d) (F : FinGroup m)
    (z : Fin m) (R : Tables a m N) (D : Fin a → SignedWord l) (B : Test l)
    (o : Fin N) (w : SignedWord l) : Prop :=
  ∀ n (G : FinGroup n) (X : Fin l → Fin n) v (A : Action G v),
    5 ≤ v → C.Labels (val G X D) A → Error.Covers A (val G X D) →
    let p := B.Holds G X ∧ First (Hit C le c F z R) o ⟨n,G,val G X D⟩
    (p → evalWord G X w = val G (val G X D) (R.row o) z) ∧
    (¬p → evalWord G X w = G.one)

theorem natural_trial {F : FinGroup 60} {J : Action F 5} (src : Alternating J)
    (small : C.Small u) (bits : Q ≤ 2^k) (big : 8 ≤ Q) (list : a ≤ Q^r)
    (le : d ≤ Q) (c : Three d) (z) (R : Tables a 60 N) (few : N ≤ Q^exponent r)
    (letters : ∀ i, (D i).length ≤ 1) (test : Bounded t h B) (o) :
    ∃ w, w.length ≤ callCost r Q t h k u ∧ Entry C le c F z R D B o w := by
  obtain ⟨E,sel,eq⟩ := pick small bits le c F z R few o
  have cap : 5 ≤ t+100 := Nat.le_trans (by decide) (Nat.le_add_left 100 t)
  have size (i) := Nat.le_trans (letters i) (Nat.le_trans (show 1 ≤ 5 by decide) cap)
  have short (i) := Nat.le_trans (table_length letters (R.short o) i) cap
  obtain ⟨w,len,correct⟩ := Gate.natural src big list size short (guarded letters test sel) z
  refine ⟨w,len,?_⟩
  intro n G X v A deg labels cover
  have iff := pass (B:=B) (G:=G) (X:=X) (D:=D) (F:=F) (T:=R.row o)
    (Pred:=First (Hit C le c F z R) o) eq (fun _ e => e.1.1)
  obtain ⟨yes,no⟩ := correct n G X v A deg labels.2.1 labels.1 cover
  exact ⟨fun e => (yes (iff.mpr e)).trans (table_value _ _ _ _ _),
    fun e => no (fun p => e (iff.mp p))⟩

/-! ## Selecting a single three-cycle in a prescribed degree -/

def Piece (C : Points.Circuit a Q) (D : Fin a → SignedWord l) (B : Test l)
    (f : Fin d → Fin d) (w : SignedWord l) : Prop :=
  (∀ n (G : FinGroup n) (X : Fin l → Fin n) (A : Action G d),
    C.Labels (val G X D) A → Error.Covers A (val G X D) → B.Holds G X →
    ∀ i, A.act (evalWord G X w) i = f i) ∧
  (∀ n (G : FinGroup n) (X : Fin l → Fin n) v (A : Action G v), 9 ≤ v →
    C.Labels (val G X D) A → Error.Covers A (val G X D) →
    ¬(B.Holds G X ∧ v = d) → evalWord G X w = G.one)

theorem cycle_of {F : FinGroup 60} {J : Action F 5} (src : Alternating J)
    (small : C.Small u) (bits : Q ≤ 2^k) (big : 8 ≤ Q) (list : a ≤ Q^r)
    (low : 5 ≤ d) (le : d ≤ Q) (c : Three d) (p : Three 5) {z : Fin 60}
    (eq : ∀ i, J.act z i = p.act i) (R : Tables a 60 N) (few : N ≤ Q^exponent r)
    (letters : ∀ i, (D i).length ≤ 1) (test : Bounded t h B) :
    ∃ w, w.length ≤ N*callCost r Q t h k u ∧ Piece C D B c.act w := by
  obtain ⟨f,hf⟩ := CosetWords.finite_selection _ (natural_trial src small bits big list le c z
    R few letters test)
  refine ⟨_,cost (fun i => (hf i).1),?_,?_⟩
  · intro n G X A labels cover e i
    obtain ⟨o,hit⟩ := First.some (hit_wire small bits le c F z R)
      (winner labels low cover src p eq le c R)
    have atPos (j) := (hf j).2 n G X d A low labels cover
    have other (j) (neq : j ≠ o) := (atPos j).2 (fun win => neq (win.2.unique hit))
    rw [single o other,(atPos o).1 ⟨e,hit⟩]
    exact (column_iff labels le c _ i).mp (hit.1.2.2 i)
  · intro n G X v A hv labels cover miss
    apply off
    intro j
    have low' := Nat.le_trans (show 5 ≤ 9 by decide) hv
    apply ((hf j).2 n G X v A low' labels cover).2
    exact fun win => miss ⟨win.1,(degree_iff labels le _).mp win.2.1.2.1⟩

def baseCycle : Three 5 :=
  ⟨⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,by decide,by decide,by decide⟩

theorem five : ∃ F : FinGroup 60, ∃ J : Action F 5, Alternating J := by
  obtain ⟨F,J,alt⟩ := Gain.alternating (d:=5) (by decide)
  exact ⟨F,J,alt⟩

def cycleCost (r Q t h k u : Nat) := Q^exponent r * callCost r Q t h k u

theorem cycle (small : C.Small u) (bits : Q ≤ 2^k) (big : 8 ≤ Q) (list : a ≤ Q^r)
    (low : 5 ≤ d) (le : d ≤ Q) (letters : ∀ i, (D i).length ≤ 1) (test : Bounded t h B)
    (c : Three d) : ∃ w, w.length ≤ cycleCost r Q t h k u ∧ Piece C D B c.act w := by
  obtain ⟨F,J,src⟩ := five
  obtain ⟨z,eq⟩ := src.full _ (Pure.cycle_even baseCycle.ok)
  obtain ⟨N,few,⟨R⟩⟩ := tables (Nat.le_trans (show 2 ≤ 8 by decide) big) list
  obtain ⟨w,len,ok⟩ := cycle_of src small bits big list low le c baseCycle eq R few letters test
  exact ⟨w,Nat.le_trans len (Nat.mul_le_mul_right _ few),ok⟩

end

section
variable {C : Points.Circuit a Q} {f : Fin d → Fin d}

/-! ## Composing a name for each prescribed even permutation -/

theorem cycles (small : C.Small u) (bits : Q ≤ 2^k) (big : 8 ≤ Q) (list : a ≤ Q^r)
    (low : 5 ≤ d) (le : d ≤ Q) (letters : ∀ i, (D i).length ≤ 1) (test : Bounded t h B)
    (cs : List (Three d)) :
    ∃ w, w.length ≤ cs.length*cycleCost r Q t h k u ∧ Piece C D B (Cycles.product cs) w := by
  induction cs with
  | nil =>
    exact ⟨[],Nat.zero_le _,fun _ _ _ A _ _ _ i => A.one i,
      fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨w,len,on,out⟩ := cycle small bits big list low le letters test c
    obtain ⟨x,size,hit,miss⟩ := ih
    refine ⟨w ++ x,?_,?_,?_⟩
    · rw [List.length_append,Nat.add_comm,List.length_cons,Nat.succ_mul]
      exact Nat.add_le_add size len
    · intro n G X A labels cover e i
      rw [CosetWords.eval_append,A.mul,hit n G X A labels cover e,on n G X A labels cover e]
      rfl
    · intro n G X v A hv labels cover e
      rw [CosetWords.eval_append,out n G X v A hv labels cover e,miss n G X v A hv labels cover e,
        G.mul_one]

theorem piece (small : C.Small u) (bits : Q ≤ 2^k) (big : 8 ≤ Q) (list : a ≤ Q^r)
    (low : 5 ≤ d) (le : d ≤ Q) (letters : ∀ i, (D i).length ≤ 1) (test : Bounded t h B)
    (even : Support.Even f) : ∃ w, w.length ≤ Q*cycleCost r Q t h k u ∧ Piece C D B f w := by
  obtain ⟨cs,len,act⟩ := Cycles.width even
  obtain ⟨w,size,on,out⟩ := cycles small bits big list low le letters test cs
  exact ⟨w,Nat.le_trans size (Nat.mul_le_mul_right _ (Nat.le_trans len le)),
    fun n G X A labels cover e i => (on n G X A labels cover e i).trans (act i),out⟩

def ForDegree (C : Points.Circuit a Q) (D : Fin a → SignedWord l) (B : Test l)
    (f : Fin d → Fin d) (w : SignedWord l) :=
  (9 ≤ d → Piece C D B f w) ∧ (¬9 ≤ d → w = [])

theorem by_degree (small : C.Small u) (bits : Q ≤ 2^k) (big : 8 ≤ Q) (list : a ≤ Q^r)
    (letters : ∀ i, (D i).length ≤ 1) (test : Bounded t h B) (le : d ≤ Q)
    (even : 9 ≤ d → Support.Even f) :
    ∃ w, w.length ≤ Q*cycleCost r Q t h k u ∧ ForDegree C D B f w := by
  by_cases low : 9 ≤ d
  · obtain ⟨w,len,ok⟩ := piece small bits big list (Nat.le_trans (by decide) low)
      le letters test (even low)
    exact ⟨w,len,fun _ => ok,fun h => False.elim (h low)⟩
  · exact ⟨[],Nat.zero_le _,fun h => False.elim (low h),fun _ => rfl⟩

end

section
variable {C : Points.Circuit a Q}

/-! ## One conditional name across all natural degrees -/

def Constants := ∀ d : Nat, Fin d → Fin d
def Admissible (Q : Nat) (z : Constants) := ∀ d, 9 ≤ d → d ≤ Q → Support.Even (z d)

def NaturalName (C : Points.Circuit a Q) (D : Fin a → SignedWord l)
    (B : Test l) (z : Constants) (w : SignedWord l) :=
  ∀ n (G : FinGroup n) (X : Fin l → Fin n) d (A : Action G d), 9 ≤ d →
    C.Labels (val G X D) A → Error.Covers A (val G X D) →
      (B.Holds G X → ∀ i, A.act (evalWord G X w) i = z d i) ∧
      (¬B.Holds G X → evalWord G X w = G.one)

def naturalCost (r Q t h k u : Nat) := (Q+1)*(Q*cycleCost r Q t h k u)

theorem natural_word (small : C.Small u) (bits : Q ≤ 2^k) (big : 8 ≤ Q)
    (list : a ≤ Q^r) (letters : ∀ i, (D i).length ≤ 1) (test : Bounded t h B)
    {z : Constants} (even : Admissible Q z) :
    ∃ w, w.length ≤ naturalCost r Q t h k u ∧ NaturalName C D B z w := by
  have choose (i : Fin (Q+1)) := by_degree small bits big list letters test
    (Nat.le_of_lt_succ i.isLt) (fun hd => even i.val hd (Nat.le_of_lt_succ i.isLt))
  obtain ⟨f,hf⟩ := CosetWords.finite_selection _ choose
  refine ⟨_,cost (fun i => (hf i).1),?_⟩
  intro n G X d A hd labels cover
  let p : Fin (Q+1) := ⟨d,Nat.lt_succ_of_le labels.2.1⟩
  have zero (i) (miss : ¬(B.Holds G X ∧ d = i.val)) : evalWord G X (f i) = G.one := by
    by_cases lo : 9 ≤ i.val
    · exact ((hf i).2.1 lo).2 n G X d A hd labels cover miss
    · rw [(hf i).2.2 lo]
      rfl
  constructor
  · intro e
    rw [single p (fun i neq => zero i (fun win => neq (Fin.ext win.2.symm)))]
    exact ((hf p).2.1 hd).1 n G X A labels cover e
  · intro e
    exact off (fun i => zero i (fun win => e win.1))

end

section
open SWP.Pure (move_cycle)
open SWP.Points (rename rev inj)

/-! ## The natural name acts in the canonical coordinates of every covering input -/

theorem renamed (cover : Error.Covers A Y) (L : FinBij d) : Error.Covers (rename A L) Y := by
  intro c
  have inj' : Injective L.invFun := inj (rev L)
  let p : Three d := ⟨L.invFun c.a,L.invFun c.b,L.invFun c.c,fun h => c.ok.1 (inj' _ _ h),
    fun h => c.ok.2.1 (inj' _ _ h),fun h => c.ok.2.2 (inj' _ _ h)⟩
  obtain ⟨i,hi⟩ := cover p
  refine ⟨i,fun j => ?_⟩
  change L.toFun (A.act (Y i) (L.invFun j)) = _
  rw [hi]
  change L.toFun (Pure.cycle (L.invFun c.a) (L.invFun c.b) (L.invFun c.c) (L.invFun j)) = _
  rw [move_cycle (inj L),L.left_inv,L.left_inv,L.left_inv,L.left_inv]
  rfl

end

section
open SWP.Gate (Bound)

/-! ## Converting logarithmic circuit depth to polynomial length -/

structure Depth (Q e h : Nat) : Prop where
  bound : Bound Q e (4^h)

theorem Depth.const (big : 2 ≤ Q) (j : Nat) : Depth Q (2*j) j := by
  have b : Bound Q 2 4 := .num big (by decide)
  exact ⟨b.exp j⟩

theorem Depth.add {i : Nat} (a : Depth Q i h) (b : Depth Q j k) :
    Depth Q (i+j) (h+k) := by
  constructor
  rw [Nat.pow_add]
  exact a.bound.prod b.bound

theorem Depth.times {i : Nat} (a : Depth Q i h) (j : Nat) :
    Depth Q (i*j) (h*j) := by
  constructor
  rw [Nat.pow_mul]
  exact a.bound.exp j

theorem Depth.scale {i : Nat} (a : Depth Q i h) (j : Nat) :
    Depth Q (j*i) (j*h) := by
  rw [Nat.mul_comm j i,Nat.mul_comm j h]
  exact a.times j

theorem ceiling (big : 2 ≤ Q) : ∃ k, Q ≤ 2^k ∧ Depth Q 4 k := by
  obtain ⟨k,_,fit,le⟩ := Signature.ceil (Nat.lt_of_lt_of_le (by decide) big)
    (Nat.le_of_lt Nat.lt_two_pow_self)
  have b : Bound Q 2 (2^k) := by
    constructor
    rw [Nat.pow_two]
    exact Nat.le_trans (Nat.le_of_lt le) (Nat.mul_le_mul_right _ big)
  have c := b.exp 2
  rw [← Nat.pow_mul,Nat.mul_comm k,Nat.pow_mul] at c
  exact ⟨k,fit,⟨c⟩⟩

def overhead (i j s c : Nat) := i+(0+j+1+s+c)

theorem cost_bound {i s c : Nat} (big : 2 ≤ Q) (pos : 1 ≤ t)
    (many : Bound Q i a) (extra : Bound Q j u) (depth : Depth Q c v) (h : Nat) :
    a*((t+u)*Q^s*4^(h+v)) ≤ t*Q^overhead i j s c*4^h := by
  have one : Bound Q 0 1 := .num big (by decide)
  have q : Bound Q s (Q^s) := ⟨Nat.le_refl _⟩
  have bound := many.prod (((one.plus extra big).prod q).prod depth.bound)
  have le : t+u ≤ t*(1+u) := by
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ pos) _
  apply Nat.le_trans (Nat.mul_le_mul_left a
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)))
  rw [Nat.pow_add 4 h v,Nat.mul_comm (4^h),← Nat.mul_assoc (_*_) (4^v),
    Nat.mul_assoc t (1+u),Nat.mul_assoc t,← Nat.mul_assoc a,
    Nat.mul_left_comm a t]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound.le)

/-! ## Explicit exponents for both constructions -/

def orderExp (r : Nat) :=
  overhead (1+(r+r)) (1+1+1) (30*r+251) (5*(4+4*r)+2*11+2*1)

def naturalExp (r : Nat) :=
  let c := 93*(4*r)+2*48+4+2*17+2*2+2*4+4*exponent r+2*1+2*1
  overhead (1+0+1+(1+exponent r)) 7 (30*r+251) c

theorem unit_bound (Q : Nat) : Bound Q 1 Q :=
  ⟨Nat.le_of_eq (Nat.pow_one _).symm⟩

theorem order_bound (big : 2 ≤ Q) (pos : 1 ≤ t) (depth : Depth Q 4 k)
    (few : b ≤ Q) (list : a ≤ Q^r) (h) :
    b*(a*a)*orderCost r Q t h (k+k*r) ≤ t*Q^orderExp r*4^h := by
  have f : Bound Q 1 b := ⟨Nat.le_trans few (unit_bound _).le⟩
  have size : Bound Q r a := ⟨list⟩
  have q := unit_bound Q
  have dep := (((depth.add (depth.times r)).scale 5).add (.const big 11)).add (.const big 1)
  rw [orderCost,Nat.add_assoc h,Readout.pick_eq]
  exact cost_bound big pos (f.prod (size.prod size)) (q.plus q big) dep h

theorem natural_bound (big : 2 ≤ Q) (pos : 1 ≤ t) (depth : Depth Q 4 k) (r h) :
    naturalCost r Q t h k (93*(k*r)+48) ≤ t*Q^naturalExp r*4^h := by
  have q := unit_bound Q
  have one : Bound Q 0 1 := .num big (by decide)
  have hundred : Bound Q 7 100 := .num big (by decide)
  have rows : Bound Q (exponent r) (Q^exponent r) := ⟨Nat.le_refl _⟩
  have reader := ((depth.times r).scale 93).add (.const big 48)
  have check := ((reader.add depth).add (.const big 17)).add (.const big 2)
  have choice := ((check.add (.const big 4)).add (depth.times (exponent r))).add (.const big 1)
  have count := (q.plus one big).prod (q.prod rows)
  rw [naturalCost,cycleCost,← Nat.mul_assoc Q,← Nat.mul_assoc (Q+1),
    callCost,Nat.add_assoc h]
  exact cost_bound big pos count hundred (choice.add (.const big 1)) h

end

/-! ## Conditional names for model constants in either setting -/

/-- One canonical order reader works for every choice of constants and enabling test.
The extra letters of the test need not be used by the covering list. -/
theorem order (src : Models M Q) (simple : ∀ i, SimpleQuotients.NonabelianSimple (M i))
    (big : 2 ≤ Q) (list : a ≤ Q^r) :
    ∃ C : Readout.Circuit a b Q, C.Reads M ∧ C.Canonical M ∧
    ∀ l (D : Fin a → SignedWord l), (∀ i, (D i).length ≤ 1) →
    ∀ t h (B : Test l), 1 ≤ t → Bounded t h B → ∀ z : ∀ i, Fin (ord i),
    ∃ w, w.length ≤ t*Q^orderExp r*4^h ∧ OrderName C M D B z w := by
  obtain ⟨k,bits,depth⟩ := ceiling big
  have size := Nat.le_trans list (Nat.pow_le_pow_left bits r)
  rw [← Nat.pow_mul] at size
  have fit := Nat.le_trans size (Nat.pow_le_pow_right (by decide) (Nat.le_add_left (k*r) k))
  have pow := Nat.le_trans bits (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k (k*r)))
  obtain ⟨P⟩ := src.plan a
  obtain ⟨C,_,correct⟩ := P.circuit src pow fit
  refine ⟨C,?_,fun _ _ _ _ _ _ _ _ _ _ _ left right iso =>
    left.canonical right iso.1.map_mul iso.2,?_⟩
  · intro n G Y model cover
    obtain ⟨o,hit⟩ := P.winner src pow fit model cover
    obtain ⟨π,h,_⟩ := correct.labels src cover hit
    exact ⟨_,π,h⟩
  · intro l D letters t h B pos test z
    obtain ⟨w,len,ok⟩ := order_word correct src pow fit big list simple letters test z
    exact ⟨w,Nat.le_trans len (order_bound big pos depth src.few list h),ok⟩

/-- The natural reader is independent of the prescribed even permutations.
Use NaturalName.apply to transport the conclusion to unlabelled inputs. -/
theorem natural (big : 9 ≤ Q) (list : a ≤ Q^r) :
    ∃ C : Points.Circuit a Q, C.Reads ∧ C.Canonical ∧
    ∀ l (D : Fin a → SignedWord l), (∀ i, (D i).length ≤ 1) →
    ∀ t h (B : Test l), 1 ≤ t → Bounded t h B → ∀ z, Admissible Q z →
    ∃ w, w.length ≤ t*Q^naturalExp r*4^h ∧ NaturalName C D B z w := by
  have two := Nat.le_trans (show 2 ≤ 9 by decide) big
  obtain ⟨k,bits,depth⟩ := ceiling two
  obtain ⟨C,small,reads,canon⟩ := Points.polynomial_list list bits
  refine ⟨C,reads,canon,?_⟩
  intro l D letters t h B pos test z even
  obtain ⟨w,len,ok⟩ := natural_word small bits (Nat.le_trans (by decide) big) list letters test even
  exact ⟨w,Nat.le_trans len (natural_bound two pos depth r h),ok⟩

end SWP.Naming
