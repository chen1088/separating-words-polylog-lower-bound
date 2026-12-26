import SWP.S05SimpleGroups.PointsMeet

/-! # Short operands for all of the point tests -/

namespace SWP.Points
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.Pure SWP.Cycles
open SWP.Support (Action)
open SWP.Recognize (IsThree)
variable {n m d a l k t h r u v : Nat} {G : FinGroup n} {A : Action G d} {Y : Fin a → Fin n}
  {x y z s : Fin n} {i j b c e f g : Fin d}
variable {L : Gain.Pair a a} {o p : Fin (a*a)} {ρ : Fin d → Fin (a*a)}
variable {Z D : Term L}

section
open SWP.Affine (gp)

def Spell (k : Nat) (Z : Term L) :=
  ∃ p : SignedWord (a+1), p.length ≤ k ∧ ∀ v, v.env.get p = Z v

theorem Spell.eq (z : Spell k Z) (d : Spell l D) (hk : k ≤ 20) (hl : l ≤ 20) :
    Wire L h (fun v => Z v = D v) := by
  obtain ⟨p,b,e⟩ := z
  obtain ⟨q,c,f⟩ := d
  exact (Wires.equal View.env (h:=h) (Nat.le_trans b hk) (Nat.le_trans c hl)).congr
    (fun v => by rw [e,f])

theorem spelled (L : Gain.Pair a a) (i : Fin a) : Spell 1 (letter L i) := by
  refine ⟨[(i.castSucc,true)],Nat.le_refl _,fun v => ?_⟩
  exact (v.f.G.mul_one _).trans (Coord.extend_old _ _ i)

theorem spare_letter (L : Gain.Pair a a) : Spell 1 (extra L) := by
  refine ⟨[(Fin.last a,true)],Nat.le_refl _,fun v => ?_⟩
  exact (v.f.G.mul_one _).trans (Coord.extend_last _ _)

theorem unit (L : Gain.Pair a a) : Spell 1 (identity L) :=
  ⟨[],Nat.zero_le _,fun _ => rfl⟩

theorem Spell.mul (z : Spell k Z) (d : Spell l D) :
    Spell (k+l) (L:=L) (fun v => v.f.G.mul (Z v) (D v)) := by
  obtain ⟨p,b,e⟩ := z
  obtain ⟨q,c,f⟩ := d
  refine ⟨p++q,by rw [List.length_append]; exact Nat.add_le_add b c,fun v => ?_⟩
  dsimp only
  rw [← e,← f]
  exact CosetWords.eval_append _ _ _ _

theorem Spell.inv (z : Spell k Z) : Spell k (L:=L) (fun v => v.f.G.inv (Z v)) := by
  obtain ⟨p,b,e⟩ := z
  refine ⟨CosetWords.inverse p,by rw [CosetWords.inverse_length]; exact b,fun v => ?_⟩
  dsimp only
  rw [← e]
  exact CosetWords.eval_inverse _ _ _

theorem Spell.conj (z : Spell k Z) (d : Spell l D) :
    Spell (k+l+k) (L:=L) (fun v => conjugate v.f.G (Z v) (D v)) :=
  (z.mul d).mul z.inv

theorem Spell.power (z : Spell k Z) (j : Nat) :
    Spell (j*k) (L:=L) (fun v => gp v.f.G (Z v) j) := by
  obtain ⟨p,b,e⟩ := z
  refine ⟨Gate.times p j,by rw [Gate.times_length]; exact Nat.mul_le_mul_left j b,fun v => ?_⟩
  dsimp only
  rw [← e]
  exact Gate.times_eval _ _ _ _

end

/-! ## Three-cycle and support tests with operands of length at most twenty -/

def base (k : Nat) := 6+k+2

theorem short (z : Spell 4 Z) : Wire L 6 (fun v => Recognize.Short v.f.G (Z v)) := by
  have test (j) (fit : j*4 ≤ 20) := (z.power j).eq (h:=0) (unit L) fit (by decide)
  exact ((test 2 (by decide)).bump 3).either
    ((test 3 (by decide)).either (test 5 (by decide)))

theorem cycle_test (fit : a ≤ 2^k) (z : Spell 1 Z) :
    Wire L (base k) (fun v => IsThree v.f.A (Z v)) := by
  have one : Wire L (6+k) (fun v => Z v ≠ v.f.G.one) :=
    ((z.eq (h:=5) (unit L) (by decide) (by decide)).neg).bump k
  have cube := (z.power 3).eq (h:=6+k) (unit L) (by decide) (by decide)
  have all : Wire L (6+k) (fun v => ∀ i, Recognize.Short v.f.G
      (Recognize.probe v.f.G (Z v) (v.f.Y i))) :=
    Wires.all fit (fun i => short (z.mul ((spelled L i).conj z)))
  exact (one.and3 cube all).congr (fun v =>
    (Recognize.powers (Nat.le_trans (by decide) v.f.big) v.f.alt v.f.cover _).symm)

theorem touches_test (z : Spell t Z) (le : t ≤ 3) (d : Spell 1 D) :
    Wire L (base k) (fun v => Touch v.f.G (Z v) (D v)) := by
  have six : Wire L 6 (fun v => Touch v.f.G (Z v) (D v)) := by
    have a := (z.mul d).eq (h:=2) (d.mul z)
      (Nat.le_trans (Nat.succ_le_succ le) (by decide))
      (Nat.le_trans (Nat.add_le_add_left le 1) (by decide))
    have b := z.eq (h:=0) d (Nat.le_trans le (by decide)) (by decide)
    have c := z.eq (h:=0) d.inv (Nat.le_trans le (by decide)) (by decide)
    exact a.neg.either (b.either c)
  exact (six.bump k).bump 2

/-! ## Testing witnesses, transportation and validity -/

def witnessCost (k : Nat) := base k+3
def crossCost (k : Nat) := witnessCost k+6+k+k
def validCost (k : Nat) := crossCost k+2

theorem pair_test (L : Gain.Pair a a) (fit : a ≤ 2^k) (i j : Fin a) :
    Wire L (base k+1) (fun v => Pair v.f.A (v.f.Y i) (v.f.Y j)) :=
  (cycle_test fit (spelled L i)).both (cycle_test fit (spelled L j))

theorem witness_test (L : Gain.Pair a a) (fit : a ≤ 2^k) (i j r : Fin a) :
    Wire L (witnessCost k) (fun v => Witness v.f.A (v.f.Y i) (v.f.Y j) (v.f.Y r)) := by
  have first := (cycle_test fit (spelled L r)).bump 1
  have edge (i) := touches_test (k:=k) (spelled L r) (by decide) (spelled L i)
  exact first.and3 ((edge i).bump 1) (edge j).neg

theorem cross_test (fit : a ≤ 2^k) (d : Spell 1 D) (o p : Fin (a*a)) :
    Wire L (crossCost k) (fun v => link v.f.A v.f.Y L o p (D v)) := by
  have test (r s : Fin a) :=
    touches_test (k:=k) (d.conj (spelled L r)) (Nat.le_refl _) (spelled L s)
  have wit (o r) := witness_test L fit (L.left o) (L.right o) r
  have each (r s : Fin a) := ((wit o r).bump 3).imp ((wit p s).imp ((test r s).bump 3))
  exact Wires.all fit (fun r => Wires.all fit (each r))

theorem valid_test (L : Gain.Pair a a) (fit : a ≤ 2^k) (o : Fin (a*a)) :
    Wire L (validCost k) (fun v => valid v.f.A v.f.Y L o) := by
  have test := pair_test L fit (L.left o) (L.right o)
  have ex := Wires.any fit (witness_test L fit (L.left o) (L.right o))
  have cov := cross_test fit (unit L) o o
  have small : base k+1 ≤ crossCost k := Nat.le_trans (Nat.le_add_right (base k+1) 8)
    (Nat.le_trans (Nat.le_add_right _ k) (Nat.le_add_right _ k))
  have next : witnessCost k+k+2 ≤ crossCost k := by
    unfold crossCost
    rw [Nat.add_right_comm (witnessCost k) 6 k]
    exact Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 6) _) (Nat.le_add_right _ _)
  exact (test.mono small).and3 (ex.mono next) cov

/-! ## Selecting the earliest names and counting each prefix -/

theorem square_fit (fit : a ≤ 2^k) : a*a ≤ 2^(k+k) := by
  rw [Nat.pow_add]; exact Nat.mul_le_mul fit fit

def firstCost (k : Nat) := validCost k+6+(k+k)+1
def rankCost (k : Nat) := firstCost k+1+42*(k+k)+13

theorem kept_test (L : Gain.Pair a a) (fit : a ≤ 2^k) (o : Fin (a*a)) :
    Wire L (firstCost k) (fun v => Kept v.f.rep o) := by
  have test := valid_test L fit
  have left (p : Fin (a*a)) := Wires.fixed (View.env (L:=L)) 20 (validCost k+2)
    (p.val < o.val)
  have aux (p : Fin (a*a)) := (left p).imp
    ((test p).imp (((cross_test fit (unit L) p o).neg).bump 1))
  have before := Wires.all (square_fit fit) aux
  have first := (((test o).bump 6).bump (k+k)).both before
  exact first.congr (fun v => v.f.reps.kept v.f.big v.f.alt v.f.cover o)

theorem earlier_test (L : Gain.Pair a a) (fit : a ≤ 2^k) (o p : Fin (a*a)) :
    Wire L (firstCost k+1) (fun v => Earlier v.f.rep o p) := by
  have lt := Wires.fixed (View.env (L:=L)) 20 (validCost k+6+(k+k)) (p.val < o.val)
  exact (kept_test L fit p).both lt

theorem rank_test (L : Gain.Pair a a) (fit : a ≤ 2^k) (o : Fin (a*a)) (i : Nat) :
    Wire L (rankCost k) (fun v => rank v.f.rep o = i) :=
  Wires.exact_count (square_fit fit) (earlier_test L fit o) (fun v => earlierDec v.f.rep o) i

theorem degree_test (L : Gain.Pair a a) (fit : a ≤ 2^k) (i : Nat) :
    Wire L (rankCost k) (fun v => v.f.d = i) := by
  have p := Wires.exact_count (square_fit fit) (fun o => (kept_test L fit o).bump 1)
    (fun v => keptDec v.f.rep) i
  exact p.congr (fun v => by rw [v.f.reps.count])

/-! ## The individual bits of the permutation matrix -/

def depth (k : Nat) := rankCost k+4+(k+k)+2+(k+k)+2

theorem matrix_test (L : Gain.Pair a a) (fit : a ≤ 2^k) (i j : Nat) :
    Wire L (depth k) (fun v => Entry v.f.label v.s i j) := by
  have a : firstCost k ≤ rankCost k := Nat.le_trans (Nat.le_succ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have b : crossCost k ≤ rankCost k :=
    Nat.le_trans (Nat.le_add_right _ 8)
      (Nat.le_trans (Nat.le_add_right _ (k+k)) (Nat.le_trans (Nat.le_succ _) a))
  have included (o) := (kept_test L fit o).mono a
  have edge (o p) := (cross_test fit (spare_letter L) o p).mono b
  have both (o p) := (included p).and3 (rank_test L fit p j) (edge o p)
  have pair (o p) := ((included o).bump 2).and3 ((rank_test L fit o i).bump 2) (both o p)
  have all := Wires.any (square_fit fit) (fun o => Wires.any (square_fit fit) (pair o))
  exact all.congr (fun v => v.f.read v.s i j)

private def Lin (k a b x : Nat) := x = a*k+b

private theorem constant (k x : Nat) : Lin k 0 x x := by
  unfold Lin
  rw [Nat.zero_mul,Nat.zero_add]

private theorem join {x y a b : Nat} (p : Lin k a b x) (q : Lin k u v y) :
    Lin k (a+u) (b+v) (x+y) := by
  unfold Lin at *
  rw [p,q,Wires.shuffle,Nat.add_mul]

theorem depth_eq (k : Nat) : depth k = 93*k+48 := by
  have one : Lin k 1 0 k := (Nat.one_mul _).symm
  have two := join one one
  have scaled : Lin k 84 0 (42*(k+k)) := by
    unfold Lin at *
    rw [two,Nat.add_zero,← Nat.mul_assoc]
    rfl
  let num := constant k
  have a := join (join (num 6) one) (num 2)
  have b := join (join (join (join a (num 3)) (num 6)) one) one
  have c := join (join (join (join b (num 2)) (num 6)) two) (num 1)
  have d := join (join (join c (num 1)) scaled) (num 13)
  exact join (join (join (join (join d (num 4)) two) (num 2)) two) (num 2)

section
open SWP.Gate (Test Bounded)
variable {Q : Nat}

/-! ## Assembling all degree and matrix outputs before the input is specified -/

set_option genInjectivity false in
structure Circuit (a Q : Nat) where
  degree : Fin (Q+1) → Test (a+1)
  entry : Fin Q → Fin Q → Test (a+1)

def Circuit.Small (C : Circuit a Q) (h : Nat) :=
  (∀ i, Bounded 20 h (C.degree i)) ∧ ∀ i j, Bounded 20 h (C.entry i j)

def Circuit.Correct (C : Circuit a Q) (L : Gain.Pair a a) :=
  ∀ v : View L, (∀ i, v.env.TrueAt (C.degree i) ↔ v.f.d = i.val) ∧
    ∀ i j, v.env.TrueAt (C.entry i j) ↔ Entry v.f.label v.s i.val j.val

theorem circuit (fit : a ≤ 2^k) (L : Gain.Pair a a) (Q : Nat) :
    ∃ C : Circuit a Q, C.Small (93*k+48) ∧ C.Correct L := by
  have le : rankCost k ≤ depth k := Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_trans
    (Nat.le_add_right _ (k+k)) (Nat.le_trans (Nat.le_add_right _ 2)
      (Nat.le_trans (Nat.le_add_right _ (k+k)) (Nat.le_add_right _ 2))))
  let D := fun (i : Fin (Q+1)) B => Bounded 20 (depth k) B ∧
    ∀ v : View L, v.env.TrueAt B ↔ v.f.d = i.val
  let E := fun (i j : Fin Q) B => Bounded 20 (depth k) B ∧
    ∀ v : View L, v.env.TrueAt B ↔ Entry v.f.label v.s i.val j.val
  obtain ⟨f,hf⟩ := CosetWords.finite_selection D (fun i => (degree_test L fit i.val).mono le)
  obtain ⟨g,hg⟩ := CosetWords.finite_selection (fun i (g : Fin Q → Test (a+1)) => ∀ j, E i j (g j))
    (fun i => CosetWords.finite_selection (E i) (fun j => matrix_test L fit i.val j.val))
  rw [← depth_eq]
  exact ⟨⟨f,g⟩,⟨fun i => (hf i).1,fun i j => (hg i j).1⟩,fun v =>
    ⟨fun i => (hf i).2 v,fun i j => (hg i j).2 v⟩⟩

def Circuit.Labels (C : Circuit a Q) (Y : Fin a → Fin n) (A : Action G d) :=
  Alternating A ∧ d ≤ Q ∧
    ∀ s, (∀ i, (C.degree i).Holds G (Coord.extend Y s) ↔ d = i.val) ∧
      ∀ i j, (C.entry i j).Holds G (Coord.extend Y s) ↔ Entry A s i.val j.val

end

section
open SWP.Gate (Test Bounded)
variable {Q : Nat}
variable {C : Circuit a Q} {F : FinGroup m} {B : Action F r} {V : Fin a → Fin m}
  {π : Fin n → Fin m}

/-! ## Matching lists give the same degree and the same action -/

theorem holds (hom : KernelTests.Hom G F π) (inj : ∀ i j, π i = π j → i = j)
    (matchY : ∀ i, π (Y i) = V i) (s) (T : Test (a+1)) :
    T.Holds G (Coord.extend Y s) ↔ T.Holds F (Coord.extend V (π s)) := by
  apply Wires.invariant (e:=⟨n,G,Coord.extend Y s⟩) (f:=⟨m,F,Coord.extend V (π s)⟩)
    hom inj _ T
  intro i
  change π (Coord.extend Y s i) = Coord.extend V (π s) i
  rcases Coord.split i with rfl|⟨j,rfl⟩
  · rw [Coord.extend_last,Coord.extend_last]
  · rw [Coord.extend_old,Coord.extend_old,matchY]

theorem Circuit.Labels.canonical (u : C.Labels Y A) (v : C.Labels V B)
    (hom : KernelTests.Hom G F π) (inj : ∀ i j, π i = π j → i = j)
    (matchY : ∀ i, π (Y i) = V i) :
    d = r ∧ ∀ s (i : Fin d) (j : Fin r), i.val = j.val →
      (A.act s i).val = (B.act (π s) j).val := by
  have eq := holds hom inj matchY
  constructor
  · let k : Fin (Q+1) := ⟨d,Nat.succ_le_succ u.2.1⟩
    have deg := ((u.2.2 G.one).1 k).mpr rfl
    exact (((v.2.2 _).1 k).mp ((eq _ _).mp deg)).symm
  · intro s i j e
    let x : Fin Q := ⟨i.val,Nat.lt_of_lt_of_le i.isLt u.2.1⟩
    let y : Fin Q := ⟨(A.act s i).val,Nat.lt_of_lt_of_le (A.act s i).isLt u.2.1⟩
    have hit := ((u.2.2 s).2 x y).mpr ⟨i,A.act s i,rfl,rfl,rfl⟩
    obtain ⟨p,q,hp,hq,z⟩ := ((v.2.2 _).2 x y).mp ((eq _ _).mp hit)
    have same : p = j := Fin.ext (hp.trans e)
    rw [same] at z
    exact hq.symm.trans (congrArg Fin.val z.symm)

def Circuit.Canonical (C : Circuit a Q) :=
  ∀ n m (G : FinGroup n) (F : FinGroup m) d r (A : Action G d) (B : Action F r)
    (Y : Fin a → Fin n) (V : Fin a → Fin m) (π : Fin n → Fin m),
    C.Labels Y A → C.Labels V B → SimpleQuotients.Epi G F π → (∀ i j, π i = π j → i = j) →
    (∀ i, π (Y i) = V i) →
    d = r ∧ ∀ s (i : Fin d) (j : Fin r), i.val = j.val →
      (A.act s i).val = (B.act (π s) j).val

theorem Circuit.canonical (C : Circuit a Q) : C.Canonical :=
  fun _ _ _ _ _ _ _ _ _ _ _ left right ep => left.canonical right ep.map_mul

/-! ## Recovering canonical point labels from a covering list -/

def Circuit.Reads (C : Circuit a Q) :=
  ∀ n (G : FinGroup n) d (A : Action G d) (Y : Fin a → Fin n),
    9 ≤ d → d ≤ Q → Alternating A → Error.Covers A Y →
    ∃ N : FinBij d, C.Labels Y (rename A N)

theorem Circuit.Correct.reads (ok : C.Correct L) : C.Reads := by
  intro n G d A Y big le alt cover
  obtain ⟨ρ,reps⟩ := choose big alt cover L
  obtain ⟨N,number⟩ := reps.number
  let f : Frame L := ⟨n,d,G,A,Y,big,alt,cover,ρ,reps,N,number⟩
  exact ⟨N,rename_full alt N,le,fun s => ok ⟨f,s⟩⟩

/-- Lemma 5.6. Each output uses signed operands of length at most 20.
The last letter is the element being queried. The same numbering works
for all choices of that letter, including the original list entries. -/
theorem find_points (fit : a ≤ 2^k) (Q : Nat) :
    ∃ C : Circuit a Q, C.Small (93*k+48) ∧ C.Reads ∧ C.Canonical := by
  obtain ⟨L⟩ := Gain.pairs a a
  obtain ⟨C,len,ok⟩ := circuit fit L Q
  exact ⟨C,len,ok.reads,C.canonical⟩

theorem polynomial_list (fit : a ≤ Q^r) (bits : Q ≤ 2^k) :
    ∃ C : Circuit a Q, C.Small (93*(k*r)+48) ∧ C.Reads ∧ C.Canonical := by
  have le := Nat.le_trans fit (Nat.pow_le_pow_left bits r)
  rw [← Nat.pow_mul] at le
  exact find_points le Q

end

end SWP.Points
