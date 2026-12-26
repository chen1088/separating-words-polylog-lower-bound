import SWP.S05SimpleGroups.GateLeaf

/-! # Signed equality tests with bounded fan-in and bounded operand length -/

namespace SWP.Gate
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.Affine (gp gp_add gp_one)
variable {n m l b a r s k t Q D f u v h : Nat} {G : FinGroup n} {F : FinGroup m} {x y z : Fin m}
  {X : Fin l → Fin n} {Y : Fin a → SignedWord l} {T : Fin m → SignedWord l} {ord : Fin b → Nat}
  {M : ∀ i, FinGroup (ord i)}

section

/- A circuit unfolded at its output. Sharing does not change the depth. -/
set_option genInjectivity false in
inductive Test (l : Nat) where
  | eq (p q : SignedWord l)
  | neg (p : Test l)
  | both (p q : Test l)

def Test.yes : Test l := .eq [] []

def Test.Holds (G : FinGroup n) (X : Fin l → Fin n) : Test l → Prop
  | .eq p q => evalWord G X p = evalWord G X q
  | .neg p => ¬ Holds G X p
  | .both p q => Holds G X p ∧ Holds G X q

inductive Bounded (t : Nat) : Nat → Test l → Prop where
  | eq {h : Nat} {p q : SignedWord l} (hp : p.length ≤ t) (hq : q.length ≤ t) :
      Bounded t h (.eq p q)
  | neg {h : Nat} {p : Test l} (hp : Bounded t h p) : Bounded t (h+1) (.neg p)
  | both {h : Nat} {p q : Test l} (hp : Bounded t h p) (hq : Bounded t h q) :
      Bounded t (h+1) (.both p q)

def Pass (F : FinGroup m) (G : FinGroup n) (X : Fin l → Fin n)
    (T : Fin m → SignedWord l) (B : Test l) := Faithful F G (val G X T) ∧ B.Holds G X

def Computes (F : FinGroup m) {ord : Fin b → Nat} (M : ∀ i, FinGroup (ord i))
    (Q : Nat) (Y : Fin a → SignedWord l) (T : Fin m → SignedWord l)
    (B : Test l) (z : Fin m) (k : Nat) : Prop :=
  ∃ p : SignedWord l, p.length ≤ k ∧
    ∀ n (G : FinGroup n) (X : Fin l → Fin n), Input M Q Y G X →
      (Pass F G X T B ∧ evalWord G X p = val G X T z) ∨
      (¬Pass F G X T B ∧ evalWord G X p = G.one)

def Signal (F : FinGroup m) {ord : Fin b → Nat} (M : ∀ i, FinGroup (ord i))
    (Q : Nat) (Y : Fin a → SignedWord l) (T : Fin m → SignedWord l) (B : Test l) (k : Nat) :=
  ∃ z, z ≠ F.one ∧ Computes F M Q Y T B z k

variable {B : Test l}

theorem Computes.mono (sig : Computes F M Q Y T B z u) (le : u ≤ v) :
    Computes F M Q Y T B z v := by
  obtain ⟨p,l,h⟩ := sig
  exact ⟨p,Nat.le_trans l le,h⟩

theorem Signal.mono (sig : Signal F M Q Y T B u) (le : u ≤ v) :
    Signal F M Q Y T B v := by
  obtain ⟨z,h,c⟩ := sig
  exact ⟨z,h,c.mono le⟩

theorem Computes.word (sig : Computes F M Q Y T B z u) :
    ∃ p : SignedWord l, p.length ≤ u ∧
      ∀ n (G : FinGroup n) (X : Fin l → Fin n), Input M Q Y G X →
        (Pass F G X T B → evalWord G X p = val G X T z) ∧
        (¬Pass F G X T B → evalWord G X p = G.one) := by
  obtain ⟨p,len,h⟩ := sig
  refine ⟨p,len,fun n G X input => ?_⟩
  rcases h n G X input with ⟨e,a⟩|⟨e,a⟩
  · exact ⟨fun _ => a,fun no => (no e).elim⟩
  · exact ⟨fun yes => (e yes).elim,fun _ => a⟩

end

/-! ## One conditional nonidentity entry for an equality -/

def raw (a m Q : Nat) :=
  10*cardinal (width a m) Q^2*(1+unitPrice (width a m) Q)

theorem balanced (simple : SimpleQuotients.NonabelianSimple F) (live : z ≠ F.one)
    (table : ∀ i, (T i).length ≤ t) {xs : List (SignedWord l)}
    (pos : 0 < xs.length) (size : xs.length = cardinal (width a m) Q)
    (bound : ∀ p ∈ xs, p.length ≤ unitPrice (width a m) Q*t) :
    Root F T z xs (raw a m Q*t) := by
  obtain ⟨j,ceil,s,e,depth⟩ := KernelTests.balanced xs pos
  have base : (1+unitPrice (width a m) Q)*t = t+unitPrice (width a m) Q*t := by
    rw [Nat.add_mul,Nat.one_mul]
  have le : KernelTests.budget j ≤ 10*cardinal (width a m) Q^2 := by
    rw [← size]; exact KernelTests.quadratic ceil pos
  rw [e.symm] at bound
  obtain ⟨y,hy,p,len,h⟩ := tree simple live
    (fun i => Nat.le_trans (table i) (Nat.le_add_right _ _)) s _ _ depth
    (fun p h => Nat.le_trans (bound p h) (Nat.le_add_left _ _))
  rw [e] at h
  rw [raw,Nat.mul_assoc (10*_ ^ 2),base]
  exact ⟨y,hy,p,Nat.le_trans len (Nat.mul_le_mul_right _ le),h⟩

theorem elementary (src : Source F M Q t Y T) {p q : SignedWord l}
    (hp : p.length ≤ t) (hq : q.length ≤ t) :
    Signal F M Q Y T (.eq p q) (raw a m Q*t) := by
  obtain ⟨z,live,fam⟩ := src.anchor
  obtain ⟨xs,size,cost,works⟩ := corrections fam src.letters src.table hp hq
  have pos : 0 < xs.length := by rw [size]; exact cardinal_pos _ fam.pos
  obtain ⟨y,hy,w,len,root⟩ := balanced src.simple live src.table pos size cost
  refine ⟨y,hy,w,len,?_⟩
  intro n G X input
  rcases works n G X input with ⟨hom,eq,good⟩|⟨bad,fail⟩
  · have e := (root n G X).1 hom good
    by_cases inj : ∀ i j, val G X T i = val G X T j → i = j
    · exact .inl ⟨⟨⟨hom,inj⟩,eq⟩,e⟩
    · exact .inr ⟨fun h => inj h.1.2,e.trans (zero src.simple hom (fun h => inj h.2) y)⟩
  · exact .inr ⟨fun h => bad ⟨h.1.1,h.2⟩,(root n G X).2 fail⟩

section
variable {B C : Test l}

/-! ## Recover an arbitrary target from one conditional nonidentity entry -/

theorem Signal.target (sig : Signal F M Q Y T B u) (src : Source F M Q t Y T) (x : Fin m) :
    Computes F M Q Y T B x (m*(t+u+t)) := by
  obtain ⟨z,hz,p,len,ok⟩ := sig
  obtain ⟨w,lw,valw⟩ := Powers.cayley_short (Powers.conjugates_generate src.simple.2 hz) x
  let D := fun i => KernelTests.conjugateWord (T i) p
  have cost : ∀ i, (D i).length ≤ t+u+t := by
    intro i
    rw [← Coord.unit_cost,show D i = KernelTests.conjugateWord (T i) p from rfl,
      KernelTests.cost_conjugate KernelTests.nat_cost_laws,Coord.unit_cost,Coord.unit_cost]
    exact Nat.add_le_add (Nat.add_le_add (src.table _) len) (src.table _)
  refine ⟨CosetWords.lift D w,Nat.le_trans (CosetWords.lift_length D cost w)
    (Nat.mul_le_mul_right _ (Nat.le_trans lw (Nat.sub_le _ _))),?_⟩
  intro n G X input
  rw [CosetWords.lift_eval]
  rcases ok n G X input with ⟨pass,h⟩|⟨fail,h⟩
  · refine .inl ⟨pass,?_⟩
    have hom := pass.1.1
    have eq : ∀ i, val G X T (conjugate F i z) = evalWord G X (D i) := by
      intro i
      unfold D
      rw [KernelTests.eval_conjugate,h,hom.conj]
      rfl
    exact (CosetWords.map_eval F G _ hom (fun i => conjugate F i z) _ eq w).symm.trans
      (congrArg (val G X T) valw)
  · refine .inr ⟨fail,Powers.trivial_row (fun i => ?_) _⟩
    unfold D
    rw [KernelTests.eval_conjugate,h,conjugate_identity]

theorem Signal.negate (sig : Signal F M Q Y T B u)
    (truth : ∀ z, Computes F M Q Y T .yes z v) :
    Signal F M Q Y T (.neg B) (v+u) := by
  obtain ⟨z,hz,p,len,ok⟩ := sig
  obtain ⟨q,cost,good⟩ := truth z
  refine ⟨z,hz,diff q p,by rw [diff_len]; exact Nat.add_le_add cost len,?_⟩
  intro n G X input
  rcases good n G X input with ⟨yes,e⟩|⟨no,e⟩
  · rcases ok n G X input with ⟨passed,v⟩|⟨failed,v⟩
    · exact .inr ⟨fun h => h.2 passed.2,(diff_eval _ _ _ _).mpr (e.trans v.symm)⟩
    · refine .inl ⟨⟨yes.1,fun h => failed ⟨yes.1,h⟩⟩,?_⟩
      rw [diff,CosetWords.eval_append,CosetWords.eval_inverse,v,inv_one,G.mul_one,e]
  · have un : ¬ Faithful F G (val G X T) := fun h => no ⟨h,rfl⟩
    refine .inr ⟨fun h => un h.1,(diff_eval _ _ _ _).mpr ?_⟩
    rcases ok n G X input with ⟨h,_⟩|⟨_,a⟩
    · exact (un h.1).elim
    · exact e.trans a.symm

/-! ## One commutator per level and the factor four per layer -/

theorem Signal.both (src : Source F M Q t Y T) (p : Signal F M Q Y T B (k*t))
    (q : Signal F M Q Y T C (k*t)) : Signal F M Q Y T (.both B C) ((4*k+4)*t) := by
  obtain ⟨x,hx,w,len,ok⟩ := p
  obtain ⟨y,hy,v,cost,on⟩ := q
  obtain ⟨σ,ne⟩ := KernelTests.separating_conjugator src.simple hx hy
  refine ⟨_,ne,_,combine_cost len cost (src.table σ),?_⟩
  intro n G X input
  rcases ok n G X input with ⟨yes,e⟩|⟨no,e⟩
  · rcases on n G X input with ⟨good,h⟩|⟨bad,h⟩
    · exact .inl ⟨⟨yes.1,yes.2,good.2⟩,combine_on yes.1.1 e h σ⟩
    · exact .inr ⟨fun a => bad ⟨a.1,a.2.2⟩,combine_off _ (.inr h)⟩
  · exact .inr ⟨fun a => no ⟨a.1,a.2.1⟩,combine_off _ (.inl e)⟩

def start (a m Q : Nat) := raw a m Q + m*(raw a m Q+2)

def rate (a m Q : Nat) : Nat → Nat
  | 0 => start a m Q
  | h+1 => 4*rate a m Q h+4

theorem min_rate (a m Q h : Nat) : start a m Q ≤ rate a m Q h := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
      (Nat.le_add_right _ 4))

theorem max_rate (a m Q h : Nat) : rate a m Q h+2 ≤ (start a m Q+2)*4^h := by
  induction h with
  | zero => rw [rate,Nat.pow_zero,Nat.mul_one]
  | succ h ih =>
    rw [rate,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm (_ * 4^h),Nat.add_assoc]
    apply Nat.le_trans _ (Nat.mul_le_mul_left 4 ih)
    rw [Nat.mul_add 4]
    exact Nat.add_le_add_left (by decide) _

theorem expand (k t : Nat) : t+k*t+t = (k+2)*t := by
  rw [Nat.add_comm t,← Nat.succ_mul,← Nat.succ_mul]

theorem layer (src : Source F M Q t Y T) (bounded : Bounded t h B) :
    Signal F M Q Y T B (rate a m Q h*t) := by
  induction bounded with
  | @eq h p q hp hq =>
    exact (elementary src hp hq).mono (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.le_add_right _ _) (min_rate _ _ _ _)))
  | @neg h p _ ih =>
    have truth := (elementary src (p:=[]) (q:=[]) (Nat.zero_le _) (Nat.zero_le _)).target src
    have neg := ih.negate truth
    rw [expand,← Nat.mul_assoc,← Nat.add_mul] at neg
    apply neg.mono
    apply Nat.mul_le_mul_right
    rw [rate]
    have le := Nat.le_trans (Nat.le_add_left _ _) (min_rate a m Q h)
    apply Nat.le_trans (Nat.add_le_add_right le _)
    rw [← Nat.two_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) (Nat.le_add_right _ _)
  | both _ _ ih jh => exact Signal.both src ih jh

end

section
open Support (Action)
open SWP.Pure (Alternating)

/-! ## Order models and alternating models for arbitrary degrees -/

theorem Source.order (simple : SimpleQuotients.NonabelianSimple F)
    (pos : 0 < Q) (few : b ≤ Q) (size : ∀ i, ord i ≤ Q)
    (letters : ∀ i, (Y i).length ≤ t) (table : ∀ i, (T i).length ≤ t) :
    Source F M Q t Y T := by
  obtain ⟨x,y,ne⟩ := simple.1
  have live : x ≠ F.one := by
    intro h
    rw [h,F.mul_one,F.one_mul] at ne
    exact ne rfl
  exact ⟨simple,⟨x,live,order_family F x pos few size⟩,letters,table⟩

theorem third {A : Action F 5} (alt : Alternating A) :
    ∃ z, z ≠ F.one ∧ gp F z 3 = F.one := by
  obtain ⟨a,S,h⟩ := Cycles.list_exists alt
  let c : Cycles.Three 5 :=
    ⟨⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,by exact ⟨by decide,by decide,by decide⟩⟩
  obtain ⟨i,e⟩ := h.includeThree c
  refine ⟨S i,?_,?_⟩
  · intro bad
    have v := (e c.a).trans (Pure.cycle_a c.ok)
    rw [bad,A.one] at v
    exact c.ok.1 v
  · rw [gp_add F _ 1 2,gp_add F _ 1 1,gp_one]
    exact h.third alt i

def Natural {ord : Fin b → Nat} (M : ∀ i, FinGroup (ord i)) (Q : Nat) : Prop :=
  ∀ i, ∃ d, 5 ≤ d ∧ d ≤ Q ∧ ∃ A : Action (M i) d, Alternating A

theorem Source.natural {A : Action F 5} (alt : Alternating A)
    (pos : 0 < Q) (few : b ≤ Q) (model : Natural M Q)
    (letters : ∀ i, (Y i).length ≤ t) (table : ∀ i, (T i).length ≤ t) :
    Source F M Q t Y T := by
  obtain ⟨z,live,fix⟩ := third alt
  exact ⟨Factors.alternating_simple (by decide) alt,⟨z,live,natural_family fix pos few model⟩,
    letters,table⟩

theorem modelled_of_alternating {d : Nat} {i : Fin b}
    {A : Action G d} {B : Action (M i) d} (alt : Alternating A) (other : Alternating B) :
    Modelled M G := by
  obtain ⟨f,e⟩ := CosetWords.finite_selection (fun g h => ∀ j, B.act h j = A.act g j)
    (fun g => other.full _ (alt.even g))
  refine ⟨i,f,⟨?_,?_⟩,?_⟩
  · intro g h
    apply other.faithful
    intro j
    rw [e,A.mul,B.mul,e,e]
  · intro y
    obtain ⟨x,hx⟩ := alt.full _ (other.even y)
    exact ⟨x,other.faithful _ _ (fun j => (e x j).trans (hx j))⟩
  · intro g h eq
    exact alt.faithful _ _ (fun j => by rw [← e,eq,e])

end

/-! ## An explicit uniform exponent for the length overhead -/

def price (a m Q : Nat) := m*(start a m Q+2)

/-- For bounded operands, the word length has the form t times
a polynomial in the three input sizes times 4^h. -/
theorem conditional (src : Source F M Q t Y T) {B : Test l} (bounded : Bounded t h B)
    (x : Fin m) : Computes F M Q Y T B x (t*price a m Q*4^h) := by
  apply ((layer src bounded).target src x).mono
  rw [expand,← Nat.mul_assoc,Nat.mul_comm _ t,Nat.mul_assoc,price,
    Nat.mul_assoc m]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (max_rate _ _ _ _))

structure Bound (Q e x : Nat) : Prop where
  le : x ≤ Q^e

theorem Bound.prod {i j x y : Nat} (hx : Bound Q i x) (hy : Bound Q j y) :
    Bound Q (i+j) (x*y) := by
  constructor
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hx.le hy.le

theorem Bound.plus {i j x y : Nat} (hx : Bound Q i x) (hy : Bound Q j y) (big : 2 ≤ Q) :
    Bound Q (i+j+1) (x+y) := by
  have pos : 0 < Q := Nat.lt_of_lt_of_le (by decide) big
  constructor
  exact Enlarge.sum_bound big (Nat.le_trans hx.le (Nat.pow_le_pow_right pos (Nat.le_add_right i j)))
    (Nat.le_trans hy.le (Nat.pow_le_pow_right pos (Nat.le_add_left j i)))

theorem Bound.exp {i x : Nat} (hx : Bound Q i x) (j : Nat) : Bound Q (i*j) (x^j) := by
  constructor
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left hx.le _

theorem Bound.num {i x : Nat} (big : 2 ≤ Q) (h : x ≤ 2^i) : Bound Q i x :=
  ⟨Nat.le_trans h (Nat.pow_le_pow_left big i)⟩

def degree (s : Nat) :=
  let r := (1+s+0+1)*5+(2+2+0+1)
  let b := 1+(1+1+(r+0+1))+1
  let c := 1+(6+1)+(b+0+1)+(1+0+1)
  let v := 2+(6+1)+(2+1)
  let d := 1+(r+0+1)+(1+1+0+1)+(v+v)
  let u := (3+1+0+1)+(0+(d+4)+1)
  let f := 4+c*2+(0+u+1)
  2+(f+(2+(f+1+1))+1+1+1)

theorem polynomial (big : 2 ≤ Q) (list : a ≤ Q^s) (size : m ≤ Q^2) :
    Bound Q (degree s) (price a m Q) := by
  have one : Bound Q 0 1 := Bound.num big (by decide)
  have two : Bound Q 1 2 := Bound.num big (by decide)
  have four : Bound Q 2 4 := Bound.num big (by decide)
  have six : Bound Q 3 6 := Bound.num big (by decide)
  have ten : Bound Q 4 10 := Bound.num big (by decide)
  have thirteen : Bound Q 4 13 := Bound.num big (by decide)
  have sixty : Bound Q 6 60 := Bound.num big (by decide)
  have q : Bound Q 1 Q := ⟨Nat.le_of_eq (Nat.pow_one Q).symm⟩
  have l : Bound Q s a := ⟨list⟩
  have m' : Bound Q 2 m := ⟨size⟩
  have r := (((two.prod l).plus one big).exp 5).prod ((m'.prod m').plus one big)
  have b := q.plus ((q.prod q).prod (r.plus one big)) big
  have c := ((two.prod (sixty.prod q)).prod (b.plus one big)).prod (q.plus one big)
  have v := (four.prod (sixty.prod q)).prod (four.prod q)
  have d := ((two.prod (r.plus one big)).prod ((q.prod q).plus one big)).prod (v.prod v)
  have u := ((six.prod q).plus one big).prod (one.plus (d.prod thirteen) big)
  have f := (ten.prod (c.exp 2)).prod (one.plus u big)
  have total := m'.prod ((f.plus (m'.prod (f.plus two big)) big).plus two big)
  unfold degree price start raw unitPrice limit Enlarge.horizon cardinal walks bits width Error.count Error.stride
  dsimp only
  exact total

section
open Support (Action)
open SWP.Pure (Alternating)

/-! ## A single family representing every natural input -/

def level (i : Fin Q) := if 5 ≤ i.val+1 then i.val+1 else 5

theorem level_range (big : 5 ≤ Q) (i : Fin Q) : 5 ≤ level i ∧ level i ≤ Q := by
  unfold level
  split
  · exact ⟨by assumption,i.isLt⟩
  · exact ⟨Nat.le_refl _,big⟩

theorem level_all {d : Nat} (five : 5 ≤ d) (le : d ≤ Q) : ∃ i : Fin Q, level i = d := by
  cases d with
  | zero => exact False.elim (Nat.not_succ_le_zero _ five)
  | succ d =>
    refine ⟨⟨d,le⟩,?_⟩
    exact ite_eq_left five

theorem degrees (big : 5 ≤ Q) :
    ∃ M : ∀ i : Fin Q, FinGroup (Label.order (level i)), Natural M Q ∧
      ∀ n (G : FinGroup n) d (A : Action G d), 5 ≤ d → d ≤ Q → Alternating A → Modelled M G := by
  obtain ⟨M,h⟩ := Extract.choose (X:=fun i : Fin Q => FinGroup (Label.order (level i)))
    (fun i F => ∃ B : Action F (level i), Alternating B)
    (fun i => Gain.alternating (Nat.le_trans (by decide) (level_range big i).1))
  refine ⟨M,fun i => ⟨level i,(level_range big i).1,(level_range big i).2,h i⟩,?_⟩
  intro n G d A five le alt
  obtain ⟨i,rfl⟩ := level_all five le
  obtain ⟨B,other⟩ := h i
  exact modelled_of_alternating (M:=M) (i:=i) alt other

theorem five_order {A : Action F 5} (alt : Alternating A) : m = 60 :=
  (PowerHit.count (by decide) alt).trans (by decide)

end

/-! ## Linear dependence of the polynomial exponent on the alphabet exponent -/

private theorem shift (u v t : Nat) : u + (t + v) = t + (u+v) := by
  rw [← Nat.add_assoc,Nat.add_comm u,Nat.add_assoc]

theorem degree_eq (s : Nat) : degree s = 30*s + 251 := by
  let r := (1+s+0+1)*5+(2+2+0+1)
  let b := 1+(1+1+(r+0+1))+1
  let c := 1+(6+1)+(b+0+1)+(1+0+1)
  let v := 2+(6+1)+(2+1)
  let d := 1+(r+0+1)+(1+1+0+1)+(v+v)
  let u := (3+1+0+1)+(0+(d+4)+1)
  let f := 4+c*2+(0+u+1)
  have er : r = 5*s+15 := by
    unfold r
    rw [Nat.add_zero (1+s),Nat.add_comm 1 s,Nat.add_assoc s,Nat.mul_comm _ 5,Nat.mul_add,Nat.add_assoc (5*s)]
  have eb : b = 5*s+20 := by
    unfold b
    rw [er,Nat.add_zero,Nat.add_assoc (5*s),shift (1+1),shift 1,Nat.add_assoc]
  have ec : c = 5*s+31 := by
    unfold c
    rw [eb,Nat.add_zero,Nat.add_assoc (5*s),shift,Nat.add_assoc]
  have ed : d = 5*s+44 := by
    unfold d
    rw [er,Nat.add_zero (5*s+15),Nat.add_assoc (5*s),shift 1 _ (5*s),Nat.add_assoc (5*s),Nat.add_assoc (5*s)]
    rfl
  have eu : u = 5*s+54 := by
    unfold u
    rw [ed,Nat.zero_add,Nat.add_assoc (5*s),Nat.add_assoc (5*s),shift]
  have ef : f = 15*s+121 := by
    unfold f
    rw [ec,eu,Nat.zero_add,Nat.mul_comm _ 2,Nat.mul_add,← Nat.mul_assoc,
      shift 4 _ (2*5*s),Nat.add_assoc (5*s),Nat.add_assoc (2*5*s),shift (4+2*31),← Nat.add_assoc (2*5*s),
      ← Nat.add_mul]
  have sub : 2+(f+1+1) = 15*s+125 := by
    rw [ef,Nat.add_assoc (15*s),Nat.add_assoc (15*s),shift 2]
  have both : f+(2+(f+1+1)) = 30*s+246 := by
    rw [sub,ef,Nat.add_assoc (15*s),shift 121,← Nat.add_assoc (15*s),← Nat.add_mul]
  change 2+(f+(2+(f+1+1))+1+1+1) = _
  rw [both,Nat.add_assoc (30*s),Nat.add_assoc (30*s),Nat.add_assoc (30*s),shift 2]

theorem uniform (src : Source F M Q t Y T) (big : 2 ≤ Q)
    (list : a ≤ Q^s) (size : m ≤ Q^2) {B : Test l} (bounded : Bounded t h B) (x : Fin m) :
    Computes F M Q Y T B x (t*Q^(30*s+251)*4^h) := by
  have le := (polynomial big list size).le
  rw [degree_eq] at le
  exact (conditional src bounded x).mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))

end SWP.Gate
