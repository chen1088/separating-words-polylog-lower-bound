import SWP.S08OrbitComparisons.Classical.ClassicalPowersCycle
import SWP.S06FactorActions.Models.ClassicalSampling
import SWP.S08OrbitComparisons.Classical.ReadingInterval

/-! # A one-factor reading gives the required interval of conjugates -/

namespace SWP.ClassicalData
open SWP.PositiveWalk SWP.Counting
open SWP.Affine (gp gp_add gp_one)
open SWP.Outer (Auto)
open SWP.ClassicalReader (Cap)
open SWP.ReadingInterval (Spells)
variable {a b c d e f h k l m n p q r t u v w : Nat} {T : FinGroup m} {θ : Fin m → Fin m}
  {S : Fin a → Fin m} {x y z : Fin n}

section
open SWP.ReadingShift (Vector Automorphism Reading)
open SWP.Interval (power ordered B)
open SWP.ReadingInterval (product)

def inner (T : FinGroup m) (g : Fin m) (x : Vector m 1) : Vector m 1 :=
  fun i => conjugate T g (x i)

theorem auto (T : FinGroup m) (g) : Automorphism T (inner T g) := by
  refine ⟨fun _ _ _ => conjugate_product _ _ _ _,
    fun _ _ p i => congrArg (conjugate T g) (p i),inner T (T.inv g),?_,?_⟩
  · intro x i
    unfold inner
    rw [← conjugate_mul,T.mul_inv,conjugate_one]
  intro x i
  unfold inner
  rw [← conjugate_mul,T.inv_mul,conjugate_one]

theorem reading (T : FinGroup m) (x) :
    Reading T id 1 (fun i z => B T i z x) := by
  let u : Fin 1 := ⟨0,by decide⟩
  refine ⟨1,Nat.le_refl _,u,u,inner T x,auto T _,fun i => inner T (power T x i),
    fun _ => auto T _,?_,?_⟩
  · intro i y j
    change conjugate T (power T x (i+1)) (y j) = _
    rw [Interval.power_add,conjugate_mul]
    rfl
  intro i z
  change B T i z x = conjugate T (power T x i) (if u = u then z else T.one)
  rw [ite_eq_left (Eq.refl u)]
  rfl

theorem evaluate (T : FinGroup m) (x) (i) (c : Fin b → Fin m) :
    ordered T i b c x = product T i (fun j z => B T j z x) b c := by
  induction b with
  | zero => rfl
  | succ b ih => rw [ordered,product,ih]

theorem prescribe {Y : Fin a → Fin m → Prop}
    (contains : ∀ i, Y i (S i)) (moves : ∀ i, Spells T (Y i) 1 b) :
    Mixed.Prescribe T S b := by
  intro i j z
  obtain ⟨w,_,h⟩ := moves z b (Nat.le_refl _) i j _ (contains z)
  exact ⟨w,fun x => (evaluate T x i w).trans (h _ (reading T x))⟩

end

section
open SWP.ClassicalReader (Stable Contains Width)
open SWP.SimultaneousLinear (conjugates)

/-! ## Positive spellings and a return length just above the threshold -/

structure Alphabet (T : FinGroup m) (S : Fin a → Fin m) (p : Nat) : Prop where
  distinct : ∀ i j, S i = S j → i = j
  unit : ∃ i, S i = T.one
  closed : Mixed.Closed T S
  normal : Stable T S
  contains : Contains T S
  comm : ∀ i, ∃ j k, SimpleQuotients.comm T (S j) (S k) = S i
  period : ∀ i, gp T (S i) p = T.one

theorem positive (cls : Contains T S) (cost : Width T w) (x) :
    ∃ v : PositiveWord a, v.length ≤ w ∧ evalPositive T S v = x := by
  obtain ⟨z,ne,cover⟩ := cls
  obtain ⟨l,le,rfl⟩ := cost _ ne x
  suffices ∃ v : PositiveWord a, v.length = l.length ∧ evalPositive T S v = conjugates T z l by
    obtain ⟨v,len,h⟩ := this
    exact ⟨v,Nat.le_trans (Nat.le_of_eq len) le,h⟩
  clear le
  induction l with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons y ys ih =>
    obtain ⟨v,len,h⟩ := ih
    obtain ⟨i,e⟩ := cover y
    exact ⟨i::v,congrArg Nat.succ len,by rw [evalPositive,h,e,conjugates]⟩

theorem returns (f : ∀ i, gp T (S i) p = T.one) (pos : 0 < p) (big : p+1 ≤ k) :
    ∃ b, k ≤ b ∧ b ≤ 2*k ∧ ∀ i, gp T (S i) b = S i := by
  obtain ⟨j,t,e,lt⟩ := Affine.remainder pos k
  have le : p*j ≤ k := by rw [e]; exact Nat.le_add_right _ _
  refine ⟨p*(j+1)+1,?_,?_,?_⟩
  · rw [Nat.mul_succ]
    exact Nat.le_trans (Nat.le_of_eq e)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt lt) _) (Nat.le_succ _))
  · rw [Nat.mul_succ,Nat.add_assoc,Nat.two_mul]
    exact Nat.add_le_add le big
  intro i
  rw [gp_add,ClassicalSampling.kills (f i),gp_one,T.one_mul]

end

section
open SWP.SimultaneousLinear (ClassWidth)

/-! ## One threshold works for all the reader-data requirements -/

theorem below (hq : 2 ≤ q) (le : u ≤ v) (bound : Cap q r u a) : Cap q r v a :=
  Nat.le_trans bound (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hq)
    (Nat.mul_le_mul_right _ le))

def budget (c v w h) := (v+3)+c+w+(1+(w+h))

theorem data (alpha : Alphabet T S p) (simple : SimpleQuotients.NonabelianSimple T)
    (hp : 2 ≤ p) (pq : p ≤ q) (hr : 0 < r) (order : m ≤ q^(r*r))
    (cls : ClassWidth v) (labels : Cap q r c a)
    {W : Mixed.Word a} (reader : Mixed.Reader T S W) (cost : Cap q r w W.length)
    (move : Mixed.Prescribe T S l) (span : Cap q r h l) :
    Mixed.Data T S (q^(budget c v w h*r)) := by
  have hq := Nat.le_trans hp pq
  have grow : v+3 ≤ budget c v w h :=
    Nat.le_trans (Nat.le_add_right _ c) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have three : 3 ≤ budget c v w h := Nat.le_trans (Nat.le_add_left _ _) grow
  have ac : c ≤ budget c v w h :=
    Nat.le_trans (Nat.le_add_left _ (v+3)) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have wc : w ≤ budget c v w h := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have tc : 1+(w+h) ≤ budget c v w h := Nat.le_add_left _ _
  have ret := below hq (Nat.le_trans (by decide : 2 ≤ 3) three)
    (((Cap.base hr hq).mono pq).add (Cap.one q r) hr hq)
  have len := below hq wc cost
  have wid := below hq grow (ClassicalReader.width_cap (v:=v) hr hq (Nat.le_refl q))
  have bits := below hq three ((Cap.base hr hq).mul ((Cap.rank hq).mul (Cap.rank hq)))
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp
  have qle := Nat.le_of_lt (Nat.lt_two_pow_self (n:=q))
  have lg := Nat.le_trans order (Nat.pow_le_pow_left qle _)
  rw [← Nat.pow_mul] at lg
  refine ⟨alpha.distinct,alpha.unit,alpha.closed,fun x i => alpha.normal i x,
    Nat.le_trans hp (Nat.le_trans (Nat.le_succ p) ret),
    Nat.le_trans lg (Nat.pow_le_pow_right (by decide) bits),below hq ac labels,?_,
    alpha.comm,⟨W,len,reader⟩,?_,returns alpha.period pos ret⟩
  · intro x
    obtain ⟨z,zl,e⟩ := positive alpha.contains (cls T simple _ lg) x
    exact ⟨z,Nat.le_trans zl wid,e⟩
  intro b big
  exact Mixed.mixed alpha.closed move reader
    (Nat.le_trans (below hq tc ((cost.mul span).add (Cap.one q r) hr hq)) big)

end

section
open SWP.Pairing (Vec Mat Space Same Ambient Elementary Copy Prime prime Full Volume
  Compatible Isometry SolubleOver Kind Fixed move at_row away block unit)
open SWP.SimultaneousLinear (numeral)
variable {R : Type} [Field R] {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}
  {τ : Fin l → Fin m} {g f : Fin l} {i j : Fin 64} {t₀ : R}

/-! ## Paired prime-field transvections have the required period -/

theorem move_zero (i j : Fin 64) (x : Vec R 64) (k) : move i j 0 x k = x k := by
  by_cases h : k = i
  · rw [h,at_row,zero_mul,add_zero]
  rw [away h]

theorem identity (A : Ambient F R 64 e) (i j) : Elementary A i j 0 F.one := by
  intro x
  apply (A.one _).trans
  unfold block
  rw [LinearBlock.neg_zero]
  exact ⟨fun k => (move_zero i j _ k).symm,fun k => (move_zero j i _ k).symm,fun _ => rfl⟩

theorem step (ne : i ≠ j) (t : R) (x : Vec R 64) (p k) :
    move i j t (move i j (numeral R p*t) x) k = move i j (numeral R (p+1)*t) x k := by
  by_cases h : k = i
  · rw [h,at_row,at_row,at_row,away (Ne.symm ne),numeral,add_mul,one_mul,add_mul,add_assoc]
  rw [away h,away h,away h]

def repeated (i j : Fin 64) (t : R) (p : Nat) (u : Space R 64 e) : Space R 64 e :=
  ⟨move i j (numeral R p*t) u.x,move j i (numeral R p*(-t)) u.y,u.rest⟩

theorem repeated_zero (i j : Fin 64) (t : R) (hz : numeral R p = 0) (u : Space R 64 e) :
    Same (repeated i j t p u) u := by
  unfold repeated
  rw [hz,zero_mul,zero_mul]
  exact ⟨move_zero _ _ _,move_zero _ _ _,fun _ => rfl⟩

theorem action (a : Elementary A i j t₀ g) (ne : i ≠ j) (u) (p) :
    Same (A.act (gp F g p) u) (repeated i j t₀ p u) := by
  induction p with
  | zero => exact (A.one _).trans (repeated_zero _ _ _ (p:=0) rfl _).symm
  | succ p ih =>
    rw [Nat.add_comm p 1,gp_add,gp_one,Nat.add_comm 1 p]
    apply (A.mul _ _ _).trans
    apply (a _).trans
    apply (Pairing.block_congr i j t₀ ih).trans
    exact ⟨step ne _ _ _,step (Ne.symm ne) _ _ _,fun _ => rfl⟩

theorem period (a : Elementary A i j t₀ g) (ne : i ≠ j) (hz : numeral R p = 0) :
    gp F g p = F.one := by
  apply A.faithful
  intro u
  exact (action a ne u _).trans ((repeated_zero _ _ _ hz _).trans (A.one _).symm)

end

section
open SWP.Pairing (Vec Mat Space Same Ambient Elementary Copy prime Full Volume Compatible
  Isometry SolubleOver Kind Fixed move at_row away block unit)
open SWP.SimultaneousLinear (numeral)
variable {R : Type} [Field R] {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}
  {τ : Fin l → Fin m} {g f : Fin l} {i j : Fin 64} {t₀ : R}
variable {Δ : Mat R 64 → R} {σ : R → R} {kind : Kind} {form : Vec R e → Vec R e → R}

/-! ## The list of paired elementary probes and their automorphic images -/

/-- The parameter zero is allowed in the elementary matrix, so that
the very same description includes the identity. -/
def Atom (A : Ambient F R 64 e) (g : Fin l) :=
  ∃ i j t, i ≠ j ∧ Pairing.Prime t ∧ Elementary A i j t g

structure Listing (A : Ambient F R 64 e) (T : FinGroup m) (τ : Fin l → Fin m)
    (S : Fin a → Fin m) : Prop where
  inj : ∀ i j, S i = S j → i = j
  src : ∀ i, ∃ g θ, Atom A g ∧ Auto T θ ∧ θ (τ g) = S i
  all : ∀ g θ, Atom A g → Auto T θ → ∃ i, S i = θ (τ g)

def first : Fin 64 := ⟨0,by decide⟩
def second : Fin 64 := ⟨1,by decide⟩

theorem atom_one (A : Ambient F R 64 e) : Atom A F.one :=
  ⟨first,second,0,by decide,(prime R).zero,identity A first second⟩

theorem Atom.copy (a : Atom A g) : Copy A Pairing.Prime g := by
  obtain ⟨i,j,t,ne,h,p⟩ := a
  exact Pairing.generated _ _ _ _ _ _ ne h p

theorem Atom.inverse (a : Atom A g) : Atom A (F.inv g) := by
  obtain ⟨i,j,t,ne,h,p⟩ := a
  exact ⟨i,j,-t,ne,(prime R).neg h,p.inverse ne⟩

theorem Atom.period (a : Atom A g) (hz : numeral R p = 0) : gp F g p = F.one := by
  obtain ⟨_,_,_,ne,_,e⟩ := a
  exact ClassicalData.period e ne hz

theorem Atom.commutator (full : Full A) (a : Atom A g) :
    ∃ x y, Atom A x ∧ Atom A y ∧ SimpleQuotients.comm F x y = g := by
  obtain ⟨i,k,t,ne,h,p⟩ := a
  obtain ⟨j,d⟩ := Pairing.third (by decide : 3 ≤ 64) ne
  obtain ⟨x,u⟩ := full.available Pairing.Prime i j d.ij t h
  obtain ⟨y,v⟩ := full.available Pairing.Prime j k d.jl 1 (prime R).one
  exact ⟨x,y,⟨i,j,t,d.ij,h,u⟩,⟨j,k,1,d.jl,(prime R).one,v⟩,Pairing.Elementary.comm d u v p⟩

theorem Atom.inside [DecidableEq R] (a : Atom A g) (full : Full A) (det : Volume Δ)
    (rest : Compatible form) (law : kind = .unitary → Fixed σ 1)
    (chain : SolubleOver F L (Isometry A kind σ form)) : L g :=
  (Pairing.classical_embedding full det rest law chain).2 _ (a.copy.special (prime R) det)

/-! ## A nontrivial conjugacy class in the list -/

theorem inner_auto (T : FinGroup m) (u) : Auto T (conjugate T u) := by
  have e (u x : Fin m) : conjugate T (T.inv u) (conjugate T u x) = x := by
    rw [← conjugate_mul,T.inv_mul,conjugate_one]
  refine ⟨conjugate_product _ _,?_,?_⟩
  · intro x y eq
    exact (e u x).symm.trans ((congrArg (conjugate T (T.inv u)) eq).trans (e u y))
  intro x
  exact ⟨conjugate T (T.inv u) x,by rw [← conjugate_mul,T.mul_inv,conjugate_one]⟩

theorem Listing.stable (w : Listing A T τ S) : ClassicalReader.Stable T S := by
  intro i x
  obtain ⟨g,f,a,b,e⟩ := w.src i
  rw [← e]
  exact w.all g _ a (Readings.comp (inner_auto _ x) b)

theorem active (a : Elementary A i j 1 g) : g ≠ F.one := by
  intro p
  let u : Space R 64 e := ⟨unit j,fun _ => 0,fun _ => 0⟩
  have h : (A.act g u).x i = move i j 1 (unit j) i := (a u).x i
  rw [at_row,Pairing.unit_eq,one_mul,p,(A.one _).x i] at h
  change unit (R:=R) j i = unit j i + 1 at h
  exact zero_ne_one (add_left_cancel ((add_zero _).trans h))

theorem Listing.contains (w : Listing A T τ S) (full : Full A) (pos : 0 < e)
    (proj : Offered.Projection A L T τ) (inside : ∀ g, Atom A g → L g) :
    ClassicalReader.Contains T S := by
  have ne : first ≠ second := by decide
  obtain ⟨g,h⟩ := full.available Pairing.Prime first second ne 1 (prime R).one
  have a : Atom A g := ⟨first,second,1,ne,(prime R).one,h⟩
  have c : Offered.Moved F (Copy A Pairing.Prime) F.one g := ⟨g,a.copy,conjugate_one _ _⟩
  exact ⟨τ g,fun p => active h (proj.trivial pos c (inside g a) p),
    fun x => w.all _ _ a (inner_auto T x)⟩

end

section
open SWP.Pairing (Vec Mat Space Same Ambient Elementary Copy Prime prime Full Volume
  Compatible Isometry SolubleOver Kind Fixed move at_row away block unit)
open SWP.SimultaneousLinear (numeral)
variable {R : Type} [Field R] {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}
  {τ : Fin l → Fin m} {g f : Fin l} {i j : Fin 64} {t₀ : R}
variable {Δ : Mat R 64 → R} {σ : R → R} {kind : Kind} {form : Vec R e → Vec R e → R}

/-! ## Inverse closure, commutators and the common characteristic period -/

theorem through (ep : Onto F L T τ) (aut : Auto T θ) :
    Section.Hom F L T (fun g => θ (τ g)) := by
  intro x y hx hy
  exact (congrArg θ (ep.mul x y hx hy)).trans (aut.mul _ _)

theorem Listing.alphabet (w : Listing A T τ S) (full : Full A) (pos : 0 < e)
    (proj : Offered.Projection A L T τ) (inside : ∀ g, Atom A g → L g)
    (zero : numeral R p = 0) : Alphabet T S p := by
  refine ⟨w.inj,?_,?_,w.stable,w.contains full pos proj inside,?_,?_⟩
  · obtain ⟨i,h⟩ := w.all _ _ (atom_one A) (Readings.id_auto T)
    exact ⟨i,h.trans ((through proj.ep (Readings.id_auto T)).one proj.group)⟩
  · intro i
    obtain ⟨g,f,a,b,e⟩ := w.src i
    obtain ⟨j,h⟩ := w.all _ _ a.inverse b
    exact ⟨j,h.trans (((through proj.ep b).inv proj.group (inside g a)).trans
      (congrArg T.inv e))⟩
  · intro i
    obtain ⟨g,f,a,b,e⟩ := w.src i
    obtain ⟨x,y,hx,hy,p⟩ := a.commutator full
    obtain ⟨j,h⟩ := w.all _ _ hx b
    obtain ⟨k,l⟩ := w.all _ _ hy b
    refine ⟨j,k,?_⟩
    rw [h,l]
    exact (Schedule.comm_map proj.group (through proj.ep b) (inside _ hx)
      (inside _ hy)).symm.trans ((congrArg (fun u => f (τ u)) p).trans e)
  intro i
  obtain ⟨g,f,a,b,e⟩ := w.src i
  rw [← e]
  have t := through proj.ep b
  exact (ClassicalSampling.power_map proj.group t (inside g a) p).symm.trans
    ((congrArg (fun u => f (τ u)) (a.period zero)).trans (t.one proj.group))

/-! ## A quarter turn in the embedded prime-field copy -/

structure Turn (A : Ambient F R 64 e) (g : Fin l) (i j : Fin 64) : Prop where
  left : ∀ u, (A.act g u).x i = u.x j
  right : ∀ u, (A.act g u).x j = -u.x i
  away : ∀ u k, k ≠ i → k ≠ j → (A.act g u).x k = u.x k

theorem cancel (x y : R) : y + -(x+y) = -x := by
  apply add_left_cancel (a:=x)
  rw [← add_assoc,add_neg_cancel,add_neg_cancel]

theorem turn (ne : i ≠ j) (a : Elementary A i j 1 g) (b : Elementary A j i (-1) f) :
    Turn A (F.mul g (F.mul f g)) i j := by
  have eq (u) (k) : (A.act (F.mul g (F.mul f g)) u).x k =
      move i j 1 (move j i (-1) (move i j 1 u.x)) k := by
    have h := (A.mul f g u).trans ((b _).trans (Pairing.block_congr _ _ _ (a _)))
    exact ((A.mul _ _ u).trans ((a _).trans (Pairing.block_congr _ _ _ h))).x k
  constructor
  · intro u
    rw [eq,at_row,away ne,at_row,at_row,away (Ne.symm ne),at_row,neg_mul,one_mul,one_mul,
      one_mul,cancel,add_right_comm,add_neg_cancel,zero_add]
  · intro u
    rw [eq,away (Ne.symm ne),at_row,away (Ne.symm ne),at_row,neg_mul,one_mul,one_mul,cancel]
  intro u k ki kj
  rw [eq,away ki,away kj,away ki]

theorem Turn.ne (a : Turn A g i j) (ne : i ≠ j) : g ≠ F.one := by
  intro h
  let u : Space R 64 e := ⟨unit j,fun _ => 0,fun _ => 0⟩
  have e := a.left u
  rw [h,(A.one u).x i] at e
  change unit (R:=R) j i = unit j j at e
  rw [Pairing.unit_ne ne,Pairing.unit_eq] at e
  exact zero_ne_one e

end

section
open SWP.Pairing (Vec Mat Space Same Ambient Elementary Copy prime Full Volume Compatible
  Isometry SolubleOver Kind Fixed move at_row away block unit)
open SWP.SimultaneousLinear (numeral)
variable {R : Type} [Field R] {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}
  {τ : Fin l → Fin m} {g f : Fin l} {i j : Fin 64} {t₀ : R}
variable {Δ : Mat R 64 → R} {σ : R → R} {kind : Kind} {form : Vec R e → Vec R e → R}

/-! ## An involution in every characteristic obtained from a quarter turn -/

theorem Turn.fourth (a : Turn A g i j) (mem : Copy A Pairing.Prime g) (det : Volume Δ) :
    F.mul (F.mul g g) (F.mul g g) = F.one := by
  let t := F.mul g g
  have c := Pairing.subgroup A Pairing.Prime
  have k := c.2.1 _ _ mem mem
  obtain ⟨M,b,_,_⟩ := Pairing.Copy.special (c.2.1 _ _ k k) (prime R) det
  have x (u) : (A.act t u).x i = -u.x i :=
    ((A.mul g g u).x i).trans ((a.left _).trans (a.right _))
  have y (u) : (A.act t u).x j = -u.x j := by
    unfold t
    rw [(A.mul _ _ _).x j,a.right,a.left]
  have z (u) (l) (li : l ≠ i) (lj : l ≠ j) : (A.act t u).x l = u.x l :=
    ((A.mul g g u).x l).trans ((a.away _ l li lj).trans (a.away _ l li lj))
  apply b.identity
  intro l j'
  let u : Space R 64 e := ⟨unit j',fun _ => 0,fun _ => 0⟩
  have e : M l j' = (A.act (F.mul t t) u).x l :=
    (Pairing.dot_unit _ j').symm.trans (b.first u l).symm
  rw [e,(A.mul t t u).x l]
  change _ = u.x l
  by_cases li : l = i
  · rw [li,x,x,neg_neg]
  by_cases lj : l = j
  · rw [lj,y,y,neg_neg]
  rw [z _ l li lj,z _ l li lj]

theorem involution (full : Full A) (det : Volume Δ) :
    ∃ g, Copy A Pairing.Prime g ∧ g ≠ F.one ∧ F.mul g g = F.one := by
  have ne : first ≠ second := by decide
  obtain ⟨x,a⟩ := full.available Pairing.Prime _ _ ne 1 (prime R).one
  obtain ⟨y,b⟩ := full.available Pairing.Prime _ _ (Ne.symm ne) (-1) ((prime R).neg (prime R).one)
  have h := Pairing.generated A Pairing.Prime _ _ _ _ ne (prime R).one a
  have k := Pairing.generated A Pairing.Prime _ _ _ _ (Ne.symm ne) ((prime R).neg (prime R).one) b
  have c := Pairing.subgroup A Pairing.Prime
  let g := F.mul x (F.mul y x)
  have u : Copy A Pairing.Prime g := c.2.1 _ _ h (c.2.1 _ _ k h)
  have t := turn ne a b
  by_cases p : F.mul g g = F.one
  · exact ⟨g,u,t.ne ne,p⟩
  exact ⟨_,c.2.1 _ _ u u,p,t.fourth u det⟩

end

end SWP.ClassicalData
