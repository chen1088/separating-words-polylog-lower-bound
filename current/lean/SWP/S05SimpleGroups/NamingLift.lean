import SWP.S05SimpleGroups.Readout

/-! # Combining a family of signed words with at most one active position -/

namespace SWP.Naming
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.Wires (Wire Env)
open SWP.Gate (Test Bounded val Faithful Modelled)
open SWP.Readout (Covers Models Plan First pull letter)
open SWP.Support (Action Even)
open SWP.Pure (Alternating)
open SWP.Cycles (Three)
variable {n m d b a k r h l t u v Q j N : Nat} {G : FinGroup n} {F : FinGroup m}
  {Y : Fin a → Fin n} {T : Fin m → SignedWord a} {X : Fin l → Fin n} {ord : Fin b → Nat}
  {M : ∀ i, FinGroup (ord i)} {B : Test l} {D : Fin a → SignedWord l} {A : Action G d}

def join : (k : Nat) → (Fin k → SignedWord l) → SignedWord l
  | 0, _ => []
  | k+1, f => join k (fun i => f i.castSucc) ++ f (Fin.last k)

theorem cost {f : Fin k → SignedWord l} (le : ∀ i, (f i).length ≤ u) :
    (join k f).length ≤ k*u := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [join,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i => le i.castSucc)) (le _)

theorem off {f : Fin k → SignedWord l} (e : ∀ i, evalWord G X (f i) = G.one) :
    evalWord G X (join k f) = G.one := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [join,CosetWords.eval_append,ih (fun i => e i.castSucc),e,G.mul_one]

theorem single {f : Fin k → SignedWord l} (p : Fin k)
    (e : ∀ i, i ≠ p → evalWord G X (f i) = G.one) :
    evalWord G X (join k f) = evalWord G X (f p) := by
  induction k with
  | zero => exact Fin.elim0 p
  | succ k ih =>
    rw [join,CosetWords.eval_append]
    have apart (i : Fin k) : i.castSucc ≠ Fin.last k :=
      fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
    rcases Coord.split p with rfl|⟨p,rfl⟩
    · rw [off (fun i => e i.castSucc (apart i)),G.one_mul]
    · rw [e _ (Ne.symm (apart p)),G.mul_one]
      exact ih p (fun i h => e i.castSucc (fun v => h (Fin.ext (congrArg (@Fin.val (k+1)) v))))

/-! ## Attaching an enabling bit to a tested table -/

def table (D : Fin a → SignedWord l) (T : Fin m → SignedWord a) :=
  fun f => CosetWords.lift D (T f)

theorem table_length (letters : ∀ i, (D i).length ≤ 1) (size : ∀ i, (T i).length ≤ u)
    (i) : (table D T i).length ≤ u := by
  have le := CosetWords.lift_length D letters (T i)
  rw [Nat.mul_one] at le
  exact Nat.le_trans le (size i)

theorem table_value (D : Fin a → SignedWord l) (T : Fin m → SignedWord a)
    (G : FinGroup n) (X : Fin l → Fin n) (f) :
    val G X (table D T) f = val G (val G X D) T f := CosetWords.lift_eval _ _ _ _

theorem table_hom (F : FinGroup m) (T : Fin m → SignedWord a) (D : Fin a → SignedWord l)
    (G : FinGroup n) (X : Fin l → Fin n) :
    Faithful F G (val G X (table D T)) ↔ Faithful F G (val G (val G X D) T) := by
  have e := table_value D T G X
  constructor
  · rintro ⟨hom,inj⟩
    exact ⟨fun f g => by rw [← e,← e,← e,hom],fun i j h => inj i j (by rw [e,e,h])⟩
  · rintro ⟨hom,inj⟩
    exact ⟨fun f g => by rw [e,e,e,hom],fun i j h => inj i j (by rw [← e,← e,h])⟩

def guard (D : Fin a → SignedWord l) (B : Test l) (E : Test a) :=
  Test.both B (pull D E)

theorem guarded {E : Test a} (letters : ∀ i, (D i).length ≤ 1)
    (test : Bounded t h B) (sel : Bounded u k E) :
    Bounded (t+u) (h+k+1) (guard D B E) :=
  .both (Wires.raise_depth (Wires.raise_cost test (Nat.le_add_right _ _)) (Nat.le_add_right _ _))
    (Wires.raise_depth (Wires.raise_cost (Readout.pull_one sel letters) (Nat.le_add_left _ _))
      (Nat.le_add_left _ _))

theorem pass {E : Test a} {Pred : Env a → Prop} (eq : ∀ e : Env a, e.TrueAt E ↔ Pred e)
    (ok : ∀ e, Pred e → Readout.faithful F T e) :
    Gate.Pass F G X (table D T) (guard D B E) ↔
      B.Holds G X ∧ Pred ⟨n,G,val G X D⟩ := by
  let y : Env a := ⟨n,G,val G X D⟩
  have iff := (Readout.pull_eval (D:=D) (G:=G) (X:=X) (Y:=val G X D)
    (fun _ => rfl) E).trans (eq y)
  exact ⟨fun e => ⟨e.2.1,iff.mp e.2.2⟩,fun h =>
    ⟨(table_hom _ _ _ _ _).mpr (ok y h.2),h.1,iff.mpr h.2⟩⟩

/-! ## Gating each trial of the order reader -/

def orderCost (r Q t h k : Nat) := (t+(Q+Q))*Q^(30*r+251)*4^(h+Readout.pickDepth k+1)

def Trial (P : Plan M a Q) (D : Fin a → SignedWord l) (B : Test l)
    (z : ∀ i, Fin (ord i)) (o : Fin (b*(a*a))) (w : SignedWord l) : Prop :=
  ∀ n (G : FinGroup n) (X : Fin l → Fin n), Modelled M G →
    SimpleQuotients.NonabelianSimple G → n ≤ Q → Covers (val G X D) →
    let p := B.Holds G X ∧ First P.Hit o ⟨n,G,val G X D⟩
    (p → evalWord G X w = val G (val G X D) (P.table o) (z (P.index o))) ∧
    (¬p → evalWord G X w = G.one)

theorem order_trial (P : Plan M a Q) (src : Models M Q) (bits : Q ≤ 2^k)
    (fit : a ≤ 2^k) (big : 2 ≤ Q) (list : a ≤ Q^r)
    (simple : ∀ i, SimpleQuotients.NonabelianSimple (M i)) (letters : ∀ i, (D i).length ≤ 1)
    (test : Bounded t h B) (z : ∀ i, Fin (ord i)) (o) :
    ∃ w, w.length ≤ orderCost r Q t h k ∧ Trial P D B z o w := by
  obtain ⟨E,sel,eq⟩ := P.pick src bits fit o
  have le : Q ≤ t+(Q+Q) :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have small (i) := Nat.le_trans (letters i) (Nat.le_trans src.pos le)
  have short (i) := Nat.le_trans (table_length letters (P.short o) i) le
  obtain ⟨w,len,correct⟩ := Gate.order M big src.few src.size (simple (P.index o))
    (src.size _) list small short (guarded letters test sel) (z (P.index o))
  refine ⟨w,len,?_⟩
  intro n G X model nonab size cover
  have iff := pass (B:=B) (G:=G) (X:=X) (D:=D) (F:=M (P.index o)) (T:=P.table o)
    (Pred:=First P.Hit o) eq (fun _ e => e.1.1)
  obtain ⟨yes,no⟩ := correct n G X model nonab size cover
  exact ⟨fun e => (yes (iff.mpr e)).trans (table_value _ _ _ _ _),
    fun e => no (fun p => e (iff.mp p))⟩

section

/-! ## Canonical conditional names in the order setting -/

theorem size_of (src : Models M Q) (model : Modelled M G) : n ≤ Q := by
  obtain ⟨i,π,_,inj⟩ := model
  have h := Section.card_inj (H:=fun _ => True) (B:=fun _ => True) π
    (fun _ _ => trivial) (fun x y _ _ => inj x y)
  rw [card_full (fun _ => trivial),card_full (fun _ => trivial)] at h
  exact Nat.le_trans h (src.size i)

variable {C : Readout.Circuit a b Q}

theorem label_eq {i j : Fin b} {π : Fin n → Fin (ord i)} {σ : Fin n → Fin (ord j)}
    (left : C.Labels M G Y i π) (right : C.Labels M G Y j σ)
    (z : ∀ i, Fin (ord i)) {x} (eq : π x = z i) : σ x = z j := by
  obtain ⟨rfl,same⟩ := left.canonical right (φ:=id) (fun _ _ => rfl)
    (fun _ _ h => h) (fun _ => rfl)
  exact (Fin.ext (same x)).symm.trans eq

def OrderName (C : Readout.Circuit a b Q) (M : ∀ i, FinGroup (ord i))
    (D : Fin a → SignedWord l) (B : Test l) (z : ∀ i, Fin (ord i)) (w : SignedWord l) :=
  ∀ n (G : FinGroup n) (X : Fin l → Fin n), Modelled M G → SimpleQuotients.NonabelianSimple G →
    Covers (val G X D) → ∀ i π, C.Labels M G (val G X D) i π →
      (B.Holds G X → π (evalWord G X w) = z i) ∧
      (¬B.Holds G X → evalWord G X w = G.one)

theorem order_word {P : Plan M a Q} (correct : C.Correct P)
    (src : Models M Q) (bits : Q ≤ 2^k) (fit : a ≤ 2^k)
    (big : 2 ≤ Q) (list : a ≤ Q^r) (simple : ∀ i, SimpleQuotients.NonabelianSimple (M i))
    (letters : ∀ i, (D i).length ≤ 1) (test : Bounded t h B) (z : ∀ i, Fin (ord i)) :
    ∃ w, w.length ≤ b*(a*a)*orderCost r Q t h k ∧ OrderName C M D B z w := by
  obtain ⟨f,hf⟩ := CosetWords.finite_selection _ (order_trial P src bits fit big list simple
    letters test z)
  refine ⟨_,cost (fun i => (hf i).1),?_⟩
  intro n G X model nonab cover i π labels
  have atPos (p) := (hf p).2 n G X model nonab (size_of src model) cover
  constructor
  · intro e
    obtain ⟨o,hit⟩ := P.winner src bits fit model cover
    obtain ⟨σ,read,back⟩ := correct.labels src cover hit
    have other (p) (neq : p ≠ o) := (atPos p).2 (fun win => neq (win.2.unique hit))
    rw [single o other,(atPos o).1 ⟨e,hit⟩]
    exact label_eq read labels z (back _)
  · intro e
    exact off (fun p => (atPos p).2 (fun win => e win.1))

end

section

/-! ## Extending the action on five selected points by the identity -/

set_option genInjectivity false in
structure Emb (d : Nat) where
  map : Fin 5 → Fin d
  inj : ∀ i j, map i = map j → i = j

variable (E : Emb d)

def Emb.image (c : Three 5) : Three d :=
  ⟨E.map c.a,E.map c.b,E.map c.c,
    fun h => c.ok.1 (E.inj _ _ h),fun h => c.ok.2.1 (E.inj _ _ h),
    fun h => c.ok.2.2 (E.inj _ _ h)⟩

theorem Emb.moves (c : Three 5) (i) : (E.image c).act (E.map i) = E.map (c.act i) := by
  by_cases a : i = c.a
  · subst i
    exact (Pure.cycle_a (E.image c).ok).trans (congrArg E.map (Pure.cycle_a c.ok).symm)
  by_cases b : i = c.b
  · subst i
    exact (Pure.cycle_b _ _ _).trans (congrArg E.map (Pure.cycle_b _ _ _).symm)
  by_cases g : i = c.c
  · subst i
    exact (Pure.cycle_c (E.image c).ok).trans (congrArg E.map (Pure.cycle_c c.ok).symm)
  · exact (Pure.cycle_fixed (fun e => a (E.inj _ _ e)) (fun e => b (E.inj _ _ e))
      (fun e => g (E.inj _ _ e))).trans (congrArg E.map (Pure.cycle_fixed a b g).symm)

def Emb.outside (j : Fin d) := ∀ i, E.map i ≠ j

theorem Emb.fixes (c : Three 5) {j} (out : E.outside j) : (E.image c).act j = j :=
  Pure.cycle_fixed (Ne.symm (out _)) (Ne.symm (out _)) (Ne.symm (out _))

theorem Emb.ext {f g : Fin d → Fin d} (on : ∀ i, f (E.map i) = g (E.map i))
    (out : ∀ j, E.outside j → f j = g j) (j) : f j = g j := by
  rcases casesOf (fun i => E.map i = j) with ⟨i,rfl⟩|h
  · exact on i
  · exact out j h

theorem align (big : 5 ≤ d) (p : Three 5) (c : Three d) :
    ∃ E : Emb d, ∀ i, (E.image p).act i = c.act i := by
  let L : Emb d := ⟨fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt big⟩,
    fun _ _ h => Fin.ext (congrArg (@Fin.val d) h)⟩
  obtain ⟨f,ev,x,y,z⟩ := Pure.triple_transitive big (L.image p).ok c.ok
  have inj := Conjugator.injective ev
  refine ⟨⟨fun i => f (L.map i),fun _ _ e => L.inj _ _ (inj _ _ e)⟩,fun i => ?_⟩
  change Pure.cycle (f (L.image p).a) (f (L.image p).b) (f (L.image p).c) i = _
  rw [x,y,z]
  rfl

end

section
variable (E : Emb d) {J : Action F 5}

/-! ## Short words for every entry of a five-point table -/

def Emb.Realizes (A : Action G d) (x : Fin n) (f : Fin 5 → Fin 5) : Prop :=
  (∀ i, A.act x (E.map i) = E.map (f i)) ∧ ∀ j, E.outside j → A.act x j = j

theorem Emb.spell (cover : Error.Covers A Y) (cs : List (Three 5)) :
    ∃ w, w.length ≤ cs.length ∧ E.Realizes A (evalWord G Y w) (Cycles.product cs) := by
  induction cs with
  | nil => exact ⟨[],Nat.le_refl 0,fun _ => A.one _,fun _ _ => A.one _⟩
  | cons c cs ih =>
    obtain ⟨w,len,on,out⟩ := ih
    obtain ⟨i,hi⟩ := cover (E.image c)
    refine ⟨letter i ++ w,?_,?_,?_⟩
    · rw [List.length_append,Nat.add_comm]
      exact Nat.succ_le_succ len
    · intro x
      rw [CosetWords.eval_append,A.mul,on,Readout.letter_eval,hi,E.moves]
      rfl
    · intro j hj
      rw [CosetWords.eval_append,A.mul,out _ hj,Readout.letter_eval,hi,E.fixes c hj]

theorem Emb.word (cover : Error.Covers A Y) {f : Fin 5 → Fin 5} (even : Support.Even f) :
    ∃ w, w.length ≤ 5 ∧ E.Realizes A (evalWord G Y w) f := by
  obtain ⟨cs,len,eq⟩ := Cycles.width even
  obtain ⟨w,size,on,out⟩ := E.spell cover cs
  exact ⟨w,Nat.le_trans size len,fun i => (on i).trans (congrArg E.map (eq i)),out⟩

theorem Emb.faithful (alt : Alternating A) (src : Alternating J)
    (real : ∀ i, E.Realizes A (val G Y T i) (J.act i)) :
    Faithful F G (val G Y T) := by
  constructor
  · intro i j
    apply alt.faithful
    apply E.ext
    · intro p
      rw [A.mul,(real _).1,(real j).1,(real i).1,J.mul]
    · intro p hp
      rw [A.mul,(real _).2 p hp,(real j).2 p hp,(real i).2 p hp]
  · intro i j h
    apply src.faithful
    intro p
    apply E.inj
    rw [← (real i).1,← (real j).1,h]

theorem embed (big : 5 ≤ d) (alt : Alternating A) (cover : Error.Covers A Y)
    (src : Alternating J) (p : Three 5) {z : Fin m} (eq : ∀ i, J.act z i = p.act i)
    (c : Three d) : ∃ T : Fin m → SignedWord a, (∀ i, (T i).length ≤ 5) ∧
      Faithful F G (val G Y T) ∧ ∀ i, A.act (val G Y T z) i = c.act i := by
  obtain ⟨E,matchC⟩ := align big p c
  obtain ⟨T,good⟩ := CosetWords.finite_selection _ (fun i => E.word cover (src.even i))
  have real (i) : E.Realizes A (val G Y T i) (J.act i) := (good i).2
  refine ⟨T,fun i => (good i).1,E.faithful alt src real,?_⟩
  apply E.ext
  · intro i
    rw [(real z).1,eq,← matchC,E.moves]
  · intro j hj
    rw [(real z).2 _ hj,← matchC,E.fixes p hj]

end

/-! ## A bounded catalogue of all five-point tables -/

def exponent (r : Nat) := ((1+r+0+1)*5+0)*60

set_option genInjectivity false in
structure Tables (a m N : Nat) where
  row : Fin N → Fin m → SignedWord a
  short : ∀ i j, (row i j).length ≤ 5
  all : ∀ T : Fin m → SignedWord a, (∀ i, (T i).length ≤ 5) → ∃ j, ∀ i, row j i = T i

theorem tables (big : 2 ≤ Q) (list : a ≤ Q^r) :
    ∃ N, N ≤ Q^exponent r ∧ Nonempty (Tables a 60 N) := by
  obtain ⟨L⟩ := Error.catalogue a 1
  obtain ⟨N,f,inj,all⟩ := Gain.vectors (Error.count a 1) 60
  let V : Extract.Cell N := ⟨fun _ => True,fun _ => isTrue trivial⟩
  have e : V.size = N := card_full (P:=V.has) (fun _ => True.intro)
  have small := Nat.le_trans (Nat.le_of_eq e.symm) (Gain.tuples V f (fun i j _ _ => inj i j))
  have two : Gate.Bound Q 1 2 := .num big (by decide)
  have one : Gate.Bound Q 0 1 := .num big (by decide)
  have le := (((two.prod (Gate.Bound.mk list)).plus one big).exp 5).prod one
  refine ⟨N,Nat.le_trans small (le.exp 60).le,⟨⟨fun i j => L.word (f i j),fun i j =>
    L.short _,?_⟩⟩⟩
  intro T len
  obtain ⟨g,hg⟩ := CosetWords.finite_selection _ (fun i => L.all ⟨0,by decide⟩ (T i) (len i))
  obtain ⟨o,ho⟩ := all g
  exact ⟨o,fun i => (congrArg L.word (ho i)).trans (hg i).2⟩

theorem Tables.realize {J : Action F 5} (R : Tables a m N) (big : 5 ≤ d)
    (alt : Alternating A) (cover : Error.Covers A Y) (src : Alternating J)
    (p : Three 5) {z : Fin m} (eq : ∀ i, J.act z i = p.act i) (c : Three d) :
    ∃ o, Faithful F G (val G Y (R.row o)) ∧ ∀ i, A.act (val G Y (R.row o) z) i = c.act i := by
  obtain ⟨T,len,⟨hom,inj⟩,act⟩ := embed big alt cover src p eq c
  obtain ⟨o,ho⟩ := R.all T len
  have same (i) : val G Y (R.row o) i = val G Y T i := congrArg (evalWord G Y) (ho i)
  refine ⟨o,⟨fun x y => ?_,fun x y e => inj _ _ ((same x).symm.trans (e.trans (same y)))⟩,
    fun i => ?_⟩
  · rw [same,same,same,hom]
  · rw [same,act]

section
variable {C : Points.Circuit a Q}

/-! ## Testing the degree and every column of a target permutation -/

def readAt (w : SignedWord a) (S : Test (a+1)) (e : Env a) :=
  S.Holds e.G (Coord.extend e.X (evalWord e.G e.X w))

abbrev Small (a h : Nat) := Wire (id : Env a → Env a) 100 h

theorem readAt_wire {w : SignedWord a} {S : Test (a+1)}
    (le : w.length ≤ 5) (b : Bounded 20 h S) : Small a h (readAt w S) := by
  let L := Coord.extend (@letter a) w
  have short (i) : (L i).length ≤ 5 := by
    unfold L
    rcases Coord.split i with rfl|⟨i,rfl⟩
    · rw [Coord.extend_last]
      exact le
    · rw [Coord.extend_old]
      exact show 1 ≤ 5 by decide
  refine ⟨_,Readout.pull_bound b short,fun e => ?_⟩
  apply Readout.pull_eval (G:=e.G) (X:=e.X) (Y:=Coord.extend e.X (evalWord e.G e.X w))
  intro i
  unfold L
  rcases Coord.split i with rfl|⟨i,rfl⟩
  · rw [Coord.extend_last,Coord.extend_last]
  · rw [Coord.extend_old,Coord.extend_old,Readout.letter_eval]

def pos (le : d ≤ Q) (i : Fin d) : Fin Q := ⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩

def degree (C : Points.Circuit a Q) (le : d ≤ Q) (w : SignedWord a) :=
  readAt w (C.degree ⟨d,Nat.lt_succ_of_le le⟩)

def column (C : Points.Circuit a Q) (le : d ≤ Q) (c : Three d)
    (w : SignedWord a) (i : Fin d) := readAt w (C.entry (pos le i) (pos le (c.act i)))

theorem degree_iff (labels : C.Labels Y A) (le : v ≤ Q) (w) :
    degree C le w ⟨n,G,Y⟩ ↔ d = v := (labels.2.2 _).1 _

theorem column_iff (labels : C.Labels Y A) (le : d ≤ Q) (c : Three d) (w) (i) :
    column C le c w i ⟨n,G,Y⟩ ↔ A.act (evalWord G Y w) i = c.act i := by
  apply Iff.trans ((labels.2.2 (evalWord G Y w)).2 (pos le i) (pos le (c.act i)))
  constructor
  · rintro ⟨x,y,hx,hy,act⟩
    have xeq : x = i := Fin.ext hx
    have yeq : y = c.act i := Fin.ext hy
    rwa [xeq,yeq] at act
  · exact fun eq => ⟨i,c.act i,rfl,rfl,eq⟩

end

section
variable {C : Points.Circuit a Q} {z : Fin m} {R : Tables a m N}

/-! ## Selecting a faithful table with the prescribed permutation -/

def Hit (C : Points.Circuit a Q) (le : d ≤ Q) (c : Three d)
    (F : FinGroup m) (z : Fin m) (R : Tables a m N) (o) (e : Env a) :=
  Readout.faithful F (R.row o) e ∧ degree C le (R.row o z) e ∧
    ∀ i, column C le c (R.row o z) i e

def checkDepth (h k : Nat) := h+k+17+2
def chooseDepth (h k r : Nat) := checkDepth h k+4+k*exponent r+1

theorem hit_wire (small : C.Small h) (bits : Q ≤ 2^k) (le : d ≤ Q)
    (c : Three d) (F : FinGroup 60) (z) (R : Tables a 60 N) (o) :
    Small a (checkDepth h k) (Hit C le c F z R o) := by
  have f := Readout.faithful_test F (k:=6) (by decide) (R.short o)
  have deg : Small a h (degree C le (R.row o z)) := readAt_wire (R.short o z) (small.1 _)
  have col (i) : Small a h (column C le c (R.row o z) i) :=
    readAt_wire (R.short o z) (small.2 _ _)
  have all := Wires.all (Nat.le_trans le bits) col
  have first : Small a (h+k+17) (Readout.faithful F (R.row o)) :=
    (f.cost (by decide)).mono (Nat.le_add_left 17 _)
  exact first.and3 (deg.mono (Nat.le_trans (Nat.le_add_right _ k) (Nat.le_add_right _ 17)))
    (all.mono (Nat.le_add_right _ _))

theorem pick (small : C.Small h) (bits : Q ≤ 2^k) (le : d ≤ Q)
    (c : Three d) (F : FinGroup 60) (z) (R : Tables a 60 N) (few : N ≤ Q^exponent r) (o) :
    Small a (chooseDepth h k r) (First (Hit C le c F z R) o) := by
  have fit := Nat.le_trans few (Nat.pow_le_pow_left bits _)
  rw [← Nat.pow_mul] at fit
  exact Readout.first_test fit (hit_wire small bits le c F z R) o

theorem winner {J : Action F 5} (labels : C.Labels Y A) (big : 5 ≤ d)
    (cover : Error.Covers A Y) (src : Alternating J) (p : Three 5)
    (eq : ∀ i, J.act z i = p.act i) (le : d ≤ Q) (c : Three d) (R : Tables a m N) :
    ∃ o, Hit C le c F z R o ⟨n,G,Y⟩ := by
  obtain ⟨o,good,act⟩ := R.realize big labels.1 cover src p eq c
  exact ⟨o,good,(degree_iff labels le _).mpr rfl,
    fun i => (column_iff labels le c _ i).mpr (act i)⟩

end

end SWP.Naming
