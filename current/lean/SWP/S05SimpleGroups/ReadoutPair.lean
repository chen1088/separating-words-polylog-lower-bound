import SWP.S05SimpleGroups.Points

/-! # Choosing the first successful test in parallel -/

namespace SWP.Readout
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.Wires (Wire Env)
open SWP.Gate (Test Bounded val Faithful Modelled)
open SWP.KernelTests (Hom)
open SWP.SimpleQuotients (Epi)
open SWP.Extract (pack)
variable {n m b a k r h l t u v Q : Nat} {G : FinGroup n} {F : FinGroup m} {Y : Fin a → Fin n}
  {T : Fin m → SignedWord a} {X : Fin l → Fin n} {ord : Fin b → Nat} {M : ∀ i, FinGroup (ord i)}
  {Ω : Type} {E : Ω → Env l} {P : Fin r → Ω → Prop} {o p : Fin r}

def First (P : Fin r → Ω → Prop) (o : Fin r) (x : Ω) :=
  P o x ∧ ∀ p, p.val < o.val → ¬P p x

theorem First.unique {x : Ω} (a : First P o x) (b : First P p x) : o = p :=
  Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt (fun lt => a.2 _ lt b.1))
    (Nat.le_of_not_gt (fun lt => b.2 _ lt a.1)))

theorem First.some (tests : ∀ j, Wire E t h (P j)) {x : Ω} (ex : ∃ o, P o x) :
    ∃ o, First P o x := by
  obtain ⟨i,hit⟩ := ex
  have avail : ∀ j, ∃ _ : Decidable (P j x), True := by
    intro j
    obtain ⟨d⟩ := (tests j).decisions
    exact ⟨d x,trivial⟩
  obtain ⟨d,_⟩ := Extract.choose (X:=fun j => Decidable (P j x)) _ avail
  let _ : DecidablePred (fun j => P j x) := d
  let H := fun k => ∃ j : Fin r, j.val = k ∧ P j x
  let _ : DecidablePred H := fun k => existsDec (fun j : Fin r => j.val = k ∧ P j x)
  obtain ⟨_,⟨j,rfl,y⟩,least⟩ := Affine.least H (i:=i.val) ⟨i,rfl,hit⟩
  exact ⟨j,y,fun p lt b => Nat.not_le_of_lt lt (least p.val ⟨p,rfl,b⟩)⟩

theorem first_test (fit : r ≤ 2^k) (tests : ∀ j, Wire E t h (P j)) (o : Fin r) :
    Wire E t (h+4+k+1) (First P o) := by
  have before (p : Fin r) := (Wires.fixed E t h (p.val < o.val)).imp (tests p).neg
  exact (((tests o).bump 4).bump k).both (Wires.all fit before)

/-! ## Substitution of input words in tests preserves depth -/

def letter (i : Fin l) : SignedWord l := [(i,true)]

theorem letter_eval (G : FinGroup n) (X : Fin l → Fin n) (i : Fin l) :
    evalWord G X (letter i) = X i := G.mul_one _

def pull (D : Fin a → SignedWord l) : Test a → Test l
  | .eq p q => .eq (CosetWords.lift D p) (CosetWords.lift D q)
  | .neg p => .neg (pull D p)
  | .both p q => .both (pull D p) (pull D q)

theorem pull_eval {D : Fin a → SignedWord l} (e : ∀ i, evalWord G X (D i) = Y i)
    (B : Test a) : (pull D B).Holds G X ↔ B.Holds G Y := by
  have eval (p) : evalWord G X (CosetWords.lift D p) = evalWord G Y p :=
    (CosetWords.lift_eval G X D p).trans (Enlarge.same G (S:=val G X D) e p)
  induction B with
  | eq p q => rw [pull,Test.Holds,Test.Holds,eval,eval]
  | neg p ih => exact ⟨fun h b => h (ih.mpr b),fun h b => h (ih.mp b)⟩
  | both p q ih jh => exact ⟨fun e => ⟨ih.mp e.1,jh.mp e.2⟩,fun e => ⟨ih.mpr e.1,jh.mpr e.2⟩⟩

theorem pull_bound {B : Test a} {D : Fin a → SignedWord l} (b : Bounded t h B)
    (le : ∀ i, (D i).length ≤ u) : Bounded (t*u) h (pull D B) := by
  induction b with
  | @eq h p q hp hq =>
    exact .eq (Nat.le_trans (CosetWords.lift_length D le p) (Nat.mul_le_mul_right _ hp))
      (Nat.le_trans (CosetWords.lift_length D le q) (Nat.mul_le_mul_right _ hq))
  | neg _ ih => exact .neg ih
  | both _ _ ih jh => exact .both ih jh

theorem pull_one {B : Test a} {D : Fin a → SignedWord l} (b : Bounded t h B)
    (le : ∀ i, (D i).length ≤ 1) : Bounded t h (pull D B) := by
  have ok := pull_bound b le
  rwa [Nat.mul_one] at ok

def old (i : Fin a) := letter i.castSucc

set_option genInjectivity false in
structure Query (a : Nat) where
  base : Env a
  x : Fin base.n

abbrev Query.env (q : Query a) : Env (a+1) :=
  ⟨q.base.n,q.base.G,Coord.extend q.base.X q.x⟩

abbrev Ask (a Q h : Nat) := Wire (Query.env (a:=a)) Q h

theorem old_eval (q : Query a) (i : Fin a) :
    q.env.get (old i) = q.base.X i :=
  (letter_eval _ _ _).trans (Coord.extend_old _ _ i)

theorem extra_wire {P : Env a → Prop} (p : Wire id t h P) :
    Ask a t h (fun q => P q.base) := by
  obtain ⟨B,b,w⟩ := p
  exact ⟨pull old B,pull_one b (fun _ => Nat.le_refl _),fun q =>
    (pull_eval (D:=old) (Y:=q.base.X) (X:=q.env.X)
      (G:=q.base.G) (old_eval q) B).trans (w q.base)⟩

/-! ## Testing a proposed table and membership of the original entries -/

abbrev Basic (a Q h : Nat) := Wire (id : Env a → Env a) (Q+Q) h

def faithful (F : FinGroup m) (T : Fin m → SignedWord a) (e : Env a) :=
  Faithful F e.G (val e.G e.X T)

def Valid (F : FinGroup m) (T : Fin m → SignedWord a) (e : Env a) :=
  faithful F T e ∧ ∀ i, ∃ f, val e.G e.X T f = e.X i

def fair (k : Nat) := 4+k+k+1
def price (k : Nat) := fair k+1

theorem faithful_test (F : FinGroup m) (fit : m ≤ 2^k)
    (len : ∀ f, (T f).length ≤ Q) : Basic a Q (fair k) (faithful F T) := by
  have small (f) := Nat.le_trans (len f) (Nat.le_add_right Q Q)
  have mult (f g : Fin m) : Basic a Q 4 (fun e =>
      val e.G e.X T (F.mul f g) = e.G.mul (val e.G e.X T f) (val e.G e.X T g)) := by
    have size : (T f ++ T g).length ≤ Q+Q := by
      rw [List.length_append]; exact Nat.add_le_add (len _) (len _)
    apply (Wires.equal id (h:=4) (small (F.mul f g)) size).congr
    intro e
    change evalWord e.G e.X _ = evalWord e.G e.X (T f ++ T g) ↔ _
    rw [CosetWords.eval_append]
    exact Iff.rfl
  have inject (f g : Fin m) : Basic a Q 4 (fun e =>
      val e.G e.X T f = val e.G e.X T g → f = g) :=
    (Wires.equal id (h:=1) (small f) (small g)).imp (Wires.fixed _ _ 0 (f=g))
  exact (Wires.all fit (fun f => Wires.all fit (mult f))).both
    (Wires.all fit (fun f => Wires.all fit (inject f)))

theorem valid_test (F : FinGroup m) (fit : m ≤ 2^k) (size : a ≤ 2^k)
    (pos : 0 < Q) (len : ∀ f, (T f).length ≤ Q) : Basic a Q (price k) (Valid F T) := by
  have lit (i : Fin a) : (letter i).length ≤ Q+Q :=
    Nat.le_trans pos (Nat.le_add_right _ _)
  have atEntry (i : Fin a) (f : Fin m) :
      Basic a Q 2 (fun e => val e.G e.X T f = e.X i) := by
    apply (Wires.equal id (h:=2) (Nat.le_trans (len f) (Nat.le_add_right Q Q)) (lit i)).congr
    intro e
    change evalWord e.G e.X _ = evalWord e.G e.X (letter i) ↔ _
    rw [letter_eval]; exact Iff.rfl
  have covers := Wires.all size (fun i => Wires.any fit (atEntry i))
  rw [Nat.add_right_comm 2 k 2] at covers
  exact (faithful_test F fit len).both (covers.bump 1)

section

/-! ## A successful table is the inverse of a labeling -/

def Covers (Y : Fin a → Fin n) := ∀ x, ∃ i, Y i = x

def Iso (G : FinGroup n) (F : FinGroup m) (π : Fin n → Fin m) :=
  Epi G F π ∧ ∀ x y, π x = π y → x = y

variable {π : Fin n → Fin m}

theorem Valid.of_matching (iso : Iso G F π) (eq : ∀ f, π (val G Y T f) = f) :
    Valid F T ⟨n,G,Y⟩ := by
  refine ⟨⟨?_,?_⟩,fun i => ⟨π (Y i),iso.2 _ _ (eq _)⟩⟩
  · intro f g
    apply iso.2
    change π (val G Y T (F.mul f g)) = π (G.mul (val G Y T f) (val G Y T g))
    rw [eq,iso.1.map_mul,eq,eq]
  · intro f g e
    exact (eq f).symm.trans ((congrArg π e).trans (eq g))

theorem Valid.inverse (cover : Covers Y) (ok : Valid F T ⟨n,G,Y⟩) :
    ∃ π, Iso G F π ∧ ∀ f, π (val G Y T f) = f := by
  have surj (x : Fin n) : ∃ f, val G Y T f = x := by
    obtain ⟨i,rfl⟩ := cover x
    exact ok.2 i
  obtain ⟨π,inv⟩ := CosetWords.finite_selection (fun x f => val G Y T f = x) surj
  have back (f) : π (val G Y T f) = f := ok.1.2 _ _ (inv _)
  have law : Hom F G (val G Y T) := ok.1.1
  refine ⟨π,⟨⟨?_,fun f => ⟨_,back f⟩⟩,?_⟩,back⟩
  · intro x y
    apply ok.1.2
    change val G Y T (π (G.mul x y)) = val G Y T (F.mul (π x) (π y))
    rw [inv,law,inv,inv]
  · intro x y e
    exact (inv x).symm.trans ((congrArg (val G Y T) e).trans (inv y))

end

/-! ## Trying all ordered pairs of list positions -/

/-- The only external input for an order model is A.1. -/
def Two (F : FinGroup m) := ∃ S : Fin 2 → Fin m, CosetWords.SignedGenerates F S

def options (L : Gain.Pair a a) (p : Fin (a*a)) (i : Fin 2) :=
  if i.val = 0 then L.left p else L.right p

theorem all_pairs (L : Gain.Pair a a) (f : Fin 2 → Fin a) :
    ∃ p, ∀ i, options L p i = f i := by
  let j : Fin 2 := ⟨0,by decide⟩
  let k : Fin 2 := ⟨1,by decide⟩
  refine ⟨pack (f j) (f k),fun i => ?_⟩
  have e : ∀ i : Fin 2, i = j ∨ i = k := by decide
  rcases e i with rfl|rfl
  · exact L.fst _ _
  · exact L.snd _ _

def Family (F : FinGroup m) (T : Fin (a*a) → Fin m → SignedWord a) :=
  (∀ o f, (T o f).length ≤ m) ∧
  ∀ n (G : FinGroup n) (Y : Fin a → Fin n), Covers Y → ∀ π, Iso G F π →
    ∃ o, Valid F (T o) ⟨n,G,Y⟩

theorem trials (two : Two F) (a : Nat) : ∃ T : Fin (a*a) → Fin m → SignedWord a, Family F T := by
  obtain ⟨S,gen⟩ := two
  obtain ⟨words,ok⟩ := CosetWords.finite_selection
    (fun f (w : SignedWord 2) => w.length ≤ m-1 ∧ evalWord F S w = f)
    (Powers.cayley_short gen)
  obtain ⟨L⟩ := Gain.pairs a a
  let D := fun o i => letter (options L o i)
  refine ⟨fun o f => CosetWords.lift (D o) (words f),?_,?_⟩
  · intro o f
    have len := CosetWords.lift_length (D o) (b:=1) (fun _ => Nat.le_refl _) (words f)
    rw [Nat.mul_one] at len
    exact Nat.le_trans len (Nat.le_trans (ok f).1 (Nat.sub_le _ _))
  intro n G Y cover π iso
  obtain ⟨pos,hp⟩ := CosetWords.finite_selection (fun i j => π (Y j) = S i) (by
    intro i
    obtain ⟨x,e⟩ := iso.1.onto (S i)
    obtain ⟨j,rfl⟩ := cover x
    exact ⟨j,e⟩)
  obtain ⟨o,e⟩ := all_pairs L pos
  refine ⟨o,Valid.of_matching iso (fun f => ?_)⟩
  have eq (i) : π (evalWord G Y (D o i)) = S i := by
    unfold D
    rw [letter_eval,e,hp]
  change π (evalWord G Y (CosetWords.lift (D o) (words f))) = f
  rw [CosetWords.lift_eval]
  exact (CosetWords.map_eval G F π iso.1.map_mul _ S eq (words f)).trans (ok f).2

section

/-! ## A single indexed list of trials over all the models -/

structure Models {ord : Fin b → Nat} (M : ∀ i, FinGroup (ord i)) (Q : Nat) : Prop where
  pos : 0 < Q
  few : b ≤ Q
  size : ∀ i, ord i ≤ Q
  two : ∀ i, Two (M i)

set_option genInjectivity false in
structure Plan {ord : Fin b → Nat} (M : ∀ i, FinGroup (ord i)) (a Q : Nat) where
  index : Fin (b*(a*a)) → Fin b
  table : ∀ j, Fin (ord (index j)) → SignedWord a
  short : ∀ j f, (table j f).length ≤ Q
  success : ∀ n (G : FinGroup n) (Y : Fin a → Fin n), Modelled M G → Covers Y →
    ∃ j, Valid (M (index j)) (table j) ⟨n,G,Y⟩

theorem Models.plan (src : Models M Q) (a : Nat) : Nonempty (Plan M a Q) := by
  obtain ⟨T,h⟩ := Extract.choose (fun i => Family (M i) (a:=a)) (fun i => trials (src.two i) a)
  obtain ⟨L⟩ := Gain.pairs b (a*a)
  refine ⟨⟨L.left,fun j => T (L.left j) (L.right j),
    fun j f => Nat.le_trans ((h _).1 _ _) (src.size _),?_⟩⟩
  rintro n G Y ⟨i,π,iso,inj⟩ cover
  obtain ⟨p,hp⟩ := (h i).2 n G Y cover π ⟨iso,inj⟩
  refine ⟨pack i p,?_⟩
  rw [L.fst,L.snd]
  exact hp

variable (P : Plan M a Q)

def Plan.Hit (j : Fin (b*(a*a))) := Valid (M (P.index j)) (P.table j)

def stamp (k : Nat) := k+(k+k)
def pickDepth (k : Nat) := price k+4+stamp k+1

theorem Models.stamp (src : Models M Q) (bits : Q ≤ 2^k) (fit : a ≤ 2^k) :
    b*(a*a) ≤ 2^stamp k := by
  rw [Readout.stamp,Nat.pow_add,Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_trans src.few bits) (Nat.mul_le_mul fit fit)

theorem Plan.valid (src : Models M Q) (bits : Q ≤ 2^k) (fit : a ≤ 2^k) (j) :
    Basic a Q (price k) (P.Hit j) :=
  valid_test _ (Nat.le_trans (src.size _) bits) fit src.pos (P.short j)

theorem Plan.pick (src : Models M Q) (bits : Q ≤ 2^k) (fit : a ≤ 2^k) (j) :
    Basic a Q (pickDepth k) (First P.Hit j) :=
  first_test (src.stamp bits fit) (P.valid src bits fit) j

theorem Plan.winner (src : Models M Q) (bits : Q ≤ 2^k) (fit : a ≤ 2^k)
    (model : Modelled M G) (cover : Covers Y) : ∃ j, First P.Hit j ⟨n,G,Y⟩ :=
  First.some (P.valid src bits fit) (P.success _ _ _ model cover)

end

section
variable (P : Plan M a Q)

/-! ## The model and element output bits of a trial plan -/

def Plan.Select (i : Fin b) (q : Query a) :=
  ∃ j, First P.Hit j q.base ∧ P.index j = i

def Plan.Decode (z : Fin Q) (q : Query a) :=
  ∃ j, First P.Hit j q.base ∧
    ∃ f, f.val = z.val ∧ val q.base.G q.base.X (P.table j) f = q.x

def depth (k : Nat) := pickDepth k+1+k+2+1+stamp k+2

theorem Plan.get (pos : 0 < Q) (j) (f : Fin (ord (P.index j))) :
    Ask a (Q+Q) h (fun q => val q.base.G q.base.X (P.table j) f = q.x) := by
  have short := CosetWords.lift_length old (b:=1) (fun _ => Nat.le_refl _) (P.table j f)
  rw [Nat.mul_one] at short
  have le := Nat.le_trans short (Nat.le_trans (P.short j f) (Nat.le_add_right Q Q))
  have last : (letter (Fin.last a)).length ≤ Q+Q := Nat.le_trans pos (Nat.le_add_right _ _)
  apply (Wires.equal Query.env (h:=h) le last).congr
  intro q
  have first : q.env.get (CosetWords.lift old (P.table j f)) =
      val q.base.G q.base.X (P.table j) f :=
    (CosetWords.lift_eval _ _ _ _).trans (Enlarge.same q.base.G (T:=q.base.X) (old_eval q) _)
  have end' : q.env.get (letter (Fin.last a)) = q.x :=
    (letter_eval _ _ _).trans (Coord.extend_last _ _)
  rw [first,end']

theorem Plan.model_bit (src : Models M Q) (bits : Q ≤ 2^k) (fit : a ≤ 2^k) (i : Fin b) :
    Ask a (Q+Q) (depth k) (P.Select i) := by
  have test (j) := ((extra_wire (P.pick src bits fit j)).bump 1).bump k
  exact Wires.any (src.stamp bits fit) (fun j => ((test j).bump 2).both
    (Wires.fixed _ _ (pickDepth k+1+k+1) (P.index j = i)))

theorem Plan.label_bit (src : Models M Q) (bits : Q ≤ 2^k) (fit : a ≤ 2^k) (z : Fin Q) :
    Ask a (Q+Q) (depth k) (P.Decode z) := by
  have test (j) := (((extra_wire (P.pick src bits fit j)).bump 1).bump k).bump 2
  have matchF (j) (f : Fin (ord (P.index j))) :=
    (Wires.fixed Query.env (Q+Q) (price k+4+stamp k) (f.val = z.val)).both (P.get src.pos j f)
  exact Wires.any (src.stamp bits fit) (fun j => (test j).both
    (Wires.any (Nat.le_trans (src.size _) bits) (matchF j)))

end

section
variable {P : Plan M a Q} {j : Fin (b*(a*a))}

/-! ## What the output bits mean at the winning trial -/

theorem select_at (hit : First P.Hit j ⟨n,G,Y⟩) (x : Fin n) (i) :
    P.Select i ⟨⟨n,G,Y⟩,x⟩ ↔ P.index j = i := by
  constructor
  · rintro ⟨o,first,eq⟩
    exact (congrArg P.index (hit.unique first)).trans eq
  · exact fun e => ⟨j,hit,e⟩

theorem decode_at (hit : First P.Hit j ⟨n,G,Y⟩)
    {π : Fin n → Fin (ord (P.index j))} (iso : Iso G (M (P.index j)) π)
    (back : ∀ f, π (val G Y (P.table j) f) = f) (x : Fin n) (z) :
    P.Decode z ⟨⟨n,G,Y⟩,x⟩ ↔ (π x).val = z.val := by
  constructor
  · rintro ⟨o,first,f,eq,h⟩
    have e := hit.unique first
    subst o
    have v : π x = f := (congrArg π h.symm).trans (back f)
    rw [v,eq]
  · exact fun e => ⟨j,hit,π x,e,iso.2 _ _ (back _)⟩

set_option genInjectivity false in
structure Circuit (a b Q : Nat) where
  model : Fin b → Test (a+1)
  label : Fin Q → Test (a+1)

def Circuit.Small (C : Circuit a b Q) (h : Nat) :=
  (∀ i, Bounded (Q+Q) h (C.model i)) ∧ ∀ z, Bounded (Q+Q) h (C.label z)

def Circuit.Correct (C : Circuit a b Q) (P : Plan M a Q) :=
  ∀ q : Query a, (∀ i, q.env.TrueAt (C.model i) ↔ P.Select i q) ∧
    ∀ z, q.env.TrueAt (C.label z) ↔ P.Decode z q

theorem Plan.circuit (P : Plan M a Q) (src : Models M Q) (bits : Q ≤ 2^k) (fit : a ≤ 2^k) :
    ∃ C : Circuit a b Q, C.Small (depth k) ∧ C.Correct P := by
  let good := fun (H : Query a → Prop) B =>
    Bounded (Q+Q) (depth k) B ∧ ∀ q : Query a, q.env.TrueAt B ↔ H q
  obtain ⟨f,hf⟩ := CosetWords.finite_selection (fun i => good (P.Select i)) (P.model_bit src bits fit)
  obtain ⟨g,hg⟩ := CosetWords.finite_selection (fun z => good (P.Decode z)) (P.label_bit src bits fit)
  exact ⟨⟨f,g⟩,⟨fun i => (hf i).1,fun z => (hg z).1⟩,
    fun q => ⟨fun i => (hf i).2 q,fun z => (hg z).2 q⟩⟩

end

section
variable {C : Circuit a b Q} {V : Fin a → Fin m} {i j : Fin b} {π : Fin n → Fin (ord i)}
  {σ : Fin m → Fin (ord j)}

/-! ## Canonical labels in order models -/

def Circuit.Labels (C : Circuit a b Q) (M : ∀ i, FinGroup (ord i)) (G : FinGroup n)
    (Y : Fin a → Fin n) (i : Fin b) (π : Fin n → Fin (ord i)) :=
  Iso G (M i) π ∧ ord i ≤ Q ∧
    ∀ x, (∀ j, (C.model j).Holds G (Coord.extend Y x) ↔ i = j) ∧
      ∀ z, (C.label z).Holds G (Coord.extend Y x) ↔ (π x).val = z.val

theorem Circuit.Correct.labels {P : Plan M a Q} (ok : C.Correct P)
    (src : Models M Q) (cover : Covers Y) {o}
    (hit : First P.Hit o ⟨n,G,Y⟩) :
    ∃ π, C.Labels M G Y (P.index o) π ∧ ∀ f, π (val G Y (P.table o) f) = f := by
  obtain ⟨π,iso,back⟩ := Valid.inverse (F:=M (P.index o)) (G:=G) (T:=P.table o) cover hit.1
  refine ⟨π,⟨iso,src.size _,fun x => ?_⟩,back⟩
  let q : Query a := ⟨⟨n,G,Y⟩,x⟩
  exact ⟨fun j => ((ok q).1 j).trans (select_at hit x j),
    fun z => ((ok q).2 z).trans (decode_at hit iso back x z)⟩

theorem Circuit.Labels.canonical (left : C.Labels M G Y i π) (right : C.Labels M F V j σ)
    {φ : Fin n → Fin m} (hom : Hom G F φ) (inj : ∀ x y, φ x = φ y → x = y)
    (matching : ∀ h, φ (Y h) = V h) :
    i = j ∧ ∀ x, (π x).val = (σ (φ x)).val := by
  have eq := Points.holds hom inj matching
  constructor
  · have h := ((left.2.2 G.one).1 i).mpr rfl
    exact (((right.2.2 _).1 i).mp ((eq _ _).mp h)).symm
  · intro x
    let z : Fin Q := ⟨(π x).val,Nat.lt_of_lt_of_le (π x).isLt left.2.1⟩
    have h := ((left.2.2 x).2 z).mpr rfl
    exact (((right.2.2 _).2 z).mp ((eq _ _).mp h)).symm

def Circuit.Canonical (C : Circuit a b Q) (M : ∀ i, FinGroup (ord i)) :=
  ∀ n m (G : FinGroup n) (F : FinGroup m) Y V i j π σ (φ : Fin n → Fin m),
    C.Labels M G Y i π → C.Labels M F V j σ → Iso G F φ → (∀ h, φ (Y h) = V h) →
      i = j ∧ ∀ x, (π x).val = (σ (φ x)).val

def Circuit.Reads (C : Circuit a b Q) (M : ∀ i, FinGroup (ord i)) :=
  ∀ n (G : FinGroup n) (Y : Fin a → Fin n), Modelled M G → Covers Y →
    ∃ i π, C.Labels M G Y i π

end

end SWP.Readout
