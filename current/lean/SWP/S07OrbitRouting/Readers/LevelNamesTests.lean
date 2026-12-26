import SWP.S06FactorActions.Schedules.DyadicSchedule
import SWP.S06FactorActions.Dictionaries.AltInvertTrial

/-! # Signed operands whose values lie in a simple level -/

namespace SWP.LevelNames
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.CosetWords (Whole lift lift_eval lift_length inverse inverse_length eval_append eval_inverse)
open SWP.SimpleQuotients (NonabelianSimple)
open SWP.Gate (Test Bounded val Modelled)
open SWP.Support (Action)
open SWP.Readout (letter letter_eval)
open SWP.Naming (Constants Admissible orderExp naturalExp)
variable {a b c d e f h i j l m n r s t u v w C Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {H : Fin n → Prop} {π : Fin n → Fin m} {W : Fin l → SignedWord b}
  {Z : Fin a → SignedWord b} {B : Test b} {A : Action T d} {ord : Fin c → Nat}
  {F : ∀ i, FinGroup (ord i)}

section

def Inside (G : FinGroup n) (S : Fin b → Fin n) (H : Fin n → Prop) (z : SignedWord b) :=
  H (evalWord G S z)

def Short (G : FinGroup n) (S : Fin b → Fin n) (H : Fin n → Prop) (t : Nat) (z : SignedWord b) :=
  Inside G S H z ∧ z.length ≤ t

def inputs : Test b → List (SignedWord b)
  | .eq p q => [p,q]
  | .neg z => inputs z
  | .both y z => inputs y ++ inputs z

def Holds (G : FinGroup n) (S : Fin b → Fin n) (π : Fin n → Fin m) : Test b → Prop
  | .eq p q => π (evalWord G S p) = π (evalWord G S q)
  | .neg z => ¬Holds G S π z
  | .both y z => Holds G S π y ∧ Holds G S π z

def reading (G : FinGroup n) (S : Fin b → Fin n) (π : Fin n → Fin m)
    (W : Fin l → SignedWord b) := fun i => π (evalWord G S (W i))

def Includes {α : Type} (W : Fin l → α) (xs : List α) := ∀ x ∈ xs, ∃ i, W i = x

theorem compile (height : Bounded t h B) (mem : Includes W (inputs B)) :
    ∃ B' : Test l, Bounded 1 h B' ∧ ∀ m (T : FinGroup m) (π : Fin n → Fin m),
      B'.Holds T (reading G S π W) ↔ Holds G S π B := by
  induction height with
  | @eq h p q hp hq =>
    obtain ⟨i,hi⟩ := mem p (.head _)
    obtain ⟨j,hj⟩ := mem q (.tail _ (.head _))
    refine ⟨.eq (letter i) (letter j),.eq (Nat.le_refl _) (Nat.le_refl _),?_⟩
    intro m T π
    rw [Test.Holds,letter_eval,letter_eval,Holds]
    unfold reading
    rw [hi,hj]
  | neg _ ih =>
    obtain ⟨B',bound,ok⟩ := ih mem
    exact ⟨.neg B',.neg bound,fun _ _ π => not_congr (ok _ _ π)⟩
  | both _ _ left right =>
    obtain ⟨X,u,hx⟩ := left (fun z h => mem z (Sampling.mem_append_left h _))
    obtain ⟨Y,v,hy⟩ := right (fun z h => mem z (Sampling.mem_append_right _ h))
    exact ⟨.both X Y,.both u v,fun _ _ π => and_congr (hx _ _ π) (hy _ _ π)⟩

theorem project (sub : FiniteSubgroup G H) (hom : Hom G H T π)
    (ok : ∀ i, Inside G S H (W i)) (z : SignedWord l) :
    Inside G S H (lift W z) ∧ π (evalWord G S (lift W z)) = evalWord T (reading G S π W) z := by
  have hz := Powers.word_in (S:=fun i => evalWord G S (W i)) sub ok
  unfold Inside
  rw [lift_eval]
  refine ⟨hz z,?_⟩
  induction z with
  | nil => exact hom.one sub
  | cons p w ih =>
    obtain ⟨i,e⟩ := p
    cases e
    · change π (G.mul (G.inv (evalWord G S (W i))) _) = _
      rw [hom _ _ (sub.2.2 _ (ok i)) (hz w),hom.inv sub (ok i),ih]
      rfl
    change π (G.mul (evalWord G S (W i)) _) = _
    rw [hom _ _ (ok i) (hz w),ih]
    rfl

theorem length_of (bound : Bounded t h B) (z) (mem : z ∈ inputs B) : z.length ≤ t := by
  induction bound with
  | eq p q =>
    cases mem with
    | head => exact p
    | tail _ m =>
      cases m with
      | head => exact q
      | tail _ m => nomatch m
  | neg _ ih => exact ih mem
  | both _ _ left right => exact (List.mem_append.mp mem).elim left right

structure Prepared (G : FinGroup n) (S : Fin b → Fin n) (H : Fin n → Prop)
    (Z : Fin a → SignedWord b) (B : Test b) (t h : Nat) (W : Fin l → SignedWord b)
    (D : Fin a → SignedWord l) (B' : Test l) : Prop where
  short : ∀ i, Short G S H t (W i)
  cost : ∀ i, (D i).length ≤ 1
  height : Bounded 1 h B'
  covers : ∀ m (T : FinGroup m) (π : Fin n → Fin m) i,
    val T (reading G S π W) D i = reading G S π Z i
  test : ∀ m (T : FinGroup m) (π : Fin n → Fin m),
    B'.Holds T (reading G S π W) ↔ Holds G S π B

theorem prepare (list : ∀ i, Short G S H t (Z i)) (height : Bounded t h B)
    (valid : ∀ z ∈ inputs B, Inside G S H z) :
    ∃ l, ∃ W : Fin l → SignedWord b, ∃ D B', Prepared G S H Z B t h W D B' := by
  let xs := (Catalog.points a).map Z ++ inputs B
  obtain ⟨W,incl,all⟩ := AltInvert.index xs rfl
  obtain ⟨I,eq⟩ := CosetWords.finite_selection (fun i j => W j = Z i)
    (fun i => all _ (Sampling.mem_append_left (Sweep.mem_map_of (Catalog.point i) Z) _))
  have inc : Includes W (inputs B) := fun z hz => all _ (Sampling.mem_append_right _ hz)
  obtain ⟨B',bound,ok⟩ := compile (G:=G) (S:=S) height inc
  refine ⟨_,W,fun i => letter (I i),B',?_,fun _ => Nat.le_refl _,bound,?_,ok⟩
  · intro i
    rcases List.mem_append.mp (incl i) with hit | mem
    · obtain ⟨j,_,e⟩ := Sweep.mem_map_cases hit
      rw [e]
      exact list j
    exact ⟨valid _ mem,length_of height _ mem⟩
  intro m T π i
  rw [val,letter_eval]
  unfold reading
  rw [eq]

variable {D : Fin a → SignedWord l} {B' : Test l}

theorem Prepared.short_lift (p : Prepared G S H Z B t h W D B')
    (sub : FiniteSubgroup G H) {z : SignedWord l} (len : z.length ≤ j) :
    Short G S H (j*t) (lift W z) := by
  constructor
  · unfold Inside
    rw [lift_eval]
    exact Powers.word_in sub (fun i => (p.short i).1) z
  exact Nat.le_trans (lift_length W (fun i => (p.short i).2) z) (Nat.mul_le_mul_right _ len)

theorem Prepared.at_level (p : Prepared G S H Z B t h W D B') (sub : FiniteSubgroup G H)
    (hom : Hom G H T π) (z : SignedWord l) :
    π (evalWord G S (lift W z)) = evalWord T (reading G S π W) z :=
  (project sub hom (fun i => (p.short i).1) z).2

end

section
variable {p q : SignedWord b}

/-! ## Zero signed counts for each individual symbol -/

def count (i : Fin b) (sign : Bool) : SignedWord b → Nat
  | [] => 0
  | (j,s)::xs => (if i = j then (if sign = s then 1 else 0) else 0) + count i sign xs

def Balanced (p : SignedWord b) := ∀ i, count i true p = count i false p

theorem count_append (i : Fin b) (s : Bool) (p q : SignedWord b) :
    count i s (p ++ q) = count i s p + count i s q := by
  induction p with
  | nil => rw [List.nil_append,count,Nat.zero_add]
  | cons z p ih =>
    obtain ⟨j,t⟩ := z
    rw [List.cons_append,count,count,ih,Nat.add_assoc]

theorem count_inverse (i : Fin b) (s : Bool) (p : SignedWord b) :
    count i s (inverse p) = count i (!s) p := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    obtain ⟨j,t⟩ := z
    rw [inverse,count_append,ih,count,Nat.add_comm]
    unfold CosetWords.flipSign
    rw [count,count,Nat.add_zero]
    by_cases same : i = j
    · subst j
      rw [ite_eq_left (Eq.refl i),ite_eq_left (Eq.refl i)]
      cases t <;> cases s <;> rfl
    rw [ite_eq_right same,ite_eq_right same]

theorem Balanced.nil : Balanced ([] : SignedWord b) := fun _ => rfl

theorem Balanced.append (u : Balanced p) (v : Balanced q) : Balanced (p ++ q) := by
  intro i
  rw [count_append,count_append,u i,v i]

theorem Balanced.inverse (u : Balanced p) : Balanced (CosetWords.inverse p) := by
  intro i
  rw [count_inverse,count_inverse]
  exact (u i).symm

def conjugator (p q : SignedWord b) := (p ++ q) ++ inverse p
def bracket (p q : SignedWord b) := conjugator p q ++ inverse q

theorem conjugator_eval (G : FinGroup n) (S : Fin b → Fin n) (p q) :
    evalWord G S (conjugator p q) = conjugate G (evalWord G S p) (evalWord G S q) := by
  rw [conjugator,eval_append,eval_append,eval_inverse]
  rfl

theorem bracket_eval (G : FinGroup n) (S : Fin b → Fin n) (p q) :
    evalWord G S (bracket p q) = SimpleQuotients.comm G (evalWord G S p) (evalWord G S q) := by
  rw [bracket,eval_append,conjugator_eval,eval_inverse]
  rfl

theorem conjugator_count (i : Fin b) (s : Bool) (p q) :
    count i s (conjugator p q) = count i s q + (count i true p + count i false p) := by
  rw [conjugator,count_append,count_append,count_inverse,Nat.add_comm (count i s p),Nat.add_assoc]
  cases s
  · exact congrArg (_ + ·) (Nat.add_comm _ _)
  rfl

theorem Balanced.conjugator (p : SignedWord b) (h : Balanced q) :
    Balanced (LevelNames.conjugator p q) := by
  intro i
  rw [conjugator_count,conjugator_count,h i]

theorem bracket_zero (p q : SignedWord b) : Balanced (bracket p q) := by
  intro i
  rw [bracket,count_append,count_append,conjugator_count,conjugator_count,count_inverse,count_inverse,
    Nat.add_right_comm,Nat.add_right_comm (count i false q)]
  exact congrArg (· + _) (Nat.add_comm (count i true q) (count i false q))

theorem bracket_short (sub : FiniteSubgroup G H) (u : Short G S H t p) (v : Short G S H t q) :
    Short G S H (4*t) (bracket p q) := by
  constructor
  · unfold Inside
    rw [bracket_eval]
    have a := sub.2.1 _ _ u.1 v.1
    exact sub.2.1 _ _ (sub.2.1 _ _ a (sub.2.2 _ u.1)) (sub.2.2 _ v.1)
  rw [bracket,conjugator,List.length_append,List.length_append,
    List.length_append,inverse_length,inverse_length]
  have eq : 4*t = t+t+t+t := by
    change (3+1)*t = _
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,Nat.one_mul]
  rw [eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add u.2 v.2) u.2) v.2

end

section
variable {X Y : Fin a → Fin m}

/-! ## Conditional signed names for the two types of models -/

theorem same (eq : ∀ i, X i = Y i) (s : Fin m) (B : Test (a+1)) :
    B.Holds T (Coord.extend X s) ↔ B.Holds T (Coord.extend Y s) :=
  Points.holds (π:=id) (fun _ _ => rfl) (fun _ _ h => h) eq s B

theorem order_labels (eq : ∀ i, X i = Y i) {C : Readout.Circuit a c Q}
    {i : Fin c} {σ : Fin m → Fin (ord i)} (ok : C.Labels F T Y i σ) :
    C.Labels F T X i σ :=
  ⟨ok.1,ok.2.1,fun s => ⟨fun j => (same eq s _).trans ((ok.2.2 s).1 j),
    fun j => (same eq s _).trans ((ok.2.2 s).2 j)⟩⟩

theorem natural_labels (eq : ∀ i, X i = Y i) {C : Points.Circuit a Q}
    (ok : C.Labels Y A) : C.Labels X A :=
  ⟨ok.1,ok.2.1,fun s => ⟨fun j => (same eq s _).trans ((ok.2.2 s).1 j),
    fun i j => (same eq s _).trans ((ok.2.2 s).2 i j)⟩⟩

def OrderName (G : FinGroup n) (S : Fin b → Fin n) (H : Fin n → Prop)
    (Z : Fin a → SignedWord b) (C : Readout.Circuit a c Q) (F : ∀ i, FinGroup (ord i))
    (B : Test b) (z : ∀ i, Fin (ord i)) (w : SignedWord b) :=
  ∀ m (T : FinGroup m) π, Hom G H T π → Modelled F T → NonabelianSimple T →
    Readout.Covers (reading G S π Z) → ∀ i σ, C.Labels F T (reading G S π Z) i σ →
      (Holds G S π B → σ (π (evalWord G S w)) = z i) ∧
      (¬Holds G S π B → π (evalWord G S w) = T.one)

def NaturalName (G : FinGroup n) (S : Fin b → Fin n) (H : Fin n → Prop)
    (Z : Fin a → SignedWord b) (C : Points.Circuit a Q) (B : Test b)
    (z : Constants) (w : SignedWord b) :=
  ∀ m (T : FinGroup m) π, Hom G H T π → ∀ d (A : Action T d), 9 ≤ d →
    Error.Covers A (reading G S π Z) → C.Labels (reading G S π Z) A →
      (Holds G S π B → ∀ i, A.act (π (evalWord G S w)) i = z d i) ∧
      (¬Holds G S π B → π (evalWord G S w) = T.one)

def OrderSupply (a r : Nat) (C : Readout.Circuit a c Q) (F : ∀ i, FinGroup (ord i)) :=
  ∀ l (D : Fin a → SignedWord l), (∀ i, (D i).length ≤ 1) →
    ∀ t h (B : Test l), 1 ≤ t → Bounded t h B → ∀ z : ∀ i, Fin (ord i),
    ∃ w, w.length ≤ t*Q^orderExp r*4^h ∧ Naming.OrderName C F D B z w

def NaturalSupply (a r : Nat) (C : Points.Circuit a Q) :=
  ∀ l (D : Fin a → SignedWord l), (∀ i, (D i).length ≤ 1) →
    ∀ t h (B : Test l), 1 ≤ t → Bounded t h B → ∀ z, Admissible Q z →
    ∃ w, w.length ≤ t*Q^naturalExp r*4^h ∧ Naming.NaturalName C D B z w

theorem order {C : Readout.Circuit a c Q} (supply : OrderSupply a r C F)
    (sub : FiniteSubgroup G H) (list : ∀ i, Short G S H t (Z i))
    (height : Bounded t h B) (valid : ∀ z ∈ inputs B, Inside G S H z) (z : ∀ i, Fin (ord i)) :
    ∃ w, Short G S H (Q^orderExp r*4^h*t) w ∧ OrderName G S H Z C F B z w := by
  obtain ⟨l,W,D,B',p⟩ := prepare list height valid
  obtain ⟨w,len,ok⟩ := supply _ D p.cost _ _ _ (Nat.le_refl _) p.height z
  rw [Nat.one_mul] at len
  refine ⟨_,p.short_lift sub len,?_⟩
  intro m T π hom mt st cover i σ labels
  have eq := p.covers m T π
  have all : Readout.Covers (val T (reading G S π W) D) := by
    intro x
    obtain ⟨i,hi⟩ := cover x
    exact ⟨i,(eq i).trans hi⟩
  have atT := ok _ T _ mt st all i σ (order_labels eq labels)
  rw [p.at_level sub hom]
  exact ⟨fun e => atT.1 ((p.test _ T π).mpr e),fun e => atT.2 (fun h => e ((p.test _ T π).mp h))⟩

theorem natural {C : Points.Circuit a Q} (supply : NaturalSupply a r C)
    (sub : FiniteSubgroup G H) (list : ∀ i, Short G S H t (Z i))
    (height : Bounded t h B) (valid : ∀ z ∈ inputs B, Inside G S H z)
    (z : Constants) (good : Admissible Q z) :
    ∃ w, Short G S H (Q^naturalExp r*4^h*t) w ∧ NaturalName G S H Z C B z w := by
  obtain ⟨l,W,D,B',p⟩ := prepare list height valid
  obtain ⟨w,len,ok⟩ := supply _ D p.cost _ _ _ (Nat.le_refl _) p.height z good
  rw [Nat.one_mul] at len
  refine ⟨_,p.short_lift sub len,?_⟩
  intro m T π hom d A low cover labels
  have eq := p.covers m T π
  have all : Error.Covers A (val T (reading G S π W) D) := by
    intro x
    obtain ⟨i,hi⟩ := cover x
    exact ⟨i,fun j => by rw [eq i]; exact hi j⟩
  have atT := ok _ T _ d A low (natural_labels eq labels) all
  rw [p.at_level sub hom]
  exact ⟨fun e => atT.1 ((p.test _ T π).mpr e),fun e => atT.2 (fun h => e ((p.test _ T π).mp h))⟩

end

section
variable {V : ∀ i, (Fin n → Fin (ord i)) → Prop} {o : Fin c} {p q : SignedWord b}

/-! ## One model constant, with the identity on every other model -/

def Value (G : FinGroup n) (S : Fin b → Fin n) (F : ∀ i, FinGroup (ord i))
    (V : ∀ i, (Fin n → Fin (ord i)) → Prop) (o : Fin c) (z : Fin (ord o)) (p : SignedWord b) :=
  (∀ π, V o π → π (evalWord G S p) = z) ∧
  ∀ j, j ≠ o → ∀ π, V j π → π (evalWord G S p) = (F j).one

structure Named (G : FinGroup n) (S : Fin b → Fin n) (H : Fin n → Prop)
    (F : ∀ i, FinGroup (ord i)) (V : ∀ i, (Fin n → Fin (ord i)) → Prop) (t : Nat) : Prop where
  hom : ∀ j π, V j π → Hom G H (F j) π
  get : ∀ o z, ∃ p, Short G S H t p ∧ Value G S F V o z p

theorem always (G : FinGroup n) (S : Fin b → Fin n) (π : Fin n → Fin m) :
    Holds G S π .yes := Eq.refl _

theorem yes (t : Nat) : Bounded t 0 (Test.yes (l:=b)) := .eq (Nat.zero_le _) (Nat.zero_le _)

theorem valid_yes (sub : FiniteSubgroup G H) :
    ∀ z ∈ inputs (.yes : Test b), Inside G S H z := by
  intro z h
  cases h with
  | head => exact sub.1
  | tail _ h =>
    cases h with
    | head => exact sub.1
    | tail _ h => nomatch h

theorem fixed_order {C : Readout.Circuit a c Q} (supply : OrderSupply a r C F)
    (sub : FiniteSubgroup G H) (list : ∀ i, Short G S H t (Z i))
    (simple : ∀ j, NonabelianSimple (F j))
    (given : ∀ j π, V j π → Hom G H (F j) π ∧ Readout.Covers (reading G S π Z) ∧
      C.Labels F (F j) (reading G S π Z) j id) :
    Named G S H F V (Q^orderExp r*t) := by
  refine ⟨fun j π h => (given j π h).1,?_⟩
  intro o z
  let target (j : Fin c) : Fin (ord j) := if e : j = o then e.symm ▸ z else (F j).one
  obtain ⟨p,short,h⟩ := order supply sub list (yes t) (valid_yes sub) target
  rw [Nat.pow_zero,Nat.mul_one] at short
  have eq (j) (π) (ok : V j π) : π (evalWord G S p) = target j := by
    obtain ⟨hom,cover,labels⟩ := given j π ok
    exact (h _ _ π hom (Gate.itself _ j) (simple j) cover j id labels).1 (always G S π)
  refine ⟨p,short,?_,?_⟩
  · intro π h
    rw [eq _ _ h]
    unfold target
    rw [dite_eq_left rfl]
  intro j ne π h
  rw [eq _ _ h]
  unfold target
  rw [dite_eq_right ne]

theorem at_degree (A : Action T d) (alt : Pure.Alternating A) (x : Fin m) (Q) :
    ∃ z : Constants, Admissible Q z ∧ (∀ i, z d i = A.act x i) ∧
      ∀ e, e ≠ d → ∀ i, z e i = i := by
  let z : Constants := fun e => if h : e = d then h.symm ▸ A.act x else id
  refine ⟨z,?_,?_,?_⟩
  · intro e _ _
    unfold z
    by_cases eq : e = d
    · subst e
      rw [dite_eq_left rfl]
      exact alt.even x
    rw [dite_eq_right eq]
    exact Support.even_id
  · intro i
    unfold z
    rw [dite_eq_left rfl]
  intro e ne i
  unfold z
  rw [dite_eq_right ne]
  rfl

theorem fixed_natural {C : Points.Circuit a Q} (supply : NaturalSupply a r C)
    (sub : FiniteSubgroup G H) (list : ∀ i, Short G S H t (Z i))
    {d : Fin c → Nat} (A : ∀ i, Action (F i) (d i))
    (alt : ∀ i, Pure.Alternating (A i)) (distinct : ∀ i j, d i = d j → i = j)
    (given : ∀ j π, V j π → Hom G H (F j) π ∧ 9 ≤ d j ∧
      Error.Covers (A j) (reading G S π Z) ∧ C.Labels (reading G S π Z) (A j)) :
    Named G S H F V (Q^naturalExp r*t) := by
  refine ⟨fun j π h => (given j π h).1,?_⟩
  intro o z
  obtain ⟨target,adm,atO,other⟩ := at_degree (A o) (alt o) z Q
  obtain ⟨p,short,h⟩ := natural supply sub list (yes t) (valid_yes sub) target adm
  rw [Nat.pow_zero,Nat.mul_one] at short
  have eq (j) (π) (ok : V j π) (i) :
      (A j).act (π (evalWord G S p)) i = target (d j) i := by
    obtain ⟨hom,lo,cover,labels⟩ := given j π ok
    exact (h _ _ π hom _ _ lo cover labels).1 (always G S π) i
  refine ⟨p,short,?_,?_⟩
  · exact fun π h => (alt o).faithful _ _ (fun i => (eq o π h i).trans (atO i))
  intro j ne π h
  exact (alt j).faithful _ _ (fun i =>
    (eq j π h i).trans ((other _ (fun e => ne (distinct _ _ e)) i).trans ((A j).one i).symm))

/-! ## Balanced probe names and their conjugates -/

def Clean (G : FinGroup n) (S : Fin b → Fin n) (H : Fin n → Prop) (t : Nat) (p : SignedWord b) :=
  Short G S H t p ∧ Balanced p

theorem Clean.shorter (good : Clean G S H t p) (le : t ≤ v) : Clean G S H v p :=
  ⟨⟨good.1.1,Nat.le_trans good.1.2 le⟩,good.2⟩

theorem Clean.inv (sub : FiniteSubgroup G H) (good : Clean G S H t p) :
    Clean G S H t (inverse p) := by
  refine ⟨⟨?_,?_⟩,good.2.inverse⟩
  · rw [Inside,eval_inverse]
    exact sub.2.2 _ good.1.1
  rw [inverse_length]
  exact good.1.2

theorem Clean.append (sub : FiniteSubgroup G H) (u : Clean G S H j p) (v : Clean G S H t q) :
    Clean G S H (j+t) (p ++ q) := by
  refine ⟨⟨?_,?_⟩,u.2.append v.2⟩
  · rw [Inside,eval_append]
    exact sub.2.1 _ _ u.1.1 v.1.1
  rw [List.length_append]
  exact Nat.add_le_add u.1.2 v.1.2

theorem Clean.empty (sub : FiniteSubgroup G H) : Clean G S H t [] :=
  ⟨⟨sub.1,Nat.zero_le _⟩,Balanced.nil⟩

theorem Clean.conj (norm : NormalIn G Whole H) (p : SignedWord b) (good : Clean G S H t q) :
    Clean G S H (2*p.length+t) (conjugator p q) := by
  refine ⟨⟨?_,?_⟩,good.2.conjugator p⟩
  · rw [Inside,conjugator_eval]
    exact norm.stable _ trivial _ good.1.1
  rw [conjugator,List.length_append,List.length_append,inverse_length,
    Nat.add_right_comm,Nat.two_mul]
  exact Nat.add_le_add_left good.1.2 _

def Inner (G : FinGroup n) (S : Fin b → Fin n) (H : Fin n → Prop)
    (T : FinGroup m) (π : Fin n → Fin m) (w : SignedWord b) (z : Fin m) :=
  ∀ x, H x → π (conjugate G (evalWord G S w) x) = conjugate T z (π x)

def Tracks (G : FinGroup n) (S : Fin b → Fin n) (H : Fin n → Prop)
    (F : ∀ i, FinGroup (ord i)) (V : ∀ i, (Fin n → Fin (ord i)) → Prop) (o : Fin c)
    (w : SignedWord b) (f : Fin (ord o) → Fin (ord o)) (p : SignedWord b) :=
  (∀ π, V o π → ∀ z, Inner G S H (F o) π w z → π (evalWord G S p) = f z) ∧
  ∀ j, j ≠ o → ∀ π, V j π → ∀ z, Inner G S H (F j) π w z → π (evalWord G S p) = (F j).one

theorem comm_map (sub : FiniteSubgroup G H) (hom : Hom G H T π)
    (u : Inside G S H p) (v : Inside G S H q) :
    π (evalWord G S (bracket p q)) =
      SimpleQuotients.comm T (π (evalWord G S p)) (π (evalWord G S q)) := by
  have conj : H (conjugate G (evalWord G S p) (evalWord G S q)) :=
    sub.2.1 _ _ (sub.2.1 _ _ u v) (sub.2.2 _ u)
  rw [bracket_eval,SimpleQuotients.comm,hom _ _ conj (sub.2.2 _ v),hom.conj sub u v,hom.inv sub v]
  rfl

theorem Named.probe (src : Named G S H F V t) (sub : FiniteSubgroup G H)
    (o : Fin c) (x y : Fin (ord o)) :
    ∃ p, Clean G S H (4*t) p ∧ Value G S F V o (SimpleQuotients.comm (F o) x y) p := by
  obtain ⟨u,hu,vu⟩ := src.get o x
  obtain ⟨v,hv,vv⟩ := src.get o y
  refine ⟨bracket u v,⟨bracket_short sub hu hv,bracket_zero _ _⟩,?_,?_⟩
  · intro π e
    rw [comm_map sub (src.hom _ _ e) hu.1 hv.1,vu.1 _ e,vv.1 _ e]
  intro j ne π e
  rw [comm_map sub (src.hom _ _ e) hu.1 hv.1,vu.2 _ ne _ e,Mixed.left_zero]

theorem Value.switch {x : Fin (ord o)} (v : Value G S F V o x q) (inside : Inside G S H q)
    (p : SignedWord b) (flag : Bool) :
    Tracks G S H F V o p (fun z => if flag then conjugate (F o) z x else x)
      (if flag then conjugator p q else q) := by
  cases flag
  · exact ⟨fun π e _ _ => v.1 π e,fun j ne π e _ _ => v.2 j ne π e⟩
  change Tracks _ _ _ _ _ _ _ (fun z => conjugate (F o) z x) (conjugator p q)
  constructor
  · intro π e z inner
    rw [conjugator_eval,inner _ inside,v.1 _ e]
  intro j ne π e z inner
  rw [conjugator_eval,inner _ inside,v.2 _ ne _ e,conjugate_identity]

end

end SWP.LevelNames
