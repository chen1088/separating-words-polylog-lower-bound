import SWP.S07OrbitRouting.Readers.LevelNamesTests
import SWP.S06FactorActions.Models.ModelProbes

/-! # Substitution into a mixed reader without adding signed counts -/

namespace SWP.LevelNames
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.CosetWords (Whole inverse eval_append eval_inverse)
open SWP.SimpleQuotients (NonabelianSimple)
open SWP.Gate (Test Bounded val)
open SWP.Naming (orderExp)
variable {a b c d e f h i j k m n r s t u v w C K L M Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {H : Fin n → Prop} {π : Fin n → Fin m} {Z : Fin a → SignedWord b}
  {B : Test b} {ord : Fin c → Nat} {F : ∀ i, FinGroup (ord i)}

section
variable {V : ∀ i, (Fin n → Fin (ord i)) → Prop} {o : Fin c} {p q : SignedWord b}
variable {X Y : Fin (ord o) → Fin (ord o)} {w : SignedWord b}

theorem Tracks.empty (src : Named G S H F V t) (sub : FiniteSubgroup G H) :
    Tracks G S H F V o w (fun _ => (F o).one) [] :=
  ⟨fun π e _ _ => (src.hom _ π e).one sub,fun _ _ π e _ _ => (src.hom _ π e).one sub⟩

theorem Tracks.inv (src : Named G S H F V t) (sub : FiniteSubgroup G H)
    (u : Inside G S H p) (ok : Tracks G S H F V o w X p) :
    Tracks G S H F V o w (fun z => (F o).inv (X z)) (inverse p) := by
  constructor
  · intro π e z inner
    rw [eval_inverse,(src.hom _ π e).inv sub u,ok.1 _ e z inner]
  intro j ne π e z inner
  rw [eval_inverse,(src.hom _ π e).inv sub u,ok.2 j ne _ e z inner,inv_one]

theorem Tracks.append (src : Named G S H F V t)
    (u : Inside G S H p) (v : Inside G S H q) (left : Tracks G S H F V o w X p)
    (right : Tracks G S H F V o w Y q) :
    Tracks G S H F V o w (fun z => (F o).mul (X z) (Y z)) (p ++ q) := by
  constructor
  · intro π e z inner
    rw [eval_append,src.hom _ π e _ _ u v,left.1 _ e z inner,right.1 _ e z inner]
  intro j ne π e z inner
  rw [eval_append,src.hom _ π e _ _ u v,left.2 j ne _ e z inner,right.2 j ne _ e z inner,
    (F j).mul_one]

def price (t : Nat) (w : SignedWord b) := 2*w.length+4*t

variable {D : Fin a → Fin (ord o)}

theorem step (src : Named G S H F V t) (norm : NormalIn G Whole H)
    (comm : ∀ i, ∃ j k, SimpleQuotients.comm (F o) (D j) (D k) = D i)
    (w : SignedWord b) (s : Mixed.Letter a) :
    ∃ u, Clean G S H (price t w) u ∧
      Tracks G S H F V o w (fun z => Mixed.readLetter (F o) D z s) u := by
  obtain ⟨i,f,e⟩ := s
  obtain ⟨j,k,eq⟩ := comm i
  obtain ⟨u,short,ok⟩ := src.probe norm.group o (D j) (D k)
  rw [eq] at ok
  have read := ok.switch short.1.1 w f
  have cost : Clean G S H (price t w) (if f then conjugator w u else u) := by
    cases f
    · exact short.shorter (Nat.le_add_left _ _)
    exact Clean.conj norm w short
  cases e
  · exact ⟨_,cost.inv norm.group,read.inv src norm.group cost.1.1⟩
  exact ⟨_,cost,read⟩

theorem run (src : Named G S H F V t) (norm : NormalIn G Whole H)
    (comm : ∀ i, ∃ j k, SimpleQuotients.comm (F o) (D j) (D k) = D i)
    (w : SignedWord b) (L : Mixed.Word a) :
    ∃ u, Clean G S H (L.length*price t w) u ∧
      Tracks G S H F V o w (fun z => Mixed.eval (F o) D z L) u := by
  induction L with
  | nil => exact ⟨[],Clean.empty norm.group,Tracks.empty src norm.group⟩
  | cons s L ih =>
    obtain ⟨u,hu,ok⟩ := step src norm comm w s
    obtain ⟨v,hv,done⟩ := ih
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact ⟨_,Clean.append norm.group hu hv,Tracks.append src hu.1.1 hv.1.1 ok done⟩

def Readers (F : ∀ i, FinGroup (ord i)) (M : Nat) :=
  ∀ o, ∃ a, ∃ D : Fin a → Fin (ord o), ∃ u ≤ M, Mixed.Data (F o) D u

theorem factor (src : Named G S H F V t) (norm : NormalIn G Whole H)
    (read : Readers F M) (w : SignedWord b) (o : Fin c) :
    ∃ u, Clean G S H (M*price t w) u ∧ Tracks G S H F V o w (F o).inv u := by
  obtain ⟨a,D,u,le,h⟩ := read o
  obtain ⟨L,len,val⟩ := h.reads
  obtain ⟨p,short,ok⟩ := run src norm h.comm w L
  have rev := ok.inv src norm.group short.1.1
  refine ⟨inverse p,(short.inv norm.group).shorter (Nat.mul_le_mul_right _ (Nat.le_trans len le)),
    ?_,rev.2⟩
  intro π e z inner
  exact (rev.1 _ e z inner).trans (congrArg (F o).inv (val z))

end

section
variable {V : ∀ i, (Fin n → Fin (ord i)) → Prop} {o : Fin c} {p q : SignedWord b}
open SWP.Naming (join)
variable {L : Fin k → SignedWord b}

/-! ## Simultaneous inner-action correction with vanishing signed counts -/

theorem clean_join (sub : FiniteSubgroup G H) (h : ∀ i, Clean G S H t (L i)) :
    Clean G S H (k*t) (join k L) := by
  induction k with
  | zero => exact Clean.empty sub
  | succ k ih =>
    rw [join,Nat.succ_mul]
    exact Clean.append sub (ih (fun i => h i.castSucc)) (h _)

theorem all_off (sub : FiniteSubgroup G H) (hom : Hom G H T π)
    (ok : ∀ i, Clean G S H t (L i)) (e : ∀ i, π (evalWord G S (L i)) = T.one) :
    π (evalWord G S (join k L)) = T.one := by
  induction k with
  | zero => exact hom.one sub
  | succ k ih =>
    have init (i : Fin k) := ok i.castSucc
    rw [join,eval_append,hom _ _ (clean_join sub init).1.1 (ok _).1.1,
      ih init (fun i => e i.castSucc),e,T.mul_one]

theorem one_active (sub : FiniteSubgroup G H) (hom : Hom G H T π)
    (ok : ∀ i, Clean G S H t (L i)) (u : Fin k)
    (e : ∀ i, i ≠ u → π (evalWord G S (L i)) = T.one) :
    π (evalWord G S (join k L)) = π (evalWord G S (L u)) := by
  induction k with
  | zero => exact Fin.elim0 u
  | succ k ih =>
    have init (i : Fin k) := ok i.castSucc
    rw [join,eval_append,hom _ _ (clean_join sub init).1.1 (ok _).1.1]
    have ne (i : Fin k) : i.castSucc ≠ Fin.last k :=
      fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
    rcases Coord.split u with rfl | ⟨u,rfl⟩
    · rw [all_off sub hom init (fun i => e _ (ne i)),T.one_mul]
    rw [e _ (Ne.symm (ne u)),T.mul_one]
    exact ih init u (fun i h => e _ (fun eq => h (Fin.ext (congrArg (@Fin.val (k+1)) eq))))

def Correction (G : FinGroup n) (S : Fin b → Fin n) (H : Fin n → Prop)
    (F : ∀ i, FinGroup (ord i)) (V : ∀ i, (Fin n → Fin (ord i)) → Prop)
    (w p : SignedWord b) :=
  ∀ i π, V i π → ∀ z, Inner G S H (F i) π w z → π (evalWord G S p) = (F i).inv z

theorem correction (src : Named G S H F V t) (norm : NormalIn G Whole H) (read : Readers F M)
    (w : SignedWord b) :
    ∃ p, Clean G S H (c*(M*price t w)) p ∧ Correction G S H F V w p := by
  obtain ⟨L,h⟩ := CosetWords.finite_selection
    (fun o p => Clean G S H (M*price t w) p ∧ Tracks G S H F V o w (F o).inv p)
    (factor src norm read w)
  have clean (i) := (h i).1
  refine ⟨_,clean_join norm.group clean,?_⟩
  intro i π ok z inner
  have off (j) (ne : j ≠ i) := (h j).2.2 i (Ne.symm ne) π ok z inner
  exact (one_active norm.group (src.hom i π ok) clean i off).trans ((h i).2.1 π ok z inner)

end

/-! ## Length on the two integer logarithm scales -/

theorem pow2 (h : Q ≤ 2^(i*L)) (d : Nat) : Q^d ≤ 2^((d*i)*L) := by
  have e := Nat.pow_le_pow_left h d
  rw [← Nat.pow_mul,Nat.mul_comm (i*L) d,← Nat.mul_assoc] at e
  exact e

theorem combine (x : a ≤ 2^(i*L)) (y : b ≤ 2^(j*L)) : a*b ≤ 2^((i+j)*L) := by
  rw [Nat.add_mul,Nat.pow_add]
  exact Nat.mul_le_mul x y

theorem test_cost (le : h ≤ j*L) : 4^h ≤ 2^((2*j)*L) := by
  change (2^2)^h ≤ _
  rw [← Nat.pow_mul,Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 le)

theorem names_cost (base : Q ≤ 2^(i*L)) (depth : h ≤ j*L) (list : t ≤ 2^(u*L)) (r) :
    Q^r * 4^h * t ≤ 2^((r*i+2*j+u)*L) :=
  combine (combine (pow2 base r) (test_cost depth)) list

theorem bounded {p : SignedWord b} (z : Short G S H t p) (le : t ≤ u) :
    Short G S H u p := ⟨z.1,Nat.le_trans z.2 le⟩

section
variable {V : ∀ i, (Fin n → Fin (ord i)) → Prop} {o : Fin c} {p q : SignedWord b}

/-! ## Lemmas 7.18 and 7.19, conditional names and removal of inner actions -/

theorem scaled_order {C : Readout.Circuit a c Q} (supply : OrderSupply a r C F)
    (sub : FiniteSubgroup G H) (list : ∀ i, Short G S H t (Z i))
    (height : Bounded t h B) (valid : ∀ z ∈ inputs B, Inside G S H z) (z : ∀ i, Fin (ord i))
    (base : Q ≤ 2^(i*L)) (depth : h ≤ j*L) (cost : t ≤ 2^(u*L)) :
    ∃ w, Short G S H (2^((orderExp r*i+2*j+u)*L)) w ∧ OrderName G S H Z C F B z w := by
  obtain ⟨w,len,ok⟩ := order supply sub list height valid z
  exact ⟨w,bounded len (names_cost base depth cost _),ok⟩

/-- Use the actual mixed readers of 6.20 and the named commutator
operands of 7.18. All size exponents precede the level and the word. -/
theorem readers {Ξ : Degree.Family} {E₀ cut : Nat}
    (classify : ModelProbes.Classified Ξ M E₀ K C cut u v) (inputs : ModelProbes.SimpleInputs) :
    ∃ j, ∀ k c (ord : Fin c → Nat) (F : ∀ i, FinGroup (ord i)),
      (∀ i, NonabelianSimple (F i)) → (∀ i, ∃ d, Degree (F i) d ∧ d ≤ k) →
      Readers F (k^j) := by
  obtain ⟨j,all⟩ := ModelProbes.models classify inputs
  refine ⟨j,?_⟩
  intro k c ord F simple deg i
  obtain ⟨a,Y,_,_,_,_,p⟩ := all k _ _ (simple i) (deg i)
  exact ⟨a,Y,p.reader⟩

end

end SWP.LevelNames
