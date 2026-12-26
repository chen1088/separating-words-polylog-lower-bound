import SWP.S03GroupWords.Classical.Minimal
import SWP.S03GroupWords.Permutations.QuotientActions

/-! # Generating three-cycles from overlapping supports -/

namespace SWP.Extract

open SWP.PositiveWalk SWP.Counting SWP.Pure
open SWP.Support (Action)
open SWP.Powers (Span span_subgroup)
variable {n m d r k j : Nat} {G : FinGroup n} {A : Action G d} {Q : Fin n → Prop}
  {U : Fin d → Prop} {x y z g : Fin n} {a b c i v w : Fin d}

section

def Ratio (G : FinGroup n) (Q : Fin n → Prop) (x : Fin n) := ∃ a, Q a ∧ Q (G.mul a x)

instance ratioDec (G : FinGroup n) (Q : Fin n → Prop) [DecidablePred Q] :
    DecidablePred (Ratio G Q) := fun x => existsDec (fun a => Q a ∧ Q (G.mul a x))

theorem Ratio.pair (h : Ratio G Q x) : ∃ a b, Q a ∧ Q b ∧ G.mul (G.inv a) b = x := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,_,ha,he,by rw [← G.mul_assoc,G.inv_mul,G.one_mul]⟩

variable [DecidablePred Q]

def alphabet (G : FinGroup n) (Q : Fin n → Prop) [DecidablePred Q] (x) :=
  if Ratio G Q x then x else G.one

abbrev Generated (G : FinGroup n) (Q : Fin n → Prop) [DecidablePred Q] := Span G (alphabet G Q)

def Power (G : FinGroup n) (Q : Fin n → Prop) [DecidablePred Q] (k : Nat) (x : Fin n) :=
  ∃ u : SignedWord n, u.length ≤ k ∧ evalWord G (alphabet G Q) u = x

theorem power_test (G : FinGroup n) (Q : Fin n → Prop) [DecidablePred Q] (k x) :
    Power G Q k x ↔ CosetWords.Covers G (fun z => z = x) (CosetWords.UnitSub G) (alphabet G Q) k := by
  constructor
  · rintro ⟨w,h,e⟩ _ rfl
    exact ⟨w,h,(CosetWords.same_unit G _ _).mpr e.symm⟩
  · intro f
    obtain ⟨w,h,e⟩ := f x rfl
    exact ⟨w,h,((CosetWords.same_unit G _ _).mp e).symm⟩

instance powerDec (G : FinGroup n) (Q : Fin n → Prop) [DecidablePred Q] (k) :
    DecidablePred (Power G Q k) := fun x =>
  match CosetWords.coversDecision G (fun z => z = x) (CosetWords.UnitSub G) (alphabet G Q) k with
  | .isTrue h => .isTrue ((power_test G Q k x).mpr h)
  | .isFalse h => .isFalse (fun u => h ((power_test G Q k x).mp u))

theorem Ratio.short (h : Ratio G Q x) : Power G Q 1 x := by
  refine ⟨[(x,true)],Nat.le_refl _,?_⟩
  rw [CosetWords.eval_single]
  change alphabet G Q x = x
  rw [alphabet,ite_eq_left h]

theorem Power.generated (h : Power G Q k x) : Generated G Q x := by
  obtain ⟨u,_,e⟩ := h
  exact ⟨u,e⟩

theorem Power.mono (h : Power G Q k x) (le : k ≤ j) : Power G Q j x := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨u,Nat.le_trans hu le,e⟩

theorem Power.inv (h : Power G Q k x) : Power G Q k (G.inv x) := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨CosetWords.inverse u,by rwa [CosetWords.inverse_length],by rw [CosetWords.eval_inverse,e]⟩

theorem append_len {α : Type} (u v : List α) : (u ++ v).length = u.length + v.length := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons a u ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem Power.mul (hx : Power G Q k x) (hy : Power G Q j y) : Power G Q (k+j) (G.mul x y) := by
  obtain ⟨u,hu,eu⟩ := hx
  obtain ⟨v,hv,ev⟩ := hy
  exact ⟨u++v,by rw [append_len]; exact Nat.add_le_add hu hv,by rw [CosetWords.eval_append,eu,ev]⟩

end

section

theorem turn (t : Triple a b c) (i : Fin d) : cycle a b c i = cycle b c a i := by
  by_cases ha : i = a
  · rw [ha,cycle_a t,cycle_c (triple_rotate t)]
  by_cases hb : i = b
  · rw [hb,cycle_b,cycle_a (triple_rotate t)]
  by_cases hc : i = c
  · rw [hc,cycle_c t,cycle_b]
  rw [cycle_fixed ha hb hc,cycle_fixed hb hc ha]

theorem triple_map (A : Action G d) (g) (t : Triple a b c) :
    Triple (A.act g a) (A.act g b) (A.act g c) :=
  ⟨fun e => t.1 (A.inj g _ _ e),fun e => t.2.1 (A.inj g _ _ e),
    fun e => t.2.2 (A.inj g _ _ e)⟩

def Edge (A : Action G d) (Q : Fin n → Prop) [DecidablePred Q] (a b c : Fin d) :=
  Triple a b c ∧ ∃ g, Generated G Q g ∧
    ∃ x, Power G Q 8 x ∧ ∀ i, A.act (conjugate G g x) i = cycle a b c i

variable [DecidablePred Q]

instance edgeDec (A : Action G d) (Q : Fin n → Prop) [DecidablePred Q] (a b : Fin d) :
    DecidablePred (Edge A Q a b) := by
  intro c
  unfold Edge Triple
  letI f (g : Fin n) : Decidable (∃ x, Power G Q 8 x ∧
      ∀ i, A.act (conjugate G g x) i = cycle a b c i) :=
    existsDec (fun x => Power G Q 8 x ∧ ∀ i, A.act (conjugate G g x) i = cycle a b c i)
  letI h : Decidable (∃ g, Generated G Q g ∧
      ∃ x, Power G Q 8 x ∧ ∀ i, A.act (conjugate G g x) i = cycle a b c i) :=
    existsDec (fun g => Generated G Q g ∧
      ∃ x, Power G Q 8 x ∧ ∀ i, A.act (conjugate G g x) i = cycle a b c i)
  exact inferInstance

theorem seed (t : Triple a b c) (h : Power G Q 8 x)
    (act : ∀ i, A.act x i = cycle a b c i) : Edge A Q a b c :=
  ⟨t,G.one,(span_subgroup _ _).1,x,h,by rw [conjugate_one]; exact act⟩

theorem Edge.turn (h : Edge A Q a b c) : Edge A Q b c a := by
  obtain ⟨t,g,hg,x,hx,e⟩ := h
  exact ⟨triple_rotate t,g,hg,x,hx,fun i => (e i).trans (Extract.turn t i)⟩

theorem Edge.rev (h : Edge A Q a b c) : Edge A Q a c b := by
  obtain ⟨t,g,hg,x,hx,e⟩ := h
  refine ⟨triple_reverse t,g,hg,G.inv x,hx.inv,?_⟩
  have hom : KernelTests.Hom G G (conjugate G g) := conjugate_product G g
  intro i
  apply A.inj (conjugate G g x)
  rw [hom.inv,A.redo,e,cycle_undo]

theorem Edge.act (h : Edge A Q a b c) (hg : Generated G Q g) :
    Edge A Q (A.act g a) (A.act g b) (A.act g c) := by
  obtain ⟨t,y,hy,x,hx,e⟩ := h
  refine ⟨triple_map A g t,_,(span_subgroup _ _).2.1 _ _ hg hy,x,hx,?_⟩
  rw [conjugate_mul]
  exact act_conjugate e

theorem Edge.apply (h : Edge A Q a b c) (p : Edge A Q i v w) :
    Edge A Q (cycle a b c i) (cycle a b c v) (cycle a b c w) := by
  obtain ⟨_,g,hg,x,hx,e⟩ := h
  have group := span_subgroup G (alphabet G Q)
  have mem := group.2.1 _ _ (group.2.1 _ _ hg hx.generated) (group.2.2 _ hg)
  rw [← e,← e,← e]
  exact p.act mem

theorem Edge.join (h : Edge A Q a b v) (p : Edge A Q a c w) (t : Triple a b c) :
    Edge A Q a b c := by
  by_cases ev : c = v
  · rwa [ev]
  by_cases ew : b = w
  · rw [ew]; exact p.rev
  have aux := h.apply p
  rw [cycle_a h.1,cycle_fixed t.2.1.symm t.2.2.symm ev] at aux
  by_cases eq : w = v
  · rw [eq,cycle_c h.1] at aux
    exact aux.turn.turn
  rw [cycle_fixed p.1.2.1.symm (Ne.symm ew) eq] at aux
  have common := p.rev.turn.turn
  have out := common.apply aux.turn
  rw [cycle_a common.1,cycle_fixed t.2.2 t.1.symm ew,cycle_c common.1] at out
  exact out.rev

def Linked (A : Action G d) (Q : Fin n → Prop) [DecidablePred Q] (a b : Fin d) :=
  a = b ∨ ∃ c, Edge A Q a b c

instance linkedDec (A : Action G d) (Q : Fin n → Prop) [DecidablePred Q] :
    DecidableRel (Linked A Q) := by
  intro a b
  letI := existsDec (Edge A Q a b)
  unfold Linked
  exact inferInstance

theorem edge_of_linked (ab : Linked A Q a b) (ac : Linked A Q a c) (t : Triple a b c) :
    Edge A Q a b c := by
  rcases ab with e | ⟨v,h⟩
  · exact (t.1 e).elim
  rcases ac with e | ⟨w,p⟩
  · exact (t.2.1 e).elim
  exact h.join p t

theorem Linked.symm (ab : Linked A Q a b) : Linked A Q b a := by
  rcases ab with e | ⟨v,h⟩
  · exact .inl e.symm
  · exact .inr ⟨v,h.turn.rev⟩

theorem linked (A : Action G d) (Q : Fin n → Prop) [DecidablePred Q] :
    Split.Relation (Linked A Q) := by
  refine ⟨fun _ => .inl rfl,fun _ _ e => e.symm,?_⟩
  intro a b c ab bc
  by_cases ac : a = c
  · exact .inl ac
  by_cases e : a = b
  · rwa [e]
  by_cases f : b = c
  · rwa [← f]
  exact .inr ⟨b,(edge_of_linked ab.symm bc ⟨Ne.symm e,f,ac⟩).turn⟩

end

section

def pack (x : Fin n) (y : Fin m) : Fin (n*m) :=
  ⟨x.val*m+y.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left y.isLt _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m x.isLt)⟩

theorem pack_lt {x z : Fin n} {y w : Fin m} (lt : x.val < z.val) :
    (pack x y).val < (pack z w).val := by
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left y.isLt (x.val*m))
  rw [← Nat.succ_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right m lt) (Nat.le_add_right _ _)

theorem unpack {x z : Fin n} {y w : Fin m} (e : pack x y = pack z w) : x = z ∧ y = w := by
  have eq : x = z := Fin.ext (Nat.le_antisymm
    (Nat.le_of_not_lt (fun lt => Nat.ne_of_lt (pack_lt (y:=w) (w:=y) lt) (congrArg Fin.val e.symm)))
    (Nat.le_of_not_lt (fun lt => Nat.ne_of_lt (pack_lt (y:=y) (w:=w) lt) (congrArg Fin.val e))))
  subst z
  exact ⟨rfl,Fin.ext (Nat.add_left_cancel (n:=x.val*m) (congrArg Fin.val e))⟩

def code (A : Action G d) (a b c : Fin d) (g : Fin n) : Fin (d*d*d) :=
  pack (pack (A.act (G.inv g) a) (A.act (G.inv g) b)) (A.act (G.inv g) c)

theorem preimage (A : Action G d) (a : Fin d) (x y : Fin n) :
    A.act (G.inv x) a = A.act (G.inv y) a ↔ A.act (G.mul x (G.inv y)) a = a := by
  constructor
  · intro e
    rw [A.mul,← e,A.redo]
  · intro e
    rw [A.mul] at e
    exact A.inj x _ _ ((A.redo x a).trans e.symm)

theorem coding (A : Action G d) (a b c : Fin d) :
    CosetWords.RightCosets G (fun x => A.act x a = a ∧ A.act x b = b ∧ A.act x c = c)
      (code A a b c) := by
  intro x y
  constructor
  · intro e
    obtain ⟨p,q⟩ := unpack e
    obtain ⟨u,v⟩ := unpack p
    exact ⟨(preimage A a x y).mp u,(preimage A b x y).mp v,(preimage A c x y).mp q⟩
  · rintro ⟨ea,eb,ec⟩
    rw [code,code,(preimage A a x y).mpr ea,(preimage A b x y).mpr eb,(preimage A c x y).mpr ec]

variable [DecidablePred Q]

def CycleAt (A : Action G d) (Q : Fin n → Prop) [DecidablePred Q] (k : Nat) (a b c : Fin d) :=
  ∃ x, Power G Q k x ∧ ∀ i, A.act x i = cycle a b c i

theorem Edge.short (h : Edge A Q a b c) : CycleAt A Q (2*d^3+8) a b c := by
  obtain ⟨_,g,⟨u,rfl⟩,x,hx,hc⟩ := h
  obtain ⟨v,eq,_,le⟩ := CosetWords.simple_path G (alphabet G Q) (coding A a b c) u
  let f := evalWord G (alphabet G Q)
  have pv : Power G Q (d*d*d) (f v) := ⟨v,Nat.le_trans le (Nat.sub_le _ _),rfl⟩
  obtain ⟨ha,hb,he⟩ := (coding A a b c _ _).mp eq
  refine ⟨conjugate G (f v) x,?_,?_⟩
  · have e : d^3 = d*d*d := by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one]
    rw [e,Nat.two_mul,Nat.add_assoc,Nat.add_comm (d*d*d) 8,← Nat.add_assoc]
    exact (pv.mul hx).mul pv.inv
  · intro i
    have out := act_conjugate (x:=G.mul (f v) (G.inv (f u))) hc i
    rw [ha,hb,he,← conjugate_mul,G.mul_assoc,G.inv_mul,G.mul_one] at out
    exact out

end

def Meet (A : Action G d) (x y : Fin n) (a : Fin d) :=
  A.act x a ≠ a ∧ A.act y a ≠ a ∧ ∀ i, A.act x i ≠ i → A.act y i ≠ i → i = a

theorem Meet.swap (h : Meet A x y a) : Meet A y x a :=
  ⟨h.2.1,h.1,fun i l r => h.2.2 i r l⟩

theorem moves_to (h : A.act x a ≠ a) : A.act x (A.act x a) ≠ A.act x a :=
  fun e => h (A.inj x _ _ e)

theorem Meet.fixed (h : Meet A x y a) (mv : A.act x i ≠ i) (ne : i ≠ a) :
    A.act y i = i :=
  (Decidable.em _).elim id (fun bad => (ne (h.2.2 i mv bad)).elim)

theorem Meet.tips (h : Meet A x y a) : A.act y (A.act x a) = A.act x a :=
  h.fixed (moves_to h.1) h.1

theorem Meet.triple (h : Meet A x y a) : Triple a (A.act x a) (A.act y a) :=
  ⟨Ne.symm h.1,Ne.symm h.2.1,fun e => h.1 (A.inj y _ _ (h.tips.trans e))⟩

theorem Meet.product (h : Meet A x y a) (i : Fin d) :
    A.act x (A.act y i) = cycle a (A.act x a) (A.act y a) (A.act y (A.act x i)) := by
  by_cases eq : i = a
  · rw [eq,h.tips,h.swap.tips,cycle_b]
  by_cases l : A.act x i = a
  · have mv : A.act x i ≠ i := fun e => eq (e.symm.trans l)
    rw [h.fixed mv eq,l,cycle_c h.triple]
  by_cases r : A.act y i = a
  · have mv : A.act y i ≠ i := fun e => eq (e.symm.trans r)
    rw [h.swap.fixed mv eq,r,cycle_a h.triple]
  by_cases mv : A.act x i = i
  · rw [mv]
    have fx : A.act x (A.act y i) = A.act y i := by
      by_cases e : A.act y i = i
      · rw [e,mv]
      exact h.swap.fixed (moves_to e) r
    have ne : A.act y i ≠ A.act x a :=
      fun e => eq (A.inj x _ _ (mv.trans (A.inj y _ _ (e.trans h.tips.symm))))
    rw [fx,cycle_fixed r ne (fun e => eq (A.inj y _ _ e))]
  · have ne : A.act x i ≠ A.act y a :=
      fun e => eq (A.inj y _ _ ((h.fixed mv eq).trans (A.inj x _ _ (e.trans h.swap.tips.symm))))
    rw [h.fixed mv eq,h.fixed (moves_to mv) l,cycle_fixed l (fun e => eq (A.inj x _ _ e)) ne]

theorem Meet.cycle (h : Meet A x y a) (i : Fin d) :
    A.act (KernelTests.comm G x y) i = Pure.cycle a (A.act x a) (A.act y a) i := by
  unfold KernelTests.comm conjugate
  rw [A.mul,A.mul,A.mul,h.product,A.redo,A.redo]

section

def Inside (A : Action G d) (U : Fin d → Prop) (g : Fin n) :=
  ∀ i, A.act g i ≠ i → U i

instance insideDec (A : Action G d) (U : Fin d → Prop) [DecidablePred U] :
    DecidablePred (Inside A U) :=
  fun g => inferInstanceAs (Decidable (∀ i, A.act g i ≠ i → U i))

theorem Inside.fix (h : Inside A U g) (out : ¬U i) : A.act g i = i :=
  (Decidable.em _).elim id (fun ne => (out (h i ne)).elim)

theorem Inside.map (h : Inside A U g) (hi : U i) : U (A.act g i) := by
  by_cases eq : A.act g i = i
  · rwa [eq]
  exact h _ (moves_to eq)

variable [DecidablePred Q] [DecidablePred U]

end

end SWP.Extract
