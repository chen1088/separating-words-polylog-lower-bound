import SWP.S07OrbitRouting.Relations.RootPositionPartitions

/-! # Common position lengths and letter alphabets for the two model families

In an alternating group the position test is a single word equality
from the fixed-cost factor reader. Its cost depends on the degree, even
when the order of the alternating group is larger than the model bound.
-/
namespace SWP.RootRelations
open SWP.PositiveWalk
open SWP.Alt (Column Plain value row)
open SWP.CellProof (prod)
open SWP.Support (Action)
variable {n a d v l u Q : Nat} {G : FinGroup n} {A : Action G d}

def EqualityTest (G : FinGroup n) (u : Nat) (P : Fin n → Prop) :=
  ∃ w z : Plain n, w.length ≤ u ∧ z.length ≤ u ∧
    ∀ x, value G x w = value G x z ↔ P x

theorem EqualityTest.fixed (non : ∃ g, g ≠ G.one) (pos : 1 ≤ u) (P : Prop) :
    EqualityTest G u (fun _ => P) := by
  obtain ⟨g,ne⟩ := non
  by_cases h : P
  · exact ⟨[],[],Nat.zero_le _,Nat.zero_le _,fun _ => ⟨fun _ => h,fun _ => rfl⟩⟩
  refine ⟨Alt.lit g,Alt.lit G.one,pos,pos,?_⟩
  intro x
  rw [Alt.lit_value,Alt.lit_value]
  exact ⟨fun e => (ne e).elim,fun e => (h e).elim⟩

theorem EqualityTest.congr {P Q : Fin n → Prop} (h : EqualityTest G u P)
    (eq : ∀ x, P x ↔ Q x) : EqualityTest G u Q := by
  obtain ⟨w,z,a,b,e⟩ := h
  exact ⟨w,z,a,b,fun x => (e x).trans (eq x)⟩

set_option genInjectivity false in
structure Pieces (G : FinGroup n) (l v u : Nat) where
  S : Fin v → Fin n
  part : Fin l → Fin n → Fin v
  spells : ∀ x, x = prod G l (fun i => S (part i x))
  reads : ∀ i j, EqualityTest G u (fun x => part i x = j)

namespace Pieces

theorem evaluation (G : FinGroup n) (S : Fin a → Fin n) (z : Fin l → Fin a) :
    evalPositive G S (List.ofFn z) = prod G l (fun i => S (z i)) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [List.ofFn_succ',List.concat_eq_append,word_eval_append,ih,prod]
    change G.mul _ (G.mul _ G.one) = _
    rw [G.mul_one]

theorem from_columns (S : Fin a → Fin n) (xs : List (Column n a))
    (len : xs.length = l) (spell : ∀ x, evalPositive G S (row xs x) = x)
    (test : ∀ z ∈ xs, ∀ j, EqualityTest G u (fun x => z x = j)) :
    Nonempty (Pieces G l a u) := by
  subst l
  refine ⟨⟨S,xs.get,?_,fun i j => test _ (List.get_mem _ i) j⟩⟩
  intro x
  rw [← evaluation G S (fun i => xs.get i x)]
  have eq : List.ofFn (fun i => xs.get i x) = row xs x := by
    exact (List.map_ofFn (f:=xs.get) (g:=fun z => z x)).symm.trans
      (congrArg (List.map (fun z => z x)) (List.ofFn_get xs))
  rw [eq,spell]

theorem padded (simple : SimpleQuotients.NonabelianSimple G) (pos : 1 ≤ u)
    (S : Fin a → Fin n) (unit : ∃ i, S i = G.one) (few : a ≤ v)
    (xs : List (Column n a)) (len : xs.length ≤ l)
    (spell : ∀ x, evalPositive G S (row xs x) = x)
    (test : ∀ z ∈ xs, ∀ j, EqualityTest G u (fun x => z x = j)) :
    Nonempty (Pieces G l v u) := by
  obtain ⟨e,one⟩ := unit
  let ys := xs ++ List.replicate (l-xs.length) (fun _ : Fin n => e)
  have length : ys.length = l := by simp [ys,Nat.add_sub_of_le len]
  have padded_spell (x) : evalPositive G S (row ys x) = x := by
    have repeat_one (k) : evalPositive G S (List.replicate k e) = G.one := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ,evalPositive,one,ih,G.one_mul]
    unfold ys
    rw [Alt.row_append,word_eval_append,spell,row,List.map_replicate,
      repeat_one,G.mul_one]
  have padded_test (z) (hz : z ∈ ys) (j) : EqualityTest G u (fun x => z x = j) := by
    rcases List.mem_append.mp hz with old | extra
    · exact test z old j
    have eq := (List.mem_replicate.mp extra).2
    subst z
    exact EqualityTest.fixed (Coord.nonidentity simple) pos _
  obtain ⟨p⟩ := from_columns S ys length padded_spell padded_test
  let f := Fin.castLE few
  let T (j : Fin v) := if h : j.val < a then p.S ⟨j.val,h⟩ else G.one
  have at_f (i) : T (f i) = p.S i := by
    unfold T
    rw [dite_eq_left (show (f i).val < a from i.isLt)]
    rfl
  refine ⟨⟨T,fun i x => f (p.part i x),?_,?_⟩⟩
  · intro x
    exact (p.spells x).trans (congrArg (prod G l) (funext fun i => (at_f _).symm))
  intro i j
  by_cases h : ∃ y, f y = j
  · obtain ⟨y,rfl⟩ := h
    exact (p.reads i y).congr (fun x => ⟨congrArg f,fun eq => Fin.ext (congrArg (@Fin.val v) eq)⟩)
  exact (EqualityTest.fixed (Coord.nonidentity simple) pos False).congr
    (fun _ => ⟨False.elim,fun e => h ⟨_,e⟩⟩)

theorem order (simple : SimpleQuotients.NonabelianSimple G) (big : 2 ≤ Q) (size : n ≤ Q) :
    Nonempty (Pieces G (Q^2) (Q^4) (Q^Alt.readerCost)) := by
  have pos : 0 < Q := by omega
  have room : 1 ≤ Q^Alt.readerCost := Nat.pow_pos pos
  refine padded simple room id ⟨G.one,rfl⟩
    (Nat.le_trans size (Nat.le_self_pow (by decide) Q)) [id] (Nat.pow_pos pos) ?_ ?_
  · intro x
    exact G.mul_one _
  intro z hz j
  rw [List.mem_singleton.mp hz]
  refine ⟨Alt.var n,Alt.lit j,room,room,?_⟩
  intro x
  rw [Alt.var_value,Alt.lit_value]
  rfl

theorem natural (simple : SimpleQuotients.NonabelianSimple G) (low : 10 ≤ d) (le : d ≤ Q)
    (alt : Pure.Alternating A) : Nonempty (Pieces G (Q^2) (Q^4) (Q^Alt.readerCost)) := by
  obtain ⟨a,S,list⟩ := Cycles.list_exists alt
  obtain ⟨xs,len,spell,test⟩ := Alt.factors low alt list
  have base : Alt.Basis A S := ⟨low,alt,list⟩
  have room : 1 ≤ Q^Alt.readerCost := Nat.pow_pos (by omega)
  refine padded simple room S list.unit (Nat.le_trans base.alphabet (Nat.pow_le_pow_left le _))
    xs (Nat.le_trans (Nat.le_of_eq len) (Nat.pow_le_pow_left le _)) spell ?_
  intro z hz j
  obtain ⟨b,ne⟩ := Coord.nonidentity simple
  obtain ⟨w,short,e⟩ := test z hz (fun i => if i = j then G.one else b)
  refine ⟨w,Alt.lit G.one,Nat.le_trans short (Nat.pow_le_pow_left le _),room,?_⟩
  intro x
  rw [Alt.lit_value,e]
  by_cases eq : z x = j
  · simp only [eq,ite_true]
  simp [eq,ne]

end Pieces
end SWP.RootRelations
