import SWP.S03GroupWords.SimpleGroups.MixedIdentity

/-! # Two-input tests from the full conjugation list -/

namespace SWP.Mixed
open SWP.PositiveWalk SWP.Sampling SWP.Interval
open SWP.Affine (gp gp_mul)
variable {n a b k u t : Nat} {G : FinGroup n} {S : Fin a → Fin n}

theorem center (simple : SimpleQuotients.NonabelianSimple G) {x : Fin n}
    (central : ∀ z, conjugate G x z = z) : x = G.one := by
  let C := Minimal.Commutes G CosetWords.Whole
  have whole : SimpleQuotients.Normal G CosetWords.Whole :=
    SimpleQuotients.normal_of_closed _ _ (CosetWords.whole_subgroup G) (fun _ _ _ => True.intro)
  have normal : SimpleQuotients.Normal G C := SimpleQuotients.normal_of_closed _ _ (Minimal.comm_group _ _)
    (fun g _ h => Minimal.commutes_conj whole h g)
  by_cases eq : x = G.one
  · exact eq
  · have full := simple.2 C normal ⟨x,fun y _ => central y,eq⟩
    obtain ⟨a,b,ne⟩ := simple.1
    exact (ne ((Counting.commuting G a b).mp (full a b True.intro))).elim

theorem separate (simple : SimpleQuotients.NonabelianSimple G) {x y : Fin n} (ne : x ≠ y) :
    ∃ z, conjugate G x z ≠ conjugate G y z := by
  rcases Counting.casesOf (fun z => conjugate G x z ≠ conjugate G y z) with yes|none
  · exact yes
  have eq := center simple (x := G.mul (G.inv y) x) (by
    intro z
    have same : conjugate G x z = conjugate G y z := Decidable.byContradiction (none z)
    rw [conjugate_mul,same,← conjugate_mul,G.inv_mul,conjugate_one])
  have e := congrArg (G.mul y) eq
  change G.mul y (G.mul (G.inv y) x) = G.mul y G.one at e
  rw [← G.mul_assoc,G.mul_inv,G.one_mul,G.mul_one] at e
  exact (ne e).elim

def const (a : Fin n) : Word n := [(a,false,true)]

theorem eval_const (G : FinGroup n) (x a : Fin n) : eval G id x (const a) = a :=
  G.mul_one a

def delta (G : FinGroup n) (y z : Fin n) : Word n :=
  [(z,true,true),(conjugate G y z,false,false)]

theorem eval_delta (G : FinGroup n) (x y z : Fin n) :
    eval G id x (delta G y z) = G.mul (conjugate G x z) (G.inv (conjugate G y z)) :=
  congrArg (G.mul _) (G.mul_one _)

/-- Lift one signed conjugate of the two-letter difference. -/
def atom (G : FinGroup n) (y z u : Fin n) : Word n :=
  const u ++ delta G y z ++ rev (const u)

theorem eval_atom (G : FinGroup n) (x y z u : Fin n) :
    eval G id x (atom G y z u) = conjugate G u (eval G id x (delta G y z)) := by
  rw [atom,append,append,rev_eval,eval_const]
  rfl

def lift (G : FinGroup n) (y z : Fin n) : SignedWord n → Word n
  | [] => []
  | (u,t)::w => (if t then atom G y z u else rev (atom G y z u)) ++ lift G y z w

theorem lift_len (G : FinGroup n) (y z : Fin n) (w : SignedWord n) :
    (lift G y z w).length = w.length*4 := by
  induction w with
  | nil => exact (Nat.zero_mul _).symm
  | cons e w ih =>
    obtain ⟨u,t⟩ := e
    rw [lift,List.length_append,ih,List.length_cons,Nat.succ_mul w.length,
      Nat.add_comm (w.length*4)]
    cases t <;> rfl

theorem lift_eval (G : FinGroup n) (x y z : Fin n) (w : SignedWord n) :
    eval G id x (lift G y z w) =
      evalWord G (fun u => conjugate G u (eval G id x (delta G y z))) w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨u,t⟩ := e
    rw [lift,append,ih]
    cases t with
    | true => exact congrArg (fun s => G.mul s _) (eval_atom G x y z u)
    | false => exact congrArg (fun s => G.mul s _) ((rev_eval G id x _).trans
        (congrArg G.inv (eval_atom G x y z u)))

theorem lift_zero (G : FinGroup n) (y z : Fin n) (w : SignedWord n) :
    eval G id y (lift G y z w) = G.one := by
  rw [lift_eval,eval_delta,G.mul_inv]
  induction w with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨u,t⟩ := e
    rw [evalWord,ih,G.mul_one]
    cases t with
    | true => exact conjugate_identity _ _
    | false => exact (congrArg G.inv (conjugate_identity _ _)).trans (inv_one G)

theorem pair (simple : SimpleQuotients.NonabelianSimple G) : PairTest G id (n*4) := by
  intro x y ne t
  obtain ⟨z,miss⟩ := separate simple ne
  have live : eval G id x (delta G y z) ≠ G.one := by
    rw [eval_delta]
    exact fun h => miss ((SimpleQuotients.ratio_one _ _ _).mp h)
  obtain ⟨u,len,e⟩ := Powers.cayley_short (Powers.conjugates_generate simple.2 live) t
  refine ⟨lift G y z u,?_,(lift_eval G x y z u).trans e,lift_zero G y z u⟩
  rw [lift_len]
  exact Nat.mul_le_mul_right 4 (Nat.le_trans len (Nat.sub_le _ _))

/-! ## Reader data for every nonabelian finite simple group -/

/-- All the reader data inequalities are literal integer inequalities.
The logarithmic bound uses n ≤ 2^A. The same ordering S is used throughout. -/
structure Data (G : FinGroup n) (S : Fin a → Fin n) (A : Nat) : Prop where
  distinct : ∀ i j, S i = S j → i = j
  unit : ∃ i, S i = G.one
  closed : Closed G S
  normal : ∀ x i, ∃ j, S j = conjugate G x (S i)
  big : 2 ≤ A
  order : n ≤ 2^A
  count : a ≤ A
  spell : ∀ x, ∃ w : PositiveWord a, w.length ≤ A ∧ evalPositive G S w = x
  comm : ∀ i, ∃ j k, SimpleQuotients.comm G (S j) (S k) = S i
  reads : ∃ w : Word a, w.length ≤ A ∧ Reader G S w
  identities : ∀ b, A ≤ b → Identity G b
  returns : ∃ b, A ≤ b ∧ b ≤ 2*A ∧ ∀ i, gp G (S i) b = S i

theorem nontrivial (simple : SimpleQuotients.NonabelianSimple G) : 2 ≤ n := by
  obtain ⟨x,y,h⟩ := simple.1
  apply Nat.le_of_not_gt
  intro lt
  have e (z : Fin n) : z.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
    (Nat.lt_of_lt_of_le z.isLt (Nat.le_of_lt_succ lt)))
  exact h (Fin.ext ((e _).trans (e _).symm))

theorem tree_price (big : 2 ≤ n) (low : 2^t < 2*n) :
    n*(4^t*(n*4)) ≤ n^8 := by
  have a := Nat.le_trans (Nat.le_of_lt low) (Nat.mul_le_mul_right n big)
  rw [← Nat.pow_two] at a
  have size : 4^t ≤ n^4 := by
    have h := Nat.pow_le_pow_left a 2
    rw [← Nat.pow_mul, Nat.mul_comm t 2, Nat.pow_mul 2 2,
      ← Nat.pow_mul n 2 2] at h
    exact h
  have c : n*4 ≤ n^3 := by
    rw [Nat.mul_comm, Nat.pow_succ n 2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left big 2)
  have le := Nat.mul_le_mul_left n (Nat.mul_le_mul size c)
  rw [← Nat.pow_add, Nat.mul_comm n (n^(4+3)), ← Nat.pow_succ] at le
  exact le

theorem full_reader (simple : SimpleQuotients.NonabelianSimple G) (ore : Ore G) :
    ∃ w : Word n, w.length ≤ n^8 ∧ Reader G id w := by
  have big := nontrivial simple
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  obtain ⟨t,_,fit,low⟩ := Signature.ceil pos (Nat.le_of_lt Nat.lt_two_pow_self)
  have constant (z : Fin n) : ∃ w : Word n, w.length ≤ n*4 ∧ ∀ x, eval G id x w = z :=
    ⟨const z, Nat.mul_pos pos (by decide), fun x => eval_const G x z⟩
  obtain ⟨w,size,h⟩ := finite_reader ore (pair simple) constant fit
  exact ⟨w,Nat.le_trans size (tree_price big low),h⟩

theorem returns (G : FinGroup n) (k : Nat) (x : Fin n) : gp G x (n*k+1) = x := by
  rw [gp,gp_mul,period,gp_unit,G.one_mul]

/-- Proposition 3.13. A.2 is explicit. The balanced tree specializes to
these two lists and needs no separate lookup or diameter assumption. -/
theorem simple_data (simple : SimpleQuotients.NonabelianSimple G) (ore : Ore G) :
    Data G id (n^10) := by
  have big := nontrivial simple
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  have le : n ≤ n^10 := by
    have h := Nat.pow_le_pow_right pos (by decide : 1 ≤ 10)
    rwa [Nat.pow_one] at h
  have large := Nat.le_trans big le
  have one := Nat.le_trans (by decide : 1 ≤ 2) large
  obtain ⟨w,len,reader⟩ := full_reader simple ore
  have closed : Closed G id := fun i => ⟨G.inv i,rfl⟩
  refine ⟨fun _ _ h => h,⟨G.one,rfl⟩,closed,fun x i => ⟨conjugate G x i,rfl⟩,
    large, Nat.le_trans le (Nat.le_of_lt Nat.lt_two_pow_self),le,
    fun x => ⟨[x],one,G.mul_one _⟩,fun i => ore i,
    ⟨w,Nat.le_trans len (Nat.pow_le_pow_right pos (by decide)),reader⟩,?_,?_⟩
  · intro b lb
    apply mixed closed (prescribe G id) reader
    have h := Nat.mul_le_mul_right n len
    rw [← Nat.pow_succ] at h
    have lt : n^9 < n^10 := by
      rw [Nat.pow_succ n 9]
      apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left _ big)
      rw [Nat.mul_two]
      exact Nat.lt_add_of_pos_right (Nat.pow_pos pos)
    exact Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le lt lb)
  · refine ⟨n^10+1,Nat.le_succ _,?_,?_⟩
    · rw [Nat.two_mul]
      exact Nat.add_le_add_left one _
    · intro i
      rw [Nat.pow_succ n 9,Nat.mul_comm (n^9)]
      exact returns G _ _

end SWP.Mixed
