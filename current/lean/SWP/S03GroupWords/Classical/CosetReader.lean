import SWP.S03GroupWords.Classical.CosetReaderSmall

/-! # A fixed section and telescoping over the prefix list -/

namespace SWP.CosetReader
open SWP.PositiveWalk
variable {a b c e f h i j k l m n p q r s t u v w : Nat} {α Ω ι : Type} {I : Ω → ι → Bool}

section
variable {G : FinGroup n} {T : FinGroup m} {π : Fin n → Fin m} {σ : Fin m → Fin n}

structure Section (G : FinGroup n) (T : FinGroup m) (π : Fin n → Fin m)
    (σ : Fin m → Fin n) : Prop where
  one : σ T.one = G.one
  lift : ∀ z, π (σ z) = z

theorem section_exists (ep : SimpleQuotients.Epi G T π) : ∃ σ, Section G T π σ := by
  obtain ⟨f,h⟩ := CosetWords.finite_selection _ ep.onto
  refine ⟨fun z => if z = T.one then G.one else f z,ite_eq_left rfl,?_⟩
  intro z
  by_cases eq : z = T.one
  · rw [ite_eq_left eq,ep.one,eq]
  rw [ite_eq_right eq,h]

def steps (p : List α) : List α → List (List α × α)
  | [] => []
  | i::l => (p,i)::steps (p++[i]) l

theorem step_count (p l : List α) : (steps p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih => rw [steps,List.length_cons,List.length_cons,ih]

theorem prefix_length {p l : List α} {i} (mem : i ∈ steps p l) :
    (i.1++[i.2]).length ≤ p.length+l.length := by
  induction l generalizing p with
  | nil => exact (List.not_mem_nil mem).elim
  | cons a l ih =>
    rw [steps] at mem
    rw [List.length_cons]
    cases mem with
    | head =>
      rw [List.length_append]
      exact Nat.add_le_add_left (Nat.succ_pos _) _
    | tail _ m =>
      have e := ih m
      rw [List.length_append (as:=p),Nat.add_assoc,Nat.add_comm [a].length] at e
      exact e

def change (G : FinGroup n) (σ : Fin m → Fin n) (a b : Fin m) (x : Fin n) :=
  G.mul (G.mul (σ a) x) (G.inv (σ b))

def corrected (G : FinGroup n) (π : Fin n → Fin m) (σ : Fin m → Fin n)
    (F : α → Fin n) (i : List α × α) :=
  change G σ (π (product G F i.1)) (π (product G F (i.1++[i.2]))) (F i.2)

theorem in_kernel (ep : SimpleQuotients.Epi G T π) (sec : Section G T π σ) (F : α → Fin n) (i) :
    π (corrected G π σ F i) = T.one := by
  rw [corrected,change,ep.map_mul,ep.map_mul,ep.inv,sec.lift,sec.lift,
    prod_append,prod_single,ep.map_mul,T.mul_inv]

theorem telescope (G : FinGroup n) (π : Fin n → Fin m) (σ : Fin m → Fin n)
    (F : α → Fin n) (p l : List α) :
    product G (corrected G π σ F) (steps p l) =
      change G σ (π (product G F p)) (π (G.mul (product G F p) (product G F l)))
        (product G F l) := by
  induction l generalizing p with
  | nil =>
    rw [steps,product,product,change,G.mul_one,G.mul_one,G.mul_inv]
  | cons i l ih =>
    rw [steps,product,ih,product]
    change G.mul (change G σ _ (π (product G F (p++[i]))) (F i)) _ = _
    unfold change
    rw [prod_append,prod_single,G.mul_assoc (product G F p),G.mul_assoc _ (G.inv _),
      ← G.mul_assoc (G.inv _),← G.mul_assoc (G.inv _),G.inv_mul,G.one_mul,
      ← G.mul_assoc,← G.mul_assoc]
    exact congrArg (fun x => G.mul x _) (G.mul_assoc _ _ _)

theorem preserves (ep : SimpleQuotients.Epi G T π) (sec : Section G T π σ)
    (F : α → Fin n) (l) (ok : π (product G F l) = T.one) :
    product G (corrected G π σ F) (steps [] l) = product G F l := by
  rw [telescope,change,product,G.one_mul,ep.one,ok,sec.one,G.one_mul,inv_one,G.mul_one]

end

section
open SWP.Pairing
open SWP.Restriction (Bound)
open SWP.SimultaneousLinear (Alphabet Factors)
variable {R : Type} [Field R] {M : Fin n → Mat R r} {label : R → Fin q} {G : FinGroup n}
  {T : FinGroup m} {π : Fin n → Fin m}
variable {F : Ω → α → Fin n} {bits : R → Fin k → Bool}
variable {σ : Fin m → Fin n}

/-! ## A common kernel table using just the incoming coset and the factor -/

def entry (G : FinGroup n) (T : FinGroup m) (π : Fin n → Fin m)
    (σ : Fin m → Fin n) (z : Fin m) (y : Fin n) :=
  change G σ z (T.mul z (π y)) y

theorem entry_kernel (ep : SimpleQuotients.Epi G T π) (sec : Section G T π σ) (z y) :
    π (entry G T π σ z y) = T.one := by
  rw [entry,change,ep.map_mul,ep.map_mul,ep.inv,sec.lift,sec.lift,T.mul_inv]

theorem entry_eq (ep : SimpleQuotients.Epi G T π) (σ : Fin m → Fin n) (f : α → Fin n) (i) :
    entry G T π σ (π (product G f i.1)) (f i.2) = corrected G π σ f i := by
  rw [corrected,prod_append,prod_single,ep.map_mul,entry]

theorem choice_bound (hq : 2 ≤ q) (hr : 0 < r) (idx : m ≤ 4*(q+1)) :
    m*choices q r ≤ q^(12*r) := by
  have z := Nat.add_le_add (Nat.le_refl q) (Nat.le_trans (by decide : 1 ≤ 2) hq)
  rw [← Nat.mul_two] at z
  have f := Nat.le_trans idx (Nat.mul_le_mul_left 4 z)
  rw [Nat.mul_comm q,← Nat.mul_assoc] at f
  have b : m ≤ q^4 := Nat.le_trans f (by
    rw [Nat.pow_succ q 3]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 3))
  rw [choices,show 12 = 4+8 from rfl,Nat.add_mul,Nat.pow_add]
  have le : 4 ≤ 4*r := Nat.le_mul_of_pos_right _ hr
  exact Nat.mul_le_mul_right _ (Nat.le_trans b (Nat.pow_le_pow_right
    (Nat.lt_of_lt_of_le (by decide) hq) le))

def correctedDepth (h k r u : Nat) :=
  prefixDepth h k r u + 1 + rankBits k r + 1 + (k+3)

theorem Input.corrected [DecidableEq R] (D : Input I h M label bits F)
    (ep : SimpleQuotients.Epi G T π) (idx : m ≤ 4*(q+1)) (σ : Fin m → Fin n)
    (l : List α) (fit : l.length ≤ 2^u) (i) (mem : i ∈ steps [] l) :
    Lookup I (correctedDepth h k r u) (fun x => corrected G π σ (F x) i) := by
  have e := prefix_length mem
  rw [List.length_append,List.length_nil,Nat.zero_add] at e
  have len := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans e fit)
  have pre := D.product ep idx i.1 len
  have up : matrixDepth h k r ≤ prefixDepth h k r u :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have f := (D.matrix i.2).mono up
  exact (pre.binary f (fin_cover _) (D.cover G _) (index_bits D.width idx)
    (rank_bits D.width r) (entry G T π σ)).congr (fun x => entry_eq ep σ (F x) i)

/-- A single table of kernel elements serves every position. The
outgoing coset is determined by the incoming one and the factor. -/
theorem table [DecidableEq R] (alpha : Alphabet R q label) (faith : Factors M id)
    (ep : SimpleQuotients.Epi G T π) (sec : Section G T π σ) :
    ∃ g : Fin m → Fin (choices q r) → Fin n, (∀ a b, π (g a b) = T.one) ∧
      ∀ (f : α → Fin n) (i : List α × α), Bound (M (f i.2)) 4 →
        ∃ a b, g a b = corrected G π σ f i := by
  obtain ⟨w,h⟩ := small_list alpha faith G.one
  refine ⟨fun z j => entry G T π σ z (w j),fun _ _ => entry_kernel ep sec _ _,?_⟩
  intro f i a
  obtain ⟨j,e⟩ := h _ a
  exact ⟨π (product G f i.1),j,(congrArg (entry G T π σ _) e).trans (entry_eq ep σ f i)⟩

end

/-! ## Linear depth in dimension times the field bit width -/

theorem add_cost {X : Nat} (a : i ≤ X*s) (b : j ≤ X*t) : i+j ≤ X*(s+t) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add a b

theorem unit_cost {X : Nat} (a : i ≤ X) : i ≤ X*1 := by rwa [Nat.mul_one]

theorem triple (p : 0 < k) : k+3 ≤ k*4 := by
  exact add_cost (unit_cost (Nat.le_refl k)) (Nat.le_mul_of_pos_left 3 p)

theorem level_cost (p : 0 < k) : level (k+3) ≤ k*10 := by
  have t := unit_cost p
  have f := triple p
  have a := add_cost (add_cost (add_cost t f) t) f
  exact a

theorem tree_cost (p : 0 < k) (fit : u ≤ c*r) : u*level (k+3) ≤ r*k*(c*10) := by
  have e := Nat.mul_le_mul fit (level_cost p)
  rwa [← Nat.mul_assoc,Nat.mul_assoc c r, Nat.mul_comm c (r*k),Nat.mul_assoc (r*k)] at e

theorem rank_cost (k r : Nat) : rankBits k r ≤ r*k*8 := by
  rw [rankBits,Nat.mul_comm 8,← Nat.mul_assoc,Nat.mul_comm k]

def cost (h c r k : Nat) := h + r*k*(27+c*10)

theorem depth_bound (pos : 0 < k) (hr : 0 < r) (fit : u ≤ c*r) :
    correctedDepth h k r u ≤ cost h c r k := by
  have z := unit_cost (Nat.mul_pos hr pos)
  have t := unit_cost (Nat.le_mul_of_pos_left k hr)
  have b := unit_cost (Nat.le_mul_of_pos_right r pos)
  have v := Nat.le_trans (triple pos) (Nat.mul_le_mul_right 4 (Nat.le_mul_of_pos_left k hr))
  have a := add_cost (add_cost (add_cost z t) b) b
  have im := add_cost (add_cost a z) (rank_cost k r)
  have pre := add_cost im (tree_cost pos fit)
  have all := add_cost (add_cost (add_cost (add_cost pre z) (rank_cost k r)) z) v
  unfold correctedDepth prefixDepth imageDepth matrixDepth cost
  have final := Nat.add_le_add_left all h
  rw [Nat.add_right_comm 13 (c*10) 1,Nat.add_right_comm 14 (c*10) 8,
    Nat.add_right_comm 22 (c*10) 1,Nat.add_right_comm 23 (c*10) 4] at final
  repeat rw [Nat.add_assoc h]
  exact final

theorem prefix_bound (pos : 0 < k) (hr : 0 < r) (fit : u ≤ c*r) :
    outputDepth h k r u ≤ cost h c r k := by
  apply Nat.le_trans _ (depth_bound pos hr fit)
  exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) _

section
open SWP.Pairing
open SWP.Restriction (Bound)
open SWP.SimultaneousLinear (Alphabet Factors)
variable {R : Type} [Field R] {M : Fin n → Mat R r} {label : R → Fin q} {G : FinGroup n}
  {T : FinGroup m} {π : Fin n → Fin m}
variable {F : Ω → α → Fin n} {bits : R → Fin k → Bool}

/-! ## Lemmas 3.26 and 3.27 on quotient prefixes and corrected factors -/

theorem Input.pos (D : Input I h M label bits F) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · exact (Nat.not_succ_le_self _ (Nat.le_trans D.alpha.two D.width)).elim
  exact pos

variable [DecidableEq R]

/-- Lemma 3.26. The parameter h is zero for the raw input.
The index bound and quotient homomorphism are the data from A.13. -/
theorem read (D : Input I h M label bits F) (ep : SimpleQuotients.Epi G T π)
    (idx : m ≤ 4*(q+1)) (hr : 0 < r) (l : List α) (fit : l.length ≤ c*r) (i : Nat) :
    Lookup I (cost h c r k) (fun x => π (product G (F x) (l.take i))) :=
  (prefixes D ep idx l (Nat.le_of_lt Nat.lt_two_pow_self) i).mono
    (prefix_bound D.pos hr fit)

/-- Lemma 3.27. All hypotheses on the input are uniform in x. A single
section and a single table work at all positions. Each corrected factor
is available for any requested output bit, including in a further image. -/
theorem correct (D : Input I h M label bits F) (ep : SimpleQuotients.Epi G T π)
    (idx : m ≤ 4*(q+1)) (hr : 0 < r) (l : List α) (fit : l.length ≤ c*r)
    (ok : ∀ x, π (product G (F x) l) = T.one) :
    (steps [] l).length = l.length ∧ m*choices q r ≤ q^(12*r) ∧
    ∃ σ, Section G T π σ ∧
      (∀ x, product G (corrected G π σ (F x)) (steps [] l) = product G (F x) l) ∧
      (∀ x i, π (corrected G π σ (F x) i) = T.one) ∧
      (∀ i ∈ steps [] l, Lookup I (cost h c r k) (fun x => corrected G π σ (F x) i)) ∧
      ∃ w : Fin m → Fin (choices q r) → Fin n, (∀ a b, π (w a b) = T.one) ∧
        ∀ x i, ∃ a b, w a b = corrected G π σ (F x) i := by
  obtain ⟨σ,sec⟩ := section_exists ep
  obtain ⟨w,p,e⟩ := table (α:=α) D.alpha D.faith ep sec
  refine ⟨step_count _ _,choice_bound D.alpha.two hr idx,σ,sec,
    fun x => preserves ep sec _ _ (ok x),fun x => in_kernel ep sec _,?_,w,p,
    fun x i => e (F x) i (D.small x i.2)⟩
  intro i mem
  exact (D.corrected ep idx σ l (Nat.le_of_lt Nat.lt_two_pow_self) i mem).mono
    (depth_bound D.pos hr fit)

end

end SWP.CosetReader
