import SWP.S03GroupWords.SimpleGroups.Clique
import SWP.S05SimpleGroups.InverseRow

/-! # Transporting the identity through the canonical labelling -/

namespace SWP.Inverse
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.WordMerge (Candidate Coefficients ShortCoefficients arity)
open SWP.Gate (Bound)
open SWP.Support (Action Even)
open SWP.Pure (Alternating)
variable {n m d b a k r h l u v Q j s : Nat} {G : FinGroup n} {F : FinGroup m} {S : Fin a → Fin n}
  {ord : Fin b → Nat} {M : ∀ i, FinGroup (ord i)} {A : Action G d} {C : Coefficients a}
  {P : Candidate a}
set_option exponentiation.threshold 1000

section
variable {π : Fin n → Fin m}

theorem mapped {T : Fin k → SignedWord a} {c : Fin k → Fin m}
    (hom : KernelTests.Hom G F π) (eq : ∀ i, π (evalWord G S (T i)) = c i) (x : Fin n) :
    π (WordMerge.product G (evalWord G S) x (tab k T)) =
      Mixed.applyCoeffs F (π x) (tab k c) := by
  induction k with
  | zero => exact CosetWords.map_one _ _ _ hom
  | succ k ih =>
    rw [tab,tab,WordMerge.product,Mixed.applyCoeffs,hom,hom,eq,← F.mul_assoc,
      ih (T:=fun i => T i.succ) (c:=fun i => c i.succ) (fun i => eq i.succ)]

theorem transport {T : Fin (k+1) → SignedWord a} {c : Fin (k+1) → Fin m}
    (hom : KernelTests.Hom G F π) (inj : ∀ i j, π i = π j → i = j)
    (eq : ∀ i, π (evalWord G S (T i)) = c i) (ok : Row F c) :
    WordMerge.Mixed G S (coeff T) := by
  intro x
  apply inj
  exact (mapped hom eq x).trans ((ok _).trans (CosetWords.map_one _ _ _ hom).symm)

def yes (a : Nat) := Gate.Test.eq ([] : SignedWord a) []
theorem enabled (G : FinGroup n) (S : Fin a → Fin n) : (yes a).Holds G S := rfl
theorem bounded (a : Nat) : Gate.Bounded 1 0 (yes a) :=
  .eq (Nat.zero_le _) (Nat.zero_le _)

def view (G : FinGroup n) (S : Fin a → Fin n) := Gate.val G S Readout.letter
theorem view_at (G : FinGroup n) (S : Fin a → Fin n) (i) : view G S i = S i :=
  Readout.letter_eval _ _ _

theorem view_cover (h : Readout.Covers S) (G : FinGroup n) : Readout.Covers (view G S) := by
  intro x
  obtain ⟨i,e⟩ := h x
  exact ⟨i,(view_at _ _ _).trans e⟩

theorem view_cycles (h : Error.Covers A S) : Error.Covers A (view G S) := by
  intro c
  obtain ⟨i,e⟩ := h c
  exact ⟨i,fun j => by rw [view_at,e]⟩

end

/-! ## A signed dictionary on the original positions for every order model -/

def dictCount (r : Nat) := r+(1+1+(1+(r+1+1)+0+1))+1
def dictCost (r : Nat) := 1+(r+0+1)+(1+0+1)+((2+1+1)+(2+1+1))

theorem prices (big : 2 ≤ Q) (list : a ≤ Q^r) :
    Bound Q (dictCount r) (a+Enlarge.trials a Q) ∧
    Bound Q (dictCost r) (Enlarge.horizon a Q Q Q) := by
  have q := Naming.unit_bound Q
  have one : Bound Q 0 1 := .num big (by decide)
  have two : Bound Q 1 2 := .num big (by decide)
  have four : Bound Q 2 4 := .num big (by decide)
  have l : Bound Q r a := ⟨list⟩
  have b := (q.prod (l.plus two big)).plus one big
  have v := (four.prod q).prod q
  exact ⟨l.plus ((two.prod q).prod b) big,
    ((two.prod (l.plus one big)).prod (q.plus one big)).prod (v.prod v)⟩

theorem dictionary (models : Readout.Models M Q) (big : 2 ≤ Q) (live : 0 < a)
    (list : a ≤ Q^r) :
    ∃ l, l ≤ Q^dictCount r ∧ ∃ D : Fin l → SignedWord a, (∀ i, (D i).length ≤ Q^dictCost r) ∧
    ∀ n (G : FinGroup n) S, Order a M n G S → Readout.Covers (Gate.val G S D) := by
  obtain ⟨ys,_,len,each,hits⟩ := Enlarge.dictionary M models.pos models.few models.size live
  obtain ⟨count,cost⟩ := prices big list
  obtain ⟨T,ht⟩ := tab_exists ys rfl
  refine ⟨ys.length,Nat.le_trans (Nat.le_of_eq len) count.le,fun i => positiveToSigned (T i),
    ?_,?_⟩
  · intro i
    rw [positiveToSigned_length]
    exact Nat.le_trans (each (T i) (by rw [← ht]; exact tab_all T i)).2 cost.le
  · rintro n G S ⟨⟨i,π,ep,inj⟩,_,gen⟩ x
    obtain ⟨w,hw,e⟩ := Enlarge.pull ep inj gen (hits i) x
    rw [← ht] at hw
    obtain ⟨j,rfl⟩ := tab_mem hw
    exact ⟨j,(evalPositive_asSigned _ _ _).trans e⟩

/-! ## A common mixed identity spelled in the original generators -/

theorem split_pos {j : Nat} (h : 0 < j) : ∃ k, k+1 = j := by
  cases j with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ k => exact ⟨k,rfl⟩

theorem order_rows (models : Readout.Models M Q)
    (simple : ∀ i, SimpleQuotients.NonabelianSimple (M i)) (ore : ∀ i, Mixed.Ore (M i))
    (hk : k = Q^10) : ∃ c : ∀ i, Fin k → Fin (ord i), ∀ i, Row (M i) (c i) := by
  apply Extract.choose (fun i c => Row (M i) c)
  intro i
  have h := Mixed.simple_data (simple i) (ore i)
  exact row (h.identities k (Nat.le_trans (Nat.pow_le_pow_left (models.size i) _)
    (Nat.le_of_eq hk.symm)))

def orderExp (r : Nat) := Naming.orderExp (dictCount r)+dictCost r

theorem order_names (models : Readout.Models M Q)
    (simple : ∀ i, SimpleQuotients.NonabelianSimple (M i)) (ore : ∀ i, Mixed.Ore (M i))
    (big : 2 ≤ Q) (live : 0 < a) (list : a ≤ Q^r) :
    ∃ C : Coefficients a, arity C = Q^10 ∧ ShortCoefficients C (Q^orderExp r) ∧
      Good (Order a M) C := by
  obtain ⟨k,hk⟩ := split_pos (show 0 < Q^10 from Nat.pow_pos models.pos)
  obtain ⟨c,hc⟩ := order_rows models simple ore hk
  obtain ⟨l,small,D,len,cover⟩ := dictionary models big live list
  obtain ⟨L,reads,_,all⟩ := Naming.order models simple big small
  have each (j) := all l Readout.letter (fun _ => Nat.le_refl _) 1 0 (yes l)
    (Nat.le_refl _) (bounded l) (fun i => c i j)
  obtain ⟨T,hT⟩ := CosetWords.finite_selection _ each
  let U := fun j => CosetWords.lift D (T j)
  refine ⟨coeff U,(coeff_arity U).trans hk,coeff_short ?_,?_⟩
  · intro j
    have price := (hT j).1
    rw [Nat.one_mul,Nat.pow_zero,Nat.mul_one] at price
    rw [orderExp,Nat.pow_add]
    exact Nat.le_trans (CosetWords.lift_length D len _) (Nat.mul_le_mul_right _ price)
  · intro n G S input
    let Y := Gate.val G S D
    have covers := view_cover (cover _ G S input) G
    obtain ⟨i,π,labels⟩ := reads n G (view G Y) input.1 covers
    refine transport labels.1.1.map_mul labels.1.2 ?_ (hc i)
    intro j
    unfold U
    rw [CosetWords.lift_eval]
    exact ((hT j).2 n G Y input.1 input.2.1 covers i π labels).1 (enabled _ _)

/-! ## A common positive inverse length for all order inputs -/

def orderScale (r : Nat) := total 10 (orderExp r) 1 1

theorem order (models : Readout.Models M Q)
    (simple : ∀ i, SimpleQuotients.NonabelianSimple (M i)) (ore : ∀ i, Mixed.Ore (M i))
    (big : 2 ≤ Q) (list : a ≤ Q^r) (bits : Q ≤ 2^k) :
    Uniform (Order a M) (orderScale r) k := by
  by_cases live : 0 < a
  · obtain ⟨C,len,small,good⟩ := order_names models simple ore big live list
    have exactLen : Bound Q 10 (arity C) := ⟨Nat.le_of_eq len⟩
    exact uniform big bits good small exactLen ⟨Nat.le_refl _⟩ (Naming.unit_bound Q)
      (order_count a Q) order_small (fun n G S input =>
        order_hit G S (Naming.size_of models input.1))
  · have no (i : Fin a) : False := live (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    exact ⟨0,Nat.pow_pos (by decide),fun _ => [],fun _ => rfl,fun _ _ _ _ i => (no i).elim⟩

/-! ## Mixed identities in the canonical coordinates of each degree -/

def Pattern (d k : Nat) (z : Fin k → Fin d → Fin d) :=
  (∀ i, Support.Even (z i)) ∧ (10 ≤ d → ∃ n, ∃ G : FinGroup n, ∃ A : Action G d,
    Alternating A ∧ ∃ c : Fin k → Fin n, Row G c ∧ ∀ i j, A.act (c i) j = z i j)

theorem pattern (le : d ≤ Q) (hk : k = Q^395) :
    ∃ z : Fin k → Fin d → Fin d, Pattern d k z := by
  by_cases big : 10 ≤ d
  · obtain ⟨G,A,alt⟩ := Gain.alternating (Nat.le_trans (show 2 ≤ 10 by decide) big)
    obtain ⟨_,_,_,data⟩ := Clique.alternating_data big alt
    have cost := Nat.le_trans (Nat.pow_le_pow_left le 395) (Nat.le_of_eq hk.symm)
    obtain ⟨c,ok⟩ := row (data.identities k cost)
    exact ⟨fun i => A.act (c i),fun _ => alt.even _,fun _ =>
      ⟨_,G,A,alt,c,ok,fun _ _ => rfl⟩⟩
  · exact ⟨fun _ x => x,fun _ => Support.even_id,fun h => (big h).elim⟩

theorem patterns (hk : k = Q^395) : ∃ z : Fin k → Naming.Constants,
    (∀ i, Naming.Admissible Q (z i)) ∧
    ∀ d, d ≤ Q → Pattern d k (fun i => z i d) := by
  have one (j : Fin (Q+1)) := pattern (Nat.le_of_lt_succ j.isLt) hk
  obtain ⟨f,h⟩ := Extract.choose (fun j : Fin (Q+1) => Pattern j.val k) one
  let Z : ∀ d, Fin k → Fin d → Fin d := fun d =>
    if le : d ≤ Q then f ⟨d,Nat.lt_succ_of_le le⟩ else fun _ => id
  let z : Fin k → Naming.Constants := fun i d => Z d i
  have eq (d : Nat) (le : d ≤ Q) : (fun i => z i d) = f ⟨d,Nat.lt_succ_of_le le⟩ := by
    change Z d = _
    unfold Z
    rw [dite_eq_left le]
  have all (d) (le : d ≤ Q) : Pattern d k (fun i => z i d) := by
    rw [eq d le]
    exact h ⟨d,Nat.lt_succ_of_le le⟩
  exact ⟨z,fun i d _ le => (all d le).1 i,all⟩

theorem corresponding {J : Action F d} (alt : Alternating A) (other : Alternating J) :
    ∃ π, KernelTests.Hom G F π ∧ (∀ i j, π i = π j → i = j) ∧
      ∀ x i, J.act (π x) i = A.act x i := by
  obtain ⟨π,h⟩ := CosetWords.finite_selection (fun x y => ∀ i, J.act y i = A.act x i)
    (fun x => other.full _ (alt.even x))
  refine ⟨π,?_,?_,h⟩
  · intro x y
    exact other.faithful _ _ (fun i => by rw [h,A.mul,J.mul,h,h])
  · intro x y e
    exact alt.faithful _ _ (fun i => by rw [← h,e,h])

theorem from_pattern {z : Fin (k+1) → Fin d → Fin d} {T : Fin (k+1) → SignedWord a}
    (big : 10 ≤ d) (alt : Alternating A) (pat : Pattern d (k+1) z)
    (eq : ∀ i j, A.act (evalWord G S (T i)) j = z i j) : WordMerge.Mixed G S (coeff T) := by
  obtain ⟨m,F,J,other,c,ok,hc⟩ := pat.2 big
  obtain ⟨π,hom,inj,hπ⟩ := corresponding alt other
  exact transport hom inj (fun i => other.faithful _ _ (fun j => by rw [hπ,eq,hc])) ok

/-! ## One spelled mixed identity for all natural models -/

theorem natural_names (big : 10 ≤ Q) (list : a ≤ Q^r) :
    ∃ C : Coefficients a, arity C = Q^395 ∧ ShortCoefficients C (Q^Naming.naturalExp r) ∧
      Good (Natural a Q) C := by
  obtain ⟨k,hk⟩ := split_pos (show 0 < Q^395 from
    Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) big))
  obtain ⟨z,even,pat⟩ := patterns hk
  obtain ⟨L,reads,_,all⟩ := Naming.natural (Nat.le_trans (by decide) big) list
  have each (j) := all a Readout.letter (fun _ => Nat.le_refl _) 1 0 (yes a)
    (Nat.le_refl _) (bounded a) (z j) (even j)
  obtain ⟨T,hT⟩ := CosetWords.finite_selection _ each
  refine ⟨coeff T,(coeff_arity T).trans hk,coeff_short ?_,?_⟩
  · intro j
    have len := (hT j).1
    rwa [Nat.one_mul,Nat.pow_zero,Nat.mul_one] at len
  · rintro n G S ⟨d,A,low,le,alt,cover⟩
    have nine := Nat.le_trans (show 9 ≤ 10 by decide) low
    have found := view_cycles cover
    obtain ⟨N,labels⟩ := reads n G d A (view G S) nine le alt found
    refine from_pattern low labels.1 (pat d le) ?_
    intro i
    exact ((hT i).2 n G S d (Points.rename A N) nine labels (Naming.renamed found N)).1
      (enabled G S)

/-! ## Uniform positive inverses with logarithmic-square cost -/

def naturalScale (r : Nat) := total 395 (Naming.naturalExp r) (countExp r) (lengthExp r)

/-- Corollary 5.9 in the natural setting. All covering lists are handled
simultaneously. The order case is Inverse.order. -/
theorem natural (big : 10 ≤ Q) (list : a ≤ Q^r) (bits : Q ≤ 2^k) :
    Uniform (Natural a Q) (naturalScale r) k := by
  have two := Nat.le_trans (show 2 ≤ 10 by decide) big
  obtain ⟨C,len,small,good⟩ := natural_names big list
  obtain ⟨xs,count,short,all⟩ := sample big a
  obtain ⟨many,price⟩ := bounds two list
  have exactLen : Bound Q 395 (arity C) := ⟨Nat.le_of_eq len⟩
  rw [← count] at many
  exact uniform two bits good small exactLen ⟨Nat.le_refl _⟩ price many short all

theorem Uniform.restrict {X Y : Inputs a} (h : Uniform X s k)
    (sub : ∀ n G S, Y n G S → X n G S) : Uniform Y s k := by
  obtain ⟨u,len,P,size,ok⟩ := h
  exact ⟨u,len,P,size,fun n G S q => ok n G S (sub n G S q)⟩

/-- The reader parameter may be chosen as the least integer k with Q ≤ 2^k.
The same positive inverse programs then apply to any subfamily. -/
theorem inverses (big : 10 ≤ Q) (list : a ≤ Q^r) (bits : Q ≤ 2^k) :
    Uniform (Natural a Q) (naturalScale r) k ∧
    (Readout.Models M Q → (∀ i, SimpleQuotients.NonabelianSimple (M i)) →
      (∀ i, Mixed.Ore (M i)) → Uniform (Order a M) (orderScale r) k) :=
  ⟨natural big list bits,fun models simple ore =>
    order models simple ore (Nat.le_trans (by decide) big) list bits⟩

end SWP.Inverse
