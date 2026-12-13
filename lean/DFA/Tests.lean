import DFA.Queries
import DFA.Averages
import DFA.Mixing
import DFA.PositiveInverse
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Signed tests, powering, and conjugating short cycles
-/

/-! Deterministically isolate one coordinate from another, by using
prefixes of a mixed identity as additional probes. No error tests,
label extraction or distribution hypotheses are used here. -/
namespace DFA.Rows
noncomputable section
open Classical Schedule
variable {G I : Type} [Group G] {n : ℕ} {c : ℕ → G}

lemma product_at (v : ℕ → I → G) (n : ℕ) (i : I) :
    product v n i = product (fun t => v t i) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [product_next,product_next,Pi.mul_apply,ih]

lemma mixed_prefixes (c : ℕ → G) (z : G) (n : ℕ) :
    product (fun i => MulAut.conj (product c i) z) n * product c n =
      Mixed.evaluate z c n := by
  induction n with
  | zero => simp [product,Mixed.evaluate]
  | succ n ih =>
    rw [product_next,product_next c,Control.eval_more,← ih,MulAut.conj_apply]
    simp only [mul_assoc,inv_mul_cancel_left]

lemma prefixes_kill (valid : ∀ z, Mixed.evaluate z c n=1) (z : G) :
    product (fun i => MulAut.conj (product c i) z) n = 1 := by
  have e := valid 1
  simp only [Mixed.evaluate,one_mul] at e
  have empty : product c n = 1 := e
  have kill := mixed_prefixes c z n
  rwa [valid,empty,mul_one] at kill

def pairFactor (F : (I → G) → I → G) (v w : I) (z y : G) :=
  F (single v z * single w y) * (F (single w y))⁻¹

def pairGate (F : (I → G) → I → G) (v w : I) (z : G) (c : ℕ → G) (n : ℕ) :=
  product (fun i => pairFactor F v w z (product c i)) n

variable {F : (I → G) → I → G}

lemma factor_self (h : Local F) (v w : I) (z y : G) :
    pairFactor F v w z y v = z := by
  rw [pairFactor,Pi.mul_apply,Pi.inv_apply,h.2,mul_inv_cancel_right]

lemma factor_rival (h : Local F) {v w : I} (ne : v ≠ w) (z y : G) :
    pairFactor F v w z y w = MulAut.conj y (F (single v z) w) := by
  rw [pairFactor,Pi.mul_apply,Pi.inv_apply,disjoint ne,h.2,h.read,MulAut.conj_apply]

theorem pair_gate (h : Local F) (valid : ∀ z, Mixed.evaluate z c n=1)
    {v w : I} (ne : v ≠ w) (z : G) :
    pairGate F v w z c n v = z^n ∧ pairGate F v w z c n w = 1 := by
  constructor
  · simp only [pairGate,product_at,factor_self h,product_constant]
  · simp only [pairGate,product_at,factor_rival h ne,prefixes_kill valid]

lemma lift_factor (r : Space G n → Space G n) (v w : Fin n) (z y : G) :
    pairFactor (normalize r) v w z y =
      r (single v z * single w y) * (r (single w y))⁻¹ := by
  rw [pairFactor,normalize,normalize,mul_inv_rev,inv_inv]
  simp only [mul_assoc,inv_mul_cancel_left]

end
end DFA.Rows

/-! One expression in the available probes gives a prescribed value
on one coordinate and identity on all the others, uniformly over any
family of uncontrolled rows. -/
namespace DFA.Rows
noncomputable section
open Classical Schedule Sampling Finset
variable {G I Y : Type} [Group G] {S : Set G} {c : ℕ → G} {n : ℕ}
  {F : Y → (I → G) → I → G}

def ClosedTargets (S : Set G) :=
  ∀ z ∈ S, ∃ a ∈ S, ∃ b ∈ S, bracket a b = z

def tests (F : Y → (I → G) → I → G) (S : Set G) (c : ℕ → G) (n : ℕ) :
    Set (Y → I → G) :=
  {f | (∃ v z, z ∈ S ∧ f = fun y => F y (single v z)) ∨
    ∃ v w, v ≠ w ∧ ∃ z ∈ S, ∃ i<n, f = fun y => pairFactor (F y) v w z (product c i)}

lemma cost_prod {H : Type} [Group H] {A : Set H} {u : ℕ → H} {d : ℕ}
    (h : ∀ i<n, Cost A d (u i)) : Cost A (n*d) (product u n) := by
  induction n with
  | zero => exact Cost.one _ _
  | succ n ih =>
    rw [product_next,Nat.succ_mul]
    exact (ih (fun i hi => h i (by omega))).mul (h n (by omega))

lemma cost_pair {v w : I} (ne : v ≠ w) {z : G} (hz : z ∈ S) :
    Cost (tests F S c n) n (fun y => pairGate (F y) v w z c n) := by
  let p (i : ℕ) := fun y => pairFactor (F y) v w z (product c i)
  have at_i (i) (hi : i<n) : Cost (tests F S c n) 1 (p i) :=
    Cost.letter (.inr ⟨v,w,ne,z,hz,i,hi,rfl⟩)
  have ok := cost_prod at_i
  rw [Nat.mul_one] at ok
  have e : product p n = (fun y => pairGate (F y) v w z c n) :=
    funext (fun y => product_at p n y)
  exact e ▸ ok

lemma gate_tree (localF : ∀ y, Local (F y)) (valid : ∀ g, Mixed.evaluate g c n=1)
    (pos : 0<n) (sel : ∀ z ∈ S, z^n=z) (closed : ClosedTargets S)
    (v : I) (t : ℕ) (s : Finset I) (absent : v ∉ s) (small : s.card ≤ 2^t) {z : G} (hz : z ∈ S) :
    ∃ w, Cost (tests F S c n) (4^t*n) w ∧
      (∀ y, w y v=z) ∧ (∀ y i, i ∈ s → w y i=1) := by
  induction t generalizing z s with
  | zero =>
    rw [pow_zero] at small
    rw [pow_zero,one_mul]
    by_cases ne : s.Nonempty
    · obtain ⟨i,hi⟩ := ne
      have vi : v ≠ i := fun e => absent (e.symm ▸ hi)
      refine ⟨_,cost_pair vi hz,fun y => ?_,fun y j hj => ?_⟩
      · exact (pair_gate (localF y) valid vi z).1.trans (sel z hz)
      · rw [card_le_one_iff.mp small hj hi]
        exact (pair_gate (localF y) valid vi z).2
    have base : (fun y => F y (single v z)) ∈ tests F S c n := .inl ⟨v,z,hz,rfl⟩
    exact ⟨_,(Cost.letter base).weaken pos,fun y => (localF y).read _ _,
      fun _ j hj => (ne ⟨j,hj⟩).elim⟩
  | succ t ih =>
    obtain ⟨a,ha,b,hb,e⟩ := closed z hz
    obtain ⟨r,rs,left,right⟩ := halve s small
    obtain ⟨u,cu,hu,ku⟩ := ih r (fun e => absent (rs e)) left ha
    obtain ⟨w,cw,hw,kw⟩ := ih (s \ r) (fun e => absent (sdiff_subset e)) right hb
    refine ⟨bracket u w,(cost_bracket cu cw).weaken (by rw [pow_succ',mul_assoc]; omega),?_,?_⟩
    · intro y
      change bracket (u y v) (w y v) = z
      rw [hu,hw,e]
    · intro y i hi
      change bracket (u y i) (w y i) = 1
      rw [bracket_eq]
      by_cases k : i ∈ r
      · rw [ku y i k]
        exact Commute.one_left _
      · rw [kw y i (mem_sdiff.mpr ⟨hi,k⟩)]
        exact Commute.one_right _

theorem deterministic_gate [Fintype I] (localF : ∀ y, Local (F y))
    (valid : ∀ g, Mixed.evaluate g c n=1) (pos : 0<n)
    (sel : ∀ z ∈ S, z^n=z) (closed : ClosedTargets S) (v : I) {z : G} (hz : z ∈ S) :
    Cost (tests F S c n) (4*(Fintype.card I+1)^2*n) (fun _ => single v z) := by
  have size : (univ.erase v).card ≤ 2^Nat.clog 2 (Fintype.card I) :=
    (card_le_univ _).trans (Nat.le_pow_clog (by decide) _)
  obtain ⟨w,cw,hw,kw⟩ := gate_tree localF valid pos sel closed v _ (univ.erase v) (by simp) size hz
  have e : w = (fun _ => single v z) := by
    funext y i
    by_cases h : i=v
    · rw [h,hw,at_self]
    · rw [kw y i (mem_erase.mpr ⟨h,mem_univ _⟩),at_other (Ne.symm h)]
  rw [← e]
  exact cw.weaken (Nat.mul_le_mul_right n (power_bound _))

end
end DFA.Rows

/-! Exact conditional words with heterogeneous coordinate groups.
At a commutator node choose the left child first. The right child
need only handle the inputs missed by the left child. -/
namespace DFA.Selector
noncomputable section
open Classical Sampling Finset Rows
variable {I F : Type} [Group F] {G : I → Type} [∀ i, Group (G i)]
  {good : I → Prop} {S : Set F} {A : Set (∀ i, G i)} {T : F → ∀ i, G i}
  {d m q : ℕ}

def survivors (s : Finset I) (w : ∀ i, G i) : Finset I := s.filter (fun i => w i≠1)

def Leaves (good : I → Prop) (S : Set F) (A : Set (∀ i, G i)) (T : F → ∀ i, G i)
    (d m : ℕ) : Prop :=
  ∀ z ∈ S, ∃ L : Law (∀ i, G i),
    (∀ w, L.ok w → Cost A d w ∧ ∀ i, good i → w i=T z i) ∧
    ∀ i, ¬good i → (1:ℚ)/m ≤ L.avg (fun w => bit (w i=1))

omit [Group F] in
lemma pick (leaf : Leaves good S A T d m) {z : F} (hz : z∈S)
    (s : Finset I) (bad : ∀ i∈s, ¬good i) :
    ∃ w, Cost A d w ∧ (∀ i, good i → w i=T z i) ∧
      ((survivors s w).card : ℚ) ≤ (1-1/m)*s.card := by
  obtain ⟨L,ok,hit⟩ := leaf z hz
  let count := fun w : (∀ i, G i) => ∑ i ∈ s, bit (¬ w i=1)
  obtain ⟨w,hw,le⟩ := L.pick_min count
  refine ⟨w,(ok w hw).1,(ok w hw).2,?_⟩
  calc
    ((survivors s w).card : ℚ) = count w := (sum_bits s (fun i => ¬ w i=1)).symm
    _ ≤ L.avg count := le
    _ = ∑ i ∈ s, L.avg (fun v => bit (¬ v i=1)) := L.sum s (fun i v => bit (¬ v i=1))
    _ ≤ ∑ _i ∈ s, ((1:ℚ)-1/m) := by
      refine sum_le_sum (fun i hi => ?_)
      rw [L.missing (fun v => v i=1)]
      exact sub_le_sub_left (hit i (bad i hi)) 1
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

lemma survive_both (s : Finset I) (u v : ∀ i, G i) :
    survivors s (bracket u v) ⊆ survivors (survivors s u) v := by
  intro i hi
  obtain ⟨mem,h⟩ := mem_filter.mp hi
  have e : ¬Commute (u i) (v i) := fun c => h ((bracket_eq _ _).mpr c)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem,fun a => e (by rw [a]; exact Commute.one_left _)⟩,
    fun b => e (by rw [b]; exact Commute.one_right _)⟩

def Compatible (good : I → Prop) (S : Set F) (T : F → ∀ i, G i) : Prop :=
  ∀ i, good i → ∀ a ∈ S, ∀ b ∈ S, T (bracket a b) i=bracket (T a i) (T b i)

theorem amplify (leaf : Leaves good S A T d m) (pos : 0 < m)
    (cl : ClosedTargets S) (ok : Compatible good S T)
    (t : ℕ) {z : F} (hz : z∈S) (s : Finset I) (bad : ∀ i∈s, ¬good i) :
    ∃ w, Cost A (4^t*d) w ∧ (∀ i, good i → w i=T z i) ∧
      ((survivors s w).card : ℚ) ≤ (1-1/m)^(2^t)*s.card := by
  induction t generalizing s z with
  | zero =>
    rw [pow_zero,pow_zero,pow_one,one_mul]
    exact pick leaf hz s bad
  | succ t ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := cl z hz
    obtain ⟨u,cu,hu,lu⟩ := ih ha s bad
    obtain ⟨v,cv,hv,lv⟩ := ih hb (survivors s u) (fun i h => bad i (mem_filter.mp h).1)
    refine ⟨bracket u v,(cost_bracket cu cv).weaken (by rw [pow_succ',mul_assoc]; omega),?_,?_⟩
    · intro i hi
      change bracket (u i) (v i) = _
      rw [hu i hi,hv i hi,ok i hi a ha b hb]
    · have p : 0 ≤ 1-(1:ℚ)/m := sub_nonneg.mpr (inverse_le_one pos)
      rw [pow_succ (2:ℕ),mul_two,pow_add,mul_assoc]
      exact le_trans (by exact_mod_cast card_le_card (survive_both s u v))
        (lv.trans (mul_le_mul_of_nonneg_left lu (pow_nonneg p _)))

def treeCost (d m q : ℕ) := 4*(m*(q+1)+1)^2*d

def granted (good : I → Prop) (w : ∀ i, G i) : ∀ i, G i := fun i => if good i then w i else 1

theorem conditional [Fintype I] (leaf : Leaves good S A T d m) (pos : 0 < m)
    (cl : ClosedTargets S) (ok : Compatible good S T) (size : Fintype.card I≤2^q)
    {z : F} (hz : z∈S) : Cost A (treeCost d m q) (granted good (T z)) := by
  let s := univ.filter (fun i => ¬good i)
  let t := Nat.clog 2 (m*(q+1))
  obtain ⟨w,cw,h,l⟩ := amplify leaf pos cl ok t hz s (fun i hi => (mem_filter.mp hi).2)
  have p := sub_nonneg.mpr (inverse_le_one pos)
  have k : 1-(1:ℚ)/m ≤ 1 := sub_le_self _ (by positivity)
  have n : m*(q+1) ≤ 2^t := Nat.le_pow_clog (by decide) _
  have small := l.trans_lt ((mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one p k n) (Nat.cast_nonneg s.card)).trans_lt
    (covers_decay pos ((card_le_univ s).trans size)))
  have done : w = granted good (T z) := by
    funext i
    rw [granted]
    split
    · exact h i ‹_›
    rename_i bad
    by_contra ne
    have survive : 0<(survivors s w).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,bad⟩,ne⟩⟩
    exact (not_le_of_gt small) (by exact_mod_cast survive)
  rw [← done]
  exact cw.weaken (Nat.mul_le_mul_right _ (power_bound _))

end
end DFA.Selector

/-! Sampling events of inverse-polynomial frequency. All estimates
are rational. The word law is independent of the group. -/
namespace DFA.Sampling
noncomputable section
open Classical Finset NormalWords
variable {G X J : Type} [Group G] [Fintype G] [Fintype X] [Fintype J] [Nonempty J]
  {R d m : ℕ} {P : G → Prop}

/-- An integer criterion for a sufficiently frequent event. -/
def Frequent (m : ℕ) (P : G → Prop) : Prop :=
  Fintype.card G ≤ (univ.filter P).card * m

omit [Group G] in
lemma Frequent.enlarge {n : ℕ} (h : Frequent m P) (le : m≤n) : Frequent n P :=
  Nat.le_trans h (Nat.mul_le_mul_left _ le)

omit [Group G] in
lemma Frequent.single (x : G) (cap : Fintype.card G ≤ m) : Frequent m (fun y => y=x) := by
  have h : (univ.filter (fun y => y=x)) = ({x} : Finset G) := by ext; simp
  unfold Frequent
  rw [h,card_singleton,one_mul]
  exact cap

omit [Group G] in
lemma Frequent.mono {Q : G → Prop} (h : Frequent m P) (inc : ∀ g, P g → Q g) :
    Frequent m Q := by
  exact Nat.le_trans h (Nat.mul_le_mul_right _
    (card_le_card (by
      intro g hg
      exact mem_filter.mpr ⟨mem_univ _,inc _ (mem_filter.mp hg).2⟩)))

omit [Group G] in
lemma Frequent.prob [Nonempty G] (ok : Frequent m P) (pos : 0 < m) :
    (1:ℚ)/m ≤ (flat G).avg (fun g => bit (P g)) := by
  have p : (0:ℚ) < m := by exact_mod_cast pos
  have u : (0:ℚ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ u
  rw [flat_mul,sum_bits,mul_one_div]
  unfold Frequent at ok
  exact (div_le_iff₀ p).mpr (by exact_mod_cast (show _≤_ from ok))

lemma accurate (pos : 0 < m) (size : d*m≤R) {M : Law G}
    (near : Near M (flat G) (rate R) (7*d)) (h : Frequent m P) :
    (1:ℚ)/(2*m) ≤ M.avg (fun g => bit (P g)) := by
  let f := fun g => bit (P g)
  have u : (1:ℚ)/m ≤ (flat G).avg f := h.prob pos
  have v := near.symm f (fun _ => bit_nonneg _) (fun _ => bit_le _)
  have scale : (14:ℚ)*d*m ≤ rate R := by
    have n : 14*d*m ≤ rate R := by
      rw [rate,mul_assoc]
      nlinarith
    exact_mod_cast n
  have rp : (0:ℚ) < rate R := by unfold rate; positivity
  have mp : (0:ℚ) < m := by exact_mod_cast pos
  have a : (7:ℚ)*d ≤ (rate R:ℚ)*(1/(2*m)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    linarith
  apply le_of_mul_le_mul_left _ rp
  have eq : (rate R:ℚ)*(1/m)= (rate R:ℚ)*(1/(2*m)) + (rate R:ℚ)*(1/(2*m)) := by ring
  change (rate R:ℚ)*(1/(2*m)) ≤ (rate R:ℚ)*M.avg f
  linarith only [eq,v,a,mul_le_mul_of_nonneg_left u rp.le]

/-- First choose an exponent index, then a positive walk.
An arbitrary left prefix may depend on that index. -/
def draw (X J : Type) [Fintype X] [Fintype J] [Nonempty J] (R : ℕ) :=
  (flat J).bind fun j => (sample X R).map (fun w => (j,w))

def denominator (J : Type) [Fintype J] (m : ℕ) := 2*m*Fintype.card J

lemma denominator_pos (J : Type) [Fintype J] [Nonempty J] (pos : 0 < m) :
    0 < denominator J m := by unfold denominator; positivity

lemma draw_length {a : J × List X} (h : (draw X J R).ok a) :
    a.2.length ≤ budget (Fintype.card X) R := by
  obtain ⟨j,_,w,hw,rfl⟩ := h
  exact sample_length hw

theorem draw_hit (pos : 0 < m) (size : d*m≤R) (hc : Fintype.card G ≤ 2^R)
    (a : X → G) (diam : Diameter (Set.range a) d) (z : J → G)
    (test : J → G → Prop) (wide : ∃ j, Frequent m (test j)) :
    (1:ℚ)/denominator J m ≤ (draw X J R).avg
      (fun p => bit (test p.1 (z p.1 * val a p.2))) := by
  obtain ⟨j,h⟩ := wide
  let f := fun i => (sample X R).avg (fun w => bit (test i (z i * val a w)))
  have l := accurate pos size (flat_map (Equiv.mulLeft (z j)) (positive_walk a R d hc diam)) h
  have lo : (1:ℚ)/(2*m) ≤ f j := l
  have single : f j ≤ Fintype.card J * (flat J).avg f := by
    rw [flat_mul]
    exact single_le_sum (fun _ _ => Law.lower _ (fun _ _ => bit_nonneg _)) (mem_univ j)
  change (1:ℚ)/denominator J m ≤ (flat J).avg f
  simp only [denominator,Nat.cast_mul,Nat.cast_ofNat]
  rw [← div_div]
  exact (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=J) : 0 < (Fintype.card J:ℚ))).mpr
    (by rw [mul_comm ((flat J).avg f)]; exact lo.trans single)

end
end DFA.Sampling

/-! A single short list of positive words hitting many specified
events on different groups and assignments. Each word contains
a copy of an optional prescribed prefix. -/
namespace DFA.Sampling
noncomputable section
open Classical Finset NormalWords Inverting
variable {I X J : Type} {G : I → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [Fintype I] [Fintype X] [Fintype J] [Nonempty J] {m d R q c : ℕ}

def listSize (J : Type) [Fintype J] (m q : ℕ) := denominator J m * (q+1)

def reach (d m R : ℕ) := R+d*m
def walkPrice (x d m R : ℕ) := budget x (reach d m R)

omit [Fintype X] in
lemma copies_val {H : Type} [Group H] (a : X → H) (w : List X) (n : ℕ) :
    val a (copies w n) = val a w ^ n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,val_append,ih,pow_succ]

omit [Fintype X] in
lemma copies_include {u v : List X} {x : X} (hx : x∈u) {n : ℕ} (pos : 0 < n) :
    x∈copies (u++v) n := by
  cases n with
  | zero => omega
  | succ n => rw [copies]; exact List.mem_append_right _ (List.mem_append_left _ hx)

def powers (p : J → ℕ) (m : ℕ) {H : Type} [Group H] [Fintype H] (z : H) :=
  ∃ j, Frequent m (fun g : H => g^(p j)=z)

theorem power_list (a : ∀ i, X → G i) (target : ∀ i, G i) (p : J → ℕ)
    (count : Fintype.card I ≤ 2^q) (hc : ∀ i, Fintype.card (G i)≤2^R)
    (diam : ∀ i, Diameter (Set.range (a i)) d)
    (pos : 0 < m) (rangeP : ∀ j, 0 < p j ∧ p j≤c)
    (many : ∀ i, powers p m (target i)) (u : List X) :
    ∃ W : Fin (listSize J m q) → List X,
      (∀ j, (W j).length ≤ c*(u.length+walkPrice (Fintype.card X) d m R)) ∧
      (∀ j x, x∈u → x∈W j) ∧
      ∀ i, ∃ j, val (a i) (W j)=target i := by
  let make := fun b : J × List X => copies (u++b.2) (p b.1)
  let test := fun i b => val (a i) (make b)=target i
  have hit (i : I) (_ : i∈univ) : (1:ℚ)/denominator J m ≤
      (draw X J (reach d m R)).avg (fun b => bit (test i b)) := by
    have cap : Fintype.card (G i) ≤ 2^reach d m R :=
      (hc i).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    have l := draw_hit pos (Nat.le_add_left _ R) cap (a i) (diam i)
      (fun _ : J => val (a i) u) (fun j z => z^(p j)=target i) (many i)
    simpa only [test,make,copies_val,val_append] using l
  obtain ⟨w,n,ok,cov⟩ := covers_static _ univ test (denominator_pos J pos)
    (card_univ.trans_le count) hit
  have e : listSize J m q=w.length := n.symm
  refine ⟨fun j => make (w.get (Fin.cast e j)),?_,?_,?_⟩
  · intro j
    have l := draw_length (ok _ (w.get_mem (Fin.cast e j)))
    unfold make
    rw [copies_length,List.length_append]
    exact Nat.mul_le_mul (rangeP _).2 (Nat.add_le_add_left l _)
  · intro j x hx
    exact copies_include hx (rangeP _).1
  · intro i
    obtain ⟨b,bw,bh⟩ := cov i (mem_univ _)
    obtain ⟨j,hj⟩ := List.get_of_mem bw
    refine ⟨Fin.cast e.symm j,?_⟩
    change val (a i) (make (w.get j))=target i
    rw [hj]
    exact bh

end
end DFA.Sampling

/-! A leaf multiplies one designated name by a positive walk over
error letters, then takes a chosen power. The same list of trials
works on arbitrary mixtures of target groups subject to the bounds. -/
namespace DFA.Selector
noncomputable section
open Classical Sampling NormalWords Rows
variable {I X J F : Type} {G : I → Type} [∀ i, Group (G i)]
  {A : Set (∀ i, G i)} {e h c d m R q : ℕ} {T : F → ∀ i, G i}
  {good : I → Prop} {S : Set F}

lemma evaluate (a : X → ∀ i, G i) (w : List X) (i : I) :
    val a w i=val (fun x => a x i) w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [val_cons,val_cons,Pi.mul_apply,ih]

lemma trivial (a : X → ∀ i, G i) (i : I) (one : ∀ x, a x i=1) (w : List X) :
    val a w i=1 := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [val_cons,Pi.mul_apply,one,ih,one_mul]

lemma written {Y H : Type} [Group H] {B : Set H} (a : Y → H)
    (cost : ∀ x, Cost B e (a x)) (w : List Y) : Cost B (w.length*e) (val a w) := by
  induction w with
  | nil => exact Cost.one _ _
  | cons x w ih =>
    rw [val_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (cost x).mul ih

def leafPrice (x e h c d m R : ℕ) := (h+walkPrice x d m R * e)*c

variable [∀ i, Fintype (G i)] [Fintype X] [Fintype J] [Nonempty J]

theorem power_leaf (a : X → ∀ i, G i) (p : J → ℕ)
    (hc : ∀ i, Fintype.card (G i)≤2^R)
    (cheap : ∀ x, Cost A e (a x)) (names : ∀ z ∈ S, Cost A h (T z))
    (quiet : ∀ i, good i → ∀ x, a x i=1)
    (diam : ∀ i, ¬good i → Diameter (Set.range fun x => a x i) d)
    (pos : 0 < m) (rangeP : ∀ j, p j≤c) (many : ∀ i, powers p m (1 : G i))
    (fixed : ∀ z ∈ S, ∀ i, good i → ∀ j, (T z i)^(p j)=T z i) :
    Leaves good S A T (leafPrice (Fintype.card X) e h c d m R) (denominator J m) := by
  intro z hz
  let word (b : J × List X) := (T z*val a b.2)^(p b.1)
  refine ⟨(draw X J (reach d m R)).map word,?_,?_⟩
  · rintro _ ⟨b,hb,rfl⟩
    constructor
    · have l : (b.2).length ≤ walkPrice (Fintype.card X) d m R := draw_length hb
      have w := (written a cheap b.2).weaken (Nat.mul_le_mul_right _ l)
      exact (((names z hz).mul w).pow (p b.1)).weaken (Nat.mul_le_mul_left _ (rangeP _))
    · intro i hi
      unfold word
      rw [Pi.pow_apply,Pi.mul_apply,trivial a i (quiet i hi),mul_one,fixed _ hz i hi]
  · intro i hi
    have cap : Fintype.card (G i) ≤ 2^reach d m R :=
      (hc i).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    have l := draw_hit pos (Nat.le_add_left _ R) cap (fun x => a x i) (diam i hi)
      (fun _ : J => T z i) (fun j v => v^(p j)=1) (many i)
    change _ ≤ (draw X J (reach d m R)).avg (fun b => bit (word b i=1))
    simpa only [word,Pi.pow_apply,Pi.mul_apply,evaluate] using l

theorem power_condition [Group F] [Fintype I] (a : X → ∀ i, G i) (p : J → ℕ)
    (count : Fintype.card I≤2^q) (hc : ∀ i, Fintype.card (G i)≤2^R)
    (cheap : ∀ x, Cost A e (a x)) (names : ∀ z ∈ S, Cost A h (T z))
    (quiet : ∀ i, good i → ∀ x, a x i=1)
    (diam : ∀ i, ¬good i → Diameter (Set.range fun x => a x i) d)
    (pos : 0 < m) (rangeP : ∀ j, p j≤c) (many : ∀ i, powers p m (1 : G i))
    (fixed : ∀ z ∈ S, ∀ i, good i → ∀ j, (T z i)^(p j)=T z i)
    (cl : ClosedTargets S) (ok : Compatible good S T) {z : F} (hz : z∈S) :
    Cost A (treeCost (leafPrice (Fintype.card X) e h c d m R) (denominator J m) q)
      (granted good (T z)) :=
  conditional (power_leaf a p hc cheap names quiet diam pos rangeP many fixed)
    (denominator_pos J pos) cl ok count hz

end
end DFA.Selector

/-! Convert signed cost witnesses to literal words. Shorter words
can be named by a fixed-length array of optional signed letters. -/
namespace DFA.Selector
noncomputable section
open Classical Sampling NormalWords Inverting
variable {X H : Type} [Group H] {z : H} {n : ℕ}

theorem spell {a : X → H} (h : Cost (Set.range a) n z) :
    ∃ w : Signed X, w.length≤n ∧ val (signs a) w=z := by
  obtain ⟨l,rfl,len,ok⟩ := h
  suffices ∃ w : Signed X, w.length=l.length ∧ val (signs a) w=l.prod by
    obtain ⟨w,e,hw⟩ := this
    exact ⟨w,e.trans_le len,hw⟩
  clear len
  induction l with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons t l ih =>
    obtain ⟨w,lw,e⟩ := ih fun g hg => ok g (List.mem_cons_of_mem _ hg)
    have one : ∃ x, signs a x=t := by
      rcases ok t List.mem_cons_self with ⟨x,hx⟩ | ⟨x,hx⟩
      · exact ⟨(x,false),hx⟩
      · exact ⟨(x,true),by simp [signs,hx]⟩
    obtain ⟨x,hx⟩ := one
    exact ⟨x::w,by simp [lw],by rw [val_cons,hx,e,List.prod_cons]⟩

abbrev Script (X : Type) (n : ℕ) := Fin n → Option (X × Bool)
def script (v : Script X n) : Signed X := (List.ofFn v).filterMap id

lemma script_length (v : Script X n) : (script v).length ≤ n :=
  (List.length_filterMap_le _ _).trans_eq List.length_ofFn

lemma script_all (w : Signed X) (len : w.length ≤ n) : ∃ v : Script X n, script v=w := by
  induction n generalizing w with
  | zero =>
    rw [Nat.le_zero] at len
    exact ⟨Fin.elim0,by simp [script,List.length_eq_zero_iff.mp len]⟩
  | succ n ih =>
    cases w with
    | nil => exact ⟨fun _ => none,by simp [script]⟩
    | cons x w =>
      obtain ⟨v,hv⟩ := ih w (Nat.succ_le_succ_iff.mp len)
      refine ⟨Fin.cons (some x) v,?_⟩
      simpa only [script,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,
        List.filterMap_cons,id_eq] using congrArg (List.cons x) hv

theorem signed_cost {a : X → H} (w : Signed X) :
    Cost (Set.range a) w.length (val (signs a) w) := by
  apply (written (signs a) (e:=1) (B:=Set.range a) ?_ w).weaken (by simp)
  rintro ⟨x,_|_⟩
  · exact Cost.letter ⟨x,rfl⟩
  · exact (Cost.letter (show a x∈Set.range a from ⟨x,rfl⟩)).inv

lemma script_card [Fintype X] (n : ℕ) :
    Fintype.card (Script X n)=(Fintype.card X*2+1)^n := by
  simp only [Script,Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_prod,
    Fintype.card_bool]

end
end DFA.Selector

/-! Every even permutation has a word in 3-cycles of length at most
its support size. We remove two transpositions at a time. -/
namespace DFA.Alt
noncomputable section
open Equiv Perm Sampling Finset
variable {E : Type} [Fintype E] [DecidableEq E]

def triples (E : Type) [Fintype E] [DecidableEq E] := {t : Perm E | t.IsThreeCycle}
def cycles (E : Type) [Fintype E] [DecidableEq E] :=
  {t : alternatingGroup E | (t : Perm E).IsThreeCycle}

lemma pair_same {a b c : E} (ab : a ≠ b) (ac : a ≠ c) :
    Cost (triples E) 1 (swap a b * swap a c) := by
  by_cases bc : b=c
  · rw [bc,swap_mul_self]
    exact Cost.one _ _
  exact Cost.letter (isThreeCycle_swap_mul_swap_same ab ac bc)

lemma pair_cost {a b c d : E} (ab : a ≠ b) (cd : c ≠ d) :
    Cost (triples E) 2 (swap a b * swap c d) := by
  by_cases ac : a=c
  · subst c
    exact (pair_same ab cd).weaken (by decide)
  have e : swap a b * swap c d = swap a b * swap a c * (swap c a * swap c d) := by
    simp [swap_comm c a,mul_assoc]
  rw [e]
  exact (pair_same ab ac).mul (pair_same (Ne.symm ac) cd)

omit [Fintype E] [DecidableEq E] in
lemma moved {f : Perm E} (ne : f ≠ 1) : ∃ a, f a ≠ a := by
  by_contra! bad
  exact ne (Equiv.ext bad)

lemma cycle_spelling (n : ℕ) (f : Perm E) (even : sign f = 1) (le : f.support.card ≤ n) :
    Cost (triples E) n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases e : f=1
    · rw [e]; exact Cost.one _ _
    obtain ⟨a,ha⟩ := moved e
    let t := swap a (f a)
    have ts : sign t = -1 := sign_swap ha.symm
    have odd : sign (t*f) = -1 := by rw [map_mul,even,ts,mul_one]
    have ne : t*f ≠ 1 := by
      intro eq
      rw [eq,map_one] at odd
      exact (by decide : (1:ℤˣ) ≠ -1) odd
    obtain ⟨b,hb⟩ := moved ne
    let u := swap b ((t*f) b)
    have pos : sign (u*(t*f)) = 1 := by
      rw [map_mul,odd,show sign u = -1 from sign_swap hb.symm]
      decide
    have l : (t*f).support.card < f.support.card := card_support_swap_mul ha
    have r : (u*(t*f)).support.card < (t*f).support.card := card_support_swap_mul hb
    have rest := ih (u*(t*f)).support.card (by omega) (u*(t*f)) pos le_rfl
    have hit := (pair_cost ha.symm hb.symm).mul rest
    have et : t*t = 1 := swap_mul_self _ _
    have eu : u*u = 1 := swap_mul_self _ _
    change Cost _ _ (t*u*(u*(t*f))) at hit
    rw [← mul_assoc (t*u) u (t*f),mul_assoc t u u,eu,mul_one,← mul_assoc t t f,et,one_mul] at hit
    exact hit.weaken (by omega)

theorem cycle_diameter : Diameter (cycles E) (Fintype.card E) := by
  intro f
  have e : (alternatingGroup E).subtype '' cycles E = triples E := by
    ext t
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro h
      have ht : t.IsThreeCycle := h
      exact ⟨⟨t,ht.mem_alternatingGroup⟩,ht,rfl⟩
  have ok := cycle_spelling (Fintype.card E) f.val (mem_alternatingGroup.mp f.property)
    (card_le_univ _)
  rw [← e] at ok
  obtain ⟨z,hz,equal⟩ := lift_one (alternatingGroup E).subtype ok
  exact (show z=f from Subtype.ext equal) ▸ hz

end
end DFA.Alt

/-! Two successive commutators with 3-cycles take every nonidentity
permutation to a 3-cycle in degree at least eight. -/
namespace DFA.Alt
noncomputable section
open Equiv Perm Sampling Finset
variable {E : Type} [Fintype E] [DecidableEq E]

lemma pick_two (s : Finset E) (space : s.card+2 ≤ Fintype.card E) :
    ∃ b c, b ∉ s ∧ c ∉ s ∧ b ≠ c := by
  obtain ⟨b,_,hb⟩ := exists_mem_not_mem_of_card_lt_card
    (show s.card < (univ : Finset E).card by rw [card_univ]; omega)
  obtain ⟨c,_,hc⟩ := exists_mem_not_mem_of_card_lt_card
    (show (insert b s).card < (univ : Finset E).card by
      rw [card_univ,card_insert_of_not_mem hb]; omega)
  simp only [mem_insert,not_or] at hc
  exact ⟨b,c,hb,hc.2,Ne.symm hc.1⟩

omit [Fintype E] in
def tri (x b c : E) := swap x b * swap b c

lemma tri_cycle {x b c : E} (xb : x ≠ b) (xc : x ≠ c) (bc : b ≠ c) :
    (tri x b c).IsThreeCycle := by
  rw [tri,swap_comm x b]
  exact isThreeCycle_swap_mul_swap_same xb.symm bc xc

lemma noncentral {f : Perm E} (ne : f ≠ 1) (size : 4 ≤ Fintype.card E) :
    ∃ t : Perm E, t.IsThreeCycle ∧ ¬ Commute f t := by
  obtain ⟨x,hx⟩ := moved ne
  obtain ⟨b,c,hb,hc,bc⟩ := pick_two {x,f x} (by
    have h := card_insert_le x ({f x} : Finset E)
    rw [card_singleton] at h
    omega)
  simp only [mem_insert,mem_singleton,not_or] at hb hc
  refine ⟨tri x b c,tri_cycle (Ne.symm hb.1) (Ne.symm hc.1) bc,?_⟩
  intro comm
  have supp : (tri x b c).support = {x,b,c} :=
    support_swap_mul_swap (by simp [Ne.symm hb.1,Ne.symm hc.1,bc])
  have e := mem_support_iff_of_commute comm x
  rw [supp] at e
  simp [hx,Ne.symm hb.2,Ne.symm hc.2] at e

def twist {A : Type} [Group A] (f t : A) := f*t*f⁻¹*t⁻¹

lemma small_twist {f t : Perm E} (ht : t.IsThreeCycle) (nc : ¬ Commute f t) :
    twist f t ≠ 1 ∧ (twist f t).support.card ≤ 6 := by
  constructor
  · intro h
    rw [twist,mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at h
    exact nc h
  have le := (card_le_card (support_mul_le (f*t*f⁻¹) t⁻¹)).trans (card_union_le _ _)
  rw [card_support_conj,support_inv,ht.card_support] at le
  exact le

lemma last_twist {f : Perm E} (ne : f ≠ 1) (space : f.support.card+2 ≤ Fintype.card E) :
    ∃ t : Perm E, t.IsThreeCycle ∧ (twist f t).IsThreeCycle := by
  obtain ⟨x,hx⟩ := moved ne
  obtain ⟨b,c,hb,hc,bc⟩ := pick_two f.support space
  rw [mem_support,not_ne_iff] at hb hc
  have xb : x ≠ b := by rintro rfl; contradiction
  have xc : x ≠ c := by rintro rfl; contradiction
  have yb : f x ≠ b := by exact fun h => xb (f.injective (h.trans hb.symm))
  refine ⟨tri x b c,tri_cycle xb xc bc,?_⟩
  have e : f * tri x b c * f⁻¹ = tri (f x) b c := by
    rw [tri,tri,← mul_assoc,mul_swap_eq_swap_mul f x b,mul_assoc _ f,mul_swap_eq_swap_mul f b c,hb,hc,
      mul_assoc,mul_inv_cancel_right]
  rw [twist,e,tri,tri,mul_inv_rev,swap_inv,swap_inv,← mul_assoc,
    mul_assoc _ (swap b c) (swap b c),swap_mul_self,mul_one,swap_comm (f x) b,swap_comm x b]
  exact isThreeCycle_swap_mul_swap_same yb.symm xb.symm hx

theorem four_conjugates {f : Perm E} (ne : f ≠ 1) (size : 8 ≤ Fintype.card E) :
    ∃ t r : Perm E, t.IsThreeCycle ∧ r.IsThreeCycle ∧ (twist (twist f t) r).IsThreeCycle := by
  obtain ⟨t,ht,nc⟩ := noncentral ne (by omega)
  obtain ⟨h,k⟩ := small_twist ht nc
  obtain ⟨r,hr,d⟩ := last_twist h (by omega)
  exact ⟨t,r,ht,hr,d⟩

end
end DFA.Alt

/-! Match a permutation on a prescribed set by at most one 3-cycle per point.
A conjugation of a 3-cycle therefore costs at most three such factors. -/
namespace DFA.Alt
noncomputable section
open Equiv Perm Sampling Finset
variable {E : Type} [Fintype E] [DecidableEq E]

lemma move_fix (s : Finset E) (space : s.card+3 ≤ Fintype.card E)
    (x y : E) (hx : x ∉ s) (hy : y ∉ s) :
    ∃ t : alternatingGroup E, Cost (cycles E) 1 t ∧ t.val x = y ∧ ∀ a ∈ s, t.val a = a := by
  by_cases xy : x=y
  · exact ⟨1,Cost.one _ _,xy,fun _ _ => rfl⟩
  have le : (insert x (insert y s)).card < (univ : Finset E).card := by
    rw [card_univ]
    have := card_insert_le x (insert y s)
    have := card_insert_le y s
    omega
  obtain ⟨z,_,hz⟩ := exists_mem_not_mem_of_card_lt_card le
  simp only [mem_insert,not_or] at hz
  have tri3 := tri_cycle xy (Ne.symm hz.1) (Ne.symm hz.2.1)
  let t : alternatingGroup E := ⟨tri x y z,tri3.mem_alternatingGroup⟩
  refine ⟨t,Cost.letter tri3,?_,?_⟩
  · change tri x y z x = _
    rw [tri,mul_apply,swap_apply_of_ne_of_ne xy (Ne.symm hz.1),swap_apply_left]
  intro a ha
  have ax : a ≠ x := fun e => hx (e ▸ ha)
  have ay : a ≠ y := fun e => hy (e ▸ ha)
  have az : a ≠ z := fun e => hz.2.2 (e ▸ ha)
  change tri x y z a = a
  rw [tri,mul_apply,swap_apply_of_ne_of_ne ay az,swap_apply_of_ne_of_ne ax ay]

theorem agree (s : Finset E) (space : s.card+2 ≤ Fintype.card E) (g : Perm E) :
    ∃ t : alternatingGroup E, Cost (cycles E) s.card t ∧ ∀ a ∈ s, t.val a = g a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,Cost.one _ _,by simp⟩
  | @insert a s ha ih =>
    rw [card_insert_of_not_mem ha] at space
    obtain ⟨p,hp,ep⟩ := ih (by omega)
    have pa : p.val a ∉ s.image g := by
      rintro h
      obtain ⟨x,hx,he⟩ := mem_image.mp h
      exact ha (p.val.injective ((ep x hx).trans he) ▸ hx)
    have ga : g a ∉ s.image g := by
      rintro h
      obtain ⟨x,hx,he⟩ := mem_image.mp h
      exact ha (g.injective he ▸ hx)
    obtain ⟨q,hq,eq,fixed⟩ := move_fix (s.image g) (by
      have h := card_image_le (f:=g) (s:=s)
      omega) _ _ pa ga
    refine ⟨q*p,(hq.mul hp).weaken ?_,?_⟩
    · rw [card_insert_of_not_mem ha,Nat.add_comm 1]
    intro x hx
    rw [Subgroup.coe_mul,mul_apply]
    rcases mem_insert.mp hx with rfl|hx
    · exact eq
    · rw [ep x hx]
      exact fixed _ (mem_image_of_mem _ hx)

lemma conjugate_agree (t p g : Perm E) (eq : ∀ a ∈ t.support, p a = g a) :
    p*t*p⁻¹ = g*t*g⁻¹ := by
  have H (a : E) (ha : a ∈ t.support) : (g⁻¹*p) a = a := by
    rw [mul_apply,eq a ha,inv_apply_self]
  have comm : g⁻¹*p*t = t*(g⁻¹*p) := by
    ext x
    rw [mul_apply,mul_apply t]
    by_cases h : x ∈ t.support
    · rw [H _ (apply_mem_support.mpr h),H _ h]
    have h' : (g⁻¹*p) x ∉ t.support := by
      intro hy
      have k := (g⁻¹*p).injective (H _ hy)
      exact h (k ▸ hy)
    rw [mem_support,not_ne_iff] at h h'
    rw [h,h']
  rw [mul_assoc g⁻¹ p,inv_mul_eq_iff_eq_mul] at comm
  rw [comm]
  simp only [mul_assoc,mul_inv_cancel,mul_one]

end
end DFA.Alt

/-! Accounting for the lengths of the conjugators in a product of
conjugates. This controls the exact list used for error randomization. -/
namespace DFA.Sampling
noncomputable section
variable {G : Type} [Group G] {S T : Set G} {n m d : ℕ} {x y v : G}

lemma Cost.bind (h : Cost S n x) (k : ∀ a ∈ S, Cost T d a) : Cost T (n*d) x := by
  have j (t) (ht : t ∈ S) : ∃ w ∈ (⊤ : Subgroup G), Cost T d w ∧ MonoidHom.id G w=t :=
    ⟨t,Subgroup.mem_top _,k t ht,rfl⟩
  obtain ⟨w,_,hw,eq⟩ := lift_cost h (MonoidHom.id G) ⊤ j
  exact (show w=x from eq) ▸ hw

def cone (S : Set G) (d : ℕ) (v : G) := {u | ∃ g, Cost S d g ∧ g*v*g⁻¹=u}

lemma cone_le (S : Set G) (d : ℕ) (v : G) : cone S d v ⊆ conjugates v := by
  rintro _ ⟨g,_,rfl⟩
  exact ⟨g,rfl⟩

lemma cone_mono (S : Set G) (v : G) (le : d ≤ m) : cone S d v ⊆ cone S m v := by
  rintro _ ⟨g,h,rfl⟩
  exact ⟨g,h.weaken le,rfl⟩

lemma Cost.push_conjugator (h : Cost (cone S d v) n x) (hy : Cost S m y) :
    Cost (cone S (m+d) v) n (y*x*y⁻¹) := by
  apply (h.project (MulAut.conj y).toMonoidHom).mono
  rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
  refine ⟨y*g,hy.mul hg,?_⟩
  change _ = y*(g*v*g⁻¹)*y⁻¹
  simp only [mul_inv_rev,mul_assoc]

lemma Cost.twist (h : Cost (cone S d v) n x) (hy : y ∈ S) :
    Cost (cone S (d+1) v) (n+n) (Alt.twist x y) := by
  have q := h.inv.push_conjugator (Cost.letter hy)
  rw [add_comm 1] at q
  have u := (h.mono (cone_mono S v (Nat.le_succ d))).mul q
  simpa only [Alt.twist,mul_assoc] using u

end
end DFA.Sampling

namespace DFA.Alt
noncomputable section
open Equiv Perm Sampling
variable {E : Type} [Fintype E] [DecidableEq E]

lemma first_cycle (f : alternatingGroup E) (ne : f ≠ 1) (size : 8 ≤ Fintype.card E) :
    ∃ a ∈ cycles E, Cost (cone (cycles E) 2 f) 4 a := by
  obtain ⟨t,r,ht,hr,cyc⟩ := four_conjugates (f:=f.val) (fun h => ne (Subtype.ext h)) size
  let x : alternatingGroup E := ⟨t,ht.mem_alternatingGroup⟩
  let y : alternatingGroup E := ⟨r,hr.mem_alternatingGroup⟩
  have base : Cost (cone (cycles E) 0 f) 1 f :=
    Cost.letter ⟨1,Cost.one _ _,by simp⟩
  have p := base.twist (show x ∈ cycles E from ht)
  exact ⟨twist (twist f x) y,cyc,p.twist (show y ∈ cycles E from hr)⟩

lemma reach_cycle (size : 5 ≤ Fintype.card E) {a b : alternatingGroup E}
    (ha : a ∈ cycles E) (hb : b ∈ cycles E) :
    ∃ u, Cost (cycles E) 3 u ∧ u*a*u⁻¹=b := by
  obtain ⟨g,hg⟩ := isConj_iff.mp (alternatingGroup.isThreeCycle_isConj size ha hb)
  have s := (show a.val.IsThreeCycle from ha).card_support
  obtain ⟨u,cu,hu⟩ := agree a.val.support (by omega) g.val
  rw [s] at cu
  exact ⟨u,cu,(show u*a*u⁻¹ = g*a*g⁻¹ from Subtype.ext
    (conjugate_agree _ _ _ hu)).trans hg⟩

theorem small_conjugators (f : alternatingGroup E) (ne : f ≠ 1)
    (size : 8 ≤ Fintype.card E) :
    Diameter (cone (cycles E) 5 f) (Fintype.card E * 4) := by
  obtain ⟨a,ha,ca⟩ := first_cycle f ne size
  intro x
  apply Cost.bind (cycle_diameter x)
  intro b hb
  obtain ⟨u,cu,e⟩ := reach_cycle (by omega) ha hb
  rw [← e]
  exact ca.push_conjugator cu

theorem alt_class (size : 8 ≤ Fintype.card E) :
    ClassDiameter (alternatingGroup E) (Fintype.card E * 4) := by
  intro f ne x
  exact (show Cost _ _ x from small_conjugators f ne size x).mono (cone_le _ _ _)

end
end DFA.Alt
