import DFA.OrbitMixing
import DFA.SupportSplit
import DFA.Averages

/-!
# Collisions for two random short words
-/

/-! Two walks are specified by bits, read from the tail of each list.
An injective labelling of all nonempty suffixes prescribes two partial
bijections, one for each letter. -/
namespace DFA.DiameterProof.Paths
noncomputable section
open Classical Equiv Finset
variable {E : Type} {x : E}

def run (g : Perm E × Perm E) (x : E) : List Bool → E
  | [] => x
  | b::w => (if b then g.1 else g.2) (run g x w)

abbrev Node := Bool × List Bool
def nodes : List Bool → Finset Node
  | [] => ∅
  | b::w => insert (b,w) (nodes w)

lemma size_nodes (w : List Bool) : (nodes w).card ≤ w.length := by
  induction w with
  | nil => simp [nodes]
  | cons b w ih => exact (card_insert_le _ _).trans (Nat.succ_le_succ ih)

lemma parent_nodes {i : Node} {w : List Bool} (h : i ∈ nodes w) : nodes i.2 ⊆ nodes w := by
  induction w with
  | nil => simp [nodes] at h
  | cons b w ih =>
    rw [nodes,mem_insert] at h
    rw [nodes]
    apply Subset.trans _ (subset_insert _ _)
    rcases h with rfl|le
    · exact Subset.rfl
    exact ih le

variable {I : Finset Node}
abbrev Label (I : Finset Node) (x : E) := (↥I ↪ {y : E // y ≠ x})

def paint (f : Label I x) : List Bool → E
  | [] => x
  | b::w => if h : (b,w) ∈ I then (f ⟨(b,w),h⟩).val else x

lemma head_in {b : Bool} {w : List Bool} (h : nodes (b::w) ⊆ I) : (b,w) ∈ I :=
  h (by simp [nodes])

lemma head_label (f : Label I x) {b : Bool} {w : List Bool} (h : (b,w) ∈ I) :
    paint f (b::w) = (f ⟨(b,w),h⟩).val := by simp [paint,h]

lemma paint_inj (f : Label I x) {u v : List Bool} (hu : nodes u ⊆ I) (hv : nodes v ⊆ I)
    (e : paint f u = paint f v) : u = v := by
  cases u <;> cases v
  · rfl
  · rw [head_label f (head_in hv)] at e
    exact False.elim ((f _).property e.symm)
  · rw [head_label f (head_in hu)] at e
    exact False.elim ((f _).property e)
  rw [head_label f (head_in hu),head_label f (head_in hv)] at e
  have a := congrArg Subtype.val (f.injective (Subtype.ext e))
  exact congrArg (fun p : Node => p.1::p.2) a

def Closed (I : Finset Node) := ∀ i ∈ I, nodes i.2 ⊆ I

lemma closed_both (u v : List Bool) : Closed (nodes u ∪ nodes v) := by
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact (parent_nodes h).trans subset_union_left
  · exact (parent_nodes h).trans subset_union_right

abbrev Branch (I : Finset Node) (b : Bool) := {i : ↥I // i.val.1 = b}

def source (c : Closed I) (f : Label I x) (b : Bool) : Branch I b ↪ E where
  toFun i := paint f i.val.val.2
  inj' i j e := Subtype.ext (Subtype.ext (Prod.ext (i.property.trans j.property.symm)
    (paint_inj f (c _ i.val.property) (c _ j.val.property) e)))

def finish (f : Label I x) (b : Bool) : Branch I b ↪ E :=
  ⟨fun i => (f i.val).val,fun _ _ e => Subtype.ext (f.injective (Subtype.ext e))⟩

def fits (c : Closed I) (f : Label I x) (b : Bool) (g : Perm E) : Prop :=
  ∀ i, g (source c f b i) = finish f b i

def valid (c : Closed I) (f : Label I x) (g : Perm E × Perm E) : Prop :=
  fits c f true g.1 ∧ fits c f false g.2

lemma runs {c : Closed I} {f : Label I x} {g : Perm E × Perm E}
    (h : valid c f g) (w : List Bool) (hw : nodes w ⊆ I) :
    run g x w = paint f w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have mem := head_in hw
    rw [run,ih (c _ mem),head_label f mem]
    cases b
    · exact h.2 ⟨⟨(_,w),mem⟩,rfl⟩
    · exact h.1 ⟨⟨(_,w),mem⟩,rfl⟩

lemma unique {c : Closed I} {f t : Label I x} {g : Perm E × Perm E}
    (h : valid c f g) (a : valid c t g) : f = t := by
  apply Function.Embedding.ext
  rintro ⟨⟨b,w⟩,mem⟩
  have u : nodes (b::w) ⊆ I := by rw [nodes]; exact insert_subset mem (c _ mem)
  have e := (runs h _ u).symm.trans (runs a _ u)
  rw [head_label f mem,head_label t mem] at e
  exact Subtype.ext e

end
end DFA.DiameterProof.Paths

/-! Probability of the prescribed partial bijections for a fixed labelling. -/
namespace DFA.DiameterProof.Paths
noncomputable section
open Classical Equiv Finset
variable {X E : Type} {x : E} {I : Finset Node} {k : ℕ}

def twice (M : Law X) : Law (X × X) :=
  M.bind (fun a => M.map (fun b => (a,b)))

lemma pair_mass (M : Law X) (P Q : X → Prop) :
    mass (twice M) (fun g => P g.1 ∧ Q g.2) = mass M P * mass M Q := by
  have e (a b : X) : bit (P a ∧ Q b) = bit (P a) * bit (Q b) := by
    by_cases p : P a <;> simp [p]
  change M.avg (fun a => M.avg (fun b => bit (P a ∧ Q b))) = _
  simp only [e,M.scale]
  rw [mul_comm]
  unfold mass
  rw [← M.scale]
  exact M.congr fun _ _ => mul_comm _ _

lemma num_branches (I : Finset Node) :
    Fintype.card (Branch I true) + Fintype.card (Branch I false) = I.card := by
  have e := Fintype.card_subtype_compl (fun i : ↥I => i.val.1 = true)
  simp only [Bool.not_eq_true,Fintype.card_coe] at e
  have h : Fintype.card (Branch I true) ≤ I.card :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_coe I)
  change Fintype.card (Branch I false) = I.card - Fintype.card (Branch I true) at e
  omega

variable [Fintype E] {M : Law (Perm E)}

lemma branch_mass (a : Samples M k) (c : Closed I) (f : Label I x)
    (b : Bool) (hi : I.card ≤ k) :
    let r : ℚ := Fintype.card E
    r-1 ≤ r*r^Fintype.card (Branch I b)*mass M (fits c f b) := by
  have h : Fintype.card (Branch I b) ≤ k :=
    (Fintype.card_subtype_le _).trans ((Fintype.card_coe I).le.trans hi)
  let r : ℚ := Fintype.card E
  let p := mass M (fits c f b)
  let d := Fintype.card (Branch I b)
  have pos : 1 ≤ r := by unfold r; exact_mod_cast (show 1 ≤ Fintype.card E from Fintype.card_pos_iff.mpr ⟨x⟩)
  have le : ((Fintype.card E).descFactorial d : ℚ) ≤ r^d :=
    by unfold r; exact_mod_cast Nat.descFactorial_le_pow (Fintype.card E) d
  have w : r^2 - 1 ≤ r^2*((Fintype.card E).descFactorial d : ℚ)*p :=
    (a.event (source c f b) (finish f b) h).1
  change r-1 ≤ r*r^d*p
  apply le_of_mul_le_mul_left _ (show 0 < r by linarith)
  calc
    _ ≤ r^2-1 := by linarith
    _ ≤ _ := w
    _ ≤ r^2*r^d*p := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left le (sq_nonneg _)) (mass_nonneg _ _)
    _ = _ := by ring

lemma valid_mass (a : Samples M k) (c : Closed I) (f : Label I x) (hi : I.card ≤ k) :
    let r : ℚ := Fintype.card E
    r-2 ≤ r*r^I.card*mass (twice M) (valid c f) := by
  let r : ℚ := Fintype.card E
  have pos : 1 ≤ r := by unfold r; exact_mod_cast (show 1 ≤ Fintype.card E from Fintype.card_pos_iff.mpr ⟨x⟩)
  have p := sub_nonneg.mpr pos
  have s := branch_mass a c f true hi
  have t := branch_mass a c f false hi
  have st := mul_le_mul s t p (p.trans s)
  apply le_of_mul_le_mul_left _ (show 0 < r by linarith)
  unfold valid
  rw [pair_mass,←num_branches I,pow_add]
  apply le_trans (b:=(r-1)*(r-1)) (by linarith)
  exact st.trans_eq (by dsimp [r]; ring)

lemma label_count [DecidableEq E] (x : E) (I : Finset Node) :
    Fintype.card (Label I x) = (Fintype.card E - 1).descFactorial I.card := by
  have e : Fintype.card {y : E // y ≠ x} = Fintype.card E - 1 := by
    simp
  rw [Fintype.card_embedding_eq,e,Fintype.card_coe]

end
end DFA.DiameterProof.Paths

/-! Loss from forbidding repetition in the labels. -/
namespace DFA.DiameterProof.Paths
variable {n j : ℕ}

lemma label_loss (le : j+1 ≤ n) :
    let r : ℚ := n
    (r-(j:ℚ)^2)*r^j ≤ r*((n-1).descFactorial j:ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let r : ℚ := n
    let t : ℚ := j
    have h : t+1 ≤ r := by unfold t r; exact_mod_cast (show j+1 ≤ n by omega)
    have a : 0 ≤ t := by unfold t; positivity
    have b : 0 ≤ r := by unfold r; positivity
    have e : ((n-1-j : ℕ) : ℚ) = r-(t+1) := by
      rw [Nat.sub_sub,Nat.cast_sub (show 1+j ≤ n by omega)]
      simp [r,t,add_comm]
    dsimp only
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,e,pow_succ]
    have step : (r-(t+1)^2)*r ≤ (r-(t+1))*(r-t^2) := by
      nlinarith [mul_nonneg a b,mul_nonneg (add_nonneg a zero_le_one) (sq_nonneg t)]
    calc
      _ = (r-(t+1)^2)*r*r^j := by unfold r t; ring
      _ ≤ (r-(t+1))*(r-t^2)*r^j := mul_le_mul_of_nonneg_right step (pow_nonneg b _)
      _ = (r-(t+1))*((r-t^2)*r^j) := mul_assoc _ _ _
      _ ≤ (r-(t+1))*(r*((n-1).descFactorial j:ℚ)) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.mpr h)
      _ = _ := by unfold r; ring

lemma collision_estimate (le : j+1 ≤ n) (p : 2 ≤ n) (a : ℚ)
    (bound : ((n-1).descFactorial j:ℚ)*((n:ℚ)-2) ≤ n*(n:ℚ)^j*(1-a)) :
    (n:ℚ)*a ≤ (j:ℚ)^2+2 := by
  let r : ℚ := n
  let t : ℚ := j
  have h : 2 ≤ r := by unfold r; exact_mod_cast p
  have pos : 0 < r := by linarith
  have d := mul_le_mul_of_nonneg_left bound pos.le
  have q : (r-t^2)*r^j*(r-2) ≤ r*(r*r^j*(1-a)) :=
    (mul_le_mul_of_nonneg_right (label_loss le) (sub_nonneg.mpr h)).trans (by
      rw [mul_assoc]; exact d)
  change r*a ≤ t^2+2
  apply le_of_mul_le_mul_left _ (mul_pos pos (pow_pos pos j))
  linarith only [q,mul_nonneg (sq_nonneg t) (pow_nonneg pos.le j)]

end DFA.DiameterProof.Paths

/-! Different instruction lists give different endpoints with high probability.
The estimate covers all starts simultaneously in expectation. -/
namespace DFA.DiameterProof.Paths
noncomputable section
open Classical Equiv Finset
variable {E : Type} [Fintype E] [DecidableEq E] {M : Law (Perm E)} {k : ℕ}

theorem collision (a : Samples M (2*k)) (room : 2*k+2 ≤ Fintype.card E)
    (x : E) {u v : List Bool} (lu : u.length ≤ k) (lv : v.length ≤ k) (ne : u ≠ v) :
    (Fintype.card E:ℚ)*mass (twice M) (fun g => run g x u = run g x v) ≤
      (2*(k:ℚ))^2+2 := by
  let I := nodes u ∪ nodes v
  have hi : I.card ≤ 2*k := (card_union_le _ _).trans (by
    rw [two_mul]; exact Nat.add_le_add ((size_nodes u).trans lu) ((size_nodes v).trans lv))
  have c := closed_both u v
  let F := fun f : Label I x => valid c f
  let r : ℚ := Fintype.card E
  let P := fun g => run g x u = run g x v
  have d : ∑ f : Label I x, mass (twice M) (F f) ≤ mass (twice M) (fun g => ¬ P g) := by
    apply disjoint_sum_bound F
    · intro g _ f _ h eq
      have h₁ := runs h u subset_union_left
      have h₂ := runs h v subset_union_right
      exact ne (paint_inj f subset_union_left subset_union_right (h₁.symm.trans (eq.trans h₂)))
    exact fun _ _ _ _ _ _ => unique
  rw [mass_neg] at d
  have l : (I.card:ℚ) ≤ 2*(k:ℚ) := by exact_mod_cast hi
  apply le_trans _ (add_le_add_right (pow_le_pow_left₀ (Nat.cast_nonneg I.card) l 2) 2)
  apply collision_estimate (show I.card+1 ≤ Fintype.card E by omega) (by omega)
  calc
    _ = ∑ _ : Label I x, (r-2) := by
      rw [sum_const,card_univ,label_count,nsmul_eq_mul]
    _ ≤ ∑ f : Label I x, r*r^I.card*mass (twice M) (F f) :=
      sum_le_sum fun f _ => valid_mass a c f hi
    _ = r*r^I.card*(∑ f : Label I x, mass (twice M) (F f)) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left d (by unfold r; positivity)

end
end DFA.DiameterProof.Paths

/-! The collision probability of independent pairs is the product
of the two collision probabilities. -/
namespace DFA.DiameterProof.Paths
noncomputable section
open Classical Finset
variable {X Y : Type}

lemma right_scale (L : Law X) (f : X → ℚ) (c : ℚ) :
    L.avg (fun x => f x * c) = L.avg f * c := by
  rw [mul_comm,← L.scale]
  exact L.congr fun _ _ => mul_comm _ _

lemma expand_law [Fintype X] (L : Law X) (f : X → ℚ) :
    L.avg f = ∑ x, mass L (fun y => y = x) * f x := by
  unfold mass
  simp only [← right_scale,← L.sum]
  apply L.congr
  intro x _
  rw [sum_eq_single_of_mem x (mem_univ x),bit_true rfl,one_mul]
  exact fun y _ ne => by rw [bit_false (Ne.symm ne),zero_mul]

lemma exchange [Fintype Y] (L : Law X) (M : Law Y) (f : X → Y → ℚ) :
    L.avg (fun x => M.avg (f x)) = M.avg (fun y => L.avg (fun x => f x y)) := by
  simp only [expand_law M,L.sum,L.scale]

def coll (L : Law X) := L.avg fun x => L.avg fun y => bit (x=y)
lemma coll_nonneg (L : Law X) : 0 ≤ coll L :=
  L.lower fun _ _ => L.lower fun _ _ => bit_nonneg _

def joint (L : Law X) (M : Law Y) : Law (X × Y) :=
  L.bind (fun x => M.map (fun y => (x,y)))

lemma coll_joint [Fintype X] (L : Law X) (M : Law Y) :
    coll (joint L M) = coll L * coll M := by
  have decomp (x u : X) (y v : Y) :
      bit ((x,y) = (u,v)) = bit (x=u) * bit (y=v) := by
    by_cases e : x=u <;> simp [e]
  change L.avg (fun x => M.avg (fun y => L.avg (fun u => M.avg
    (fun v => bit ((x,y) = (u,v)))))) = _
  unfold coll
  rw [← right_scale]
  apply L.congr
  intro x _
  rw [exchange M L,← right_scale]
  apply L.congr
  intro u _
  simp only [decomp,M.scale]

lemma coll_all [Fintype X] [Nonempty X] :
    (Fintype.card X:ℚ) * coll (Law.uniform (univ : Finset X) univ_nonempty) = 1 := by
  let L := Law.uniform (univ : Finset X) univ_nonempty
  change (Fintype.card X:ℚ) * L.avg (fun x => L.avg fun y => bit (x=y)) = 1
  rw [← L.scale]
  have h (x : X) : (Fintype.card X:ℚ)*L.avg (fun y => bit (x=y)) = 1 := by
    rw [← card_univ,Law.uniform_mul,sum_eq_single_of_mem x (mem_univ x),bit_true rfl]
    exact fun _ _ ne => bit_false ne.symm
  simp only [h,L.fixed]

end
end DFA.DiameterProof.Paths

/-! Averaging over the two words and the initial point. -/
namespace DFA.DiameterProof.Paths
noncomputable section
open Classical Equiv Finset
variable {E : Type} [Fintype E] {M : Law (Perm E)} {k : ℕ}

abbrev Instructions (k : ℕ) := Fin k → Bool

def allLaw (X : Type) [Fintype X] [Nonempty X] :=
  Law.uniform (univ : Finset X) univ_nonempty

def endpoints (k : ℕ) (g : Perm E × Perm E) (x : E) : Law E :=
  (allLaw (Instructions k)).map fun u => run g x (List.ofFn u)

def skew (L : Law E) : ℚ := (Fintype.card E:ℚ)*coll L

lemma skew_nonneg (L : Law E) : 0 ≤ skew L :=
  mul_nonneg (Nat.cast_nonneg _) (coll_nonneg L)

def loss (k : ℕ) : ℕ := (2*k)^2+3

lemma spread [DecidableEq E] (a : Samples M (2*k)) (room : 2*k+2 ≤ Fintype.card E)
    (wide : Fintype.card E ≤ 2^k) (x : E) :
    (twice M).avg (fun g => skew (endpoints k g x)) ≤ (loss k:ℚ) := by
  let L := allLaw (Instructions k)
  let r : ℚ := Fintype.card E
  let F := fun (u v : Instructions k) g => bit (run g x (List.ofFn u) = run g x (List.ofFn v))
  let b := (2*(k:ℚ))^2+2
  have prob (u v : Instructions k) :
      r*(twice M).avg (F u v) ≤ b+r*bit (u=v) := by
    by_cases eq : u=v
    · rw [bit_true eq,mul_one]
      have l := (twice M).upper (f:=F u v) fun _ _ => bit_le _
      exact (mul_le_of_le_one_right (by unfold r; positivity) l).trans
        (le_add_of_nonneg_left (by unfold b; positivity))
    rw [bit_false eq,mul_zero,add_zero]
    exact collision a room x (by simp) (by simp) (List.ofFn_injective.ne eq)
  have diag : r*coll L ≤ 1 := by
    have sz : Fintype.card E ≤ Fintype.card (Instructions k) := by
      simpa [Instructions,Fintype.card_fun] using wide
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast sz :
      (Fintype.card E:ℚ) ≤ Fintype.card (Instructions k)) (coll_nonneg L)).trans_eq coll_all
  change (twice M).avg (fun g => r*L.avg (fun u => L.avg (fun v => F u v g))) ≤ _
  rw [(twice M).scale, exchange (twice M) L,← L.scale]
  apply le_trans (b:= L.avg (fun u => L.avg (fun v => b+r*bit (u=v))))
  · apply L.mono
    intro u _
    rw [exchange (twice M) L,← L.scale]
    exact L.mono fun v _ => prob u v
  simp only [L.add,L.fixed,L.scale]
  change b+r*coll L ≤ _
  unfold b loss
  push_cast
  linarith

lemma spread_pair [DecidableEq E] [Nonempty E] (a : Samples M (2*k))
    (room : 2*k+2 ≤ Fintype.card E) (wide : Fintype.card E ≤ 2^k) :
    ∃ g : Perm E × Perm E, M.ok g.1 ∧ M.ok g.2 ∧
      (allLaw E).avg (fun x => skew (endpoints k g x)) ≤ (loss k:ℚ) := by
  let f := fun g (x : E) => skew (endpoints k g x)
  obtain ⟨g,ok,b⟩ := (twice M).pick_min (fun g => (allLaw E).avg (f g))
  obtain ⟨u,hu,v,hv,rfl⟩ := ok
  refine ⟨(u,v),hu,hv,b.trans ?_⟩
  rw [exchange]
  exact (allLaw E).upper fun x _ => spread a room wide x

end
end DFA.DiameterProof.Paths
