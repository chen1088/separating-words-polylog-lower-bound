import DFA.OrbitMixing
import DFA.Averages

/-!
# Splitting by short conjugates of a set of points
-/

/-! Event bounds for the finite distributions used below. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset
variable {X I : Type} {M : Law X} {P Q : X → Prop}

lemma mass_nonneg (M : Law X) (P : X → Prop) : 0 ≤ mass M P :=
  M.lower fun _ _ => bit_nonneg _

lemma mass_le_one (M : Law X) (P : X → Prop) : mass M P ≤ 1 :=
  M.upper fun _ _ => bit_le _

lemma mass_neg (M : Law X) (P : X → Prop) : mass M (fun x => ¬P x) = 1 - mass M P := by
  simp only [mass,bit_not,M.sub,M.fixed]

lemma mass_mono (h : ∀ x, M.ok x → P x → Q x) : mass M P ≤ mass M Q := by
  apply M.mono
  intro x hx
  by_cases p : P x
  · rw [bit_true p,bit_true (h x hx p)]
  rw [bit_false p]; exact bit_nonneg _

lemma mass_sum_bound {s : Finset I} (F : I → X → Prop)
    (h : ∀ x, M.ok x → P x → ∃ i ∈ s, F i x) :
    mass M P ≤ ∑ i ∈ s, mass M (F i) := by
  unfold mass
  rw [← M.sum]
  apply M.mono
  intro x hx
  by_cases p : P x
  · obtain ⟨i,hi,q⟩ := h x hx p
    apply (le_trans _ (single_le_sum (f:=fun j => bit (F j x)) (fun _ _ => bit_nonneg _) hi))
    simp only [bit_true p,bit_true q,le_refl]
  rw [bit_false p]
  exact sum_nonneg (fun _ _ => bit_nonneg _)

lemma disjoint_sum_bound {s : Finset I} (F : I → X → Prop)
    (h : ∀ x, M.ok x → ∀ i ∈ s, F i x → P x)
    (unique : ∀ x, M.ok x → ∀ i ∈ s, ∀ j ∈ s, F i x → F j x → i = j) :
    (∑ i ∈ s, mass M (F i)) ≤ mass M P := by
  unfold mass
  rw [← M.sum]
  apply M.mono
  intro x hx
  by_cases a : ∃ i ∈ s, F i x
  · obtain ⟨i,hi,p⟩ := a
    rw [sum_eq_single_of_mem i hi,bit_true p,bit_true (h x hx i hi p)]
    exact fun j hj ne => bit_false (fun q => ne (unique x hx j hj i hi q p))
  push_neg at a
  rw [sum_eq_zero (fun i hi => bit_false (a i hi))]
  exact bit_nonneg _

end
end DFA.DiameterProof

/-! If few targets are still reachable after fixing a set, a short
random conjugate rules out any particular ordered pair with positive
probability. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset Equiv Sampling
variable {E : Type} [Fintype E] {x y : E} {M : Law (Perm E)}

lemma pair_cap (h : Samples M 2) (xy : x ≠ y) (a b : E) :
    let n : ℚ := Fintype.card E
    n^2*((n-1)*n)*mass M (fun g => g x=a ∧ g y=b) ≤ n^2+1 := by
  by_cases ne : a=b
  · subst b
    have no (g : Perm E) : ¬ (g x = a ∧ g y = a) :=
      fun e => xy (g.injective (e.1.trans e.2.symm))
    simp only [mass,bit_false (no _),M.fixed,mul_zero]
    positivity
  exact (h.two_points le_rfl xy ne).2

lemma pair_row (h : Samples M 2) (xy : x ≠ y) (a : E) (s : Finset E)
    (big : 1 ≤ (Fintype.card E:ℚ)) :
    let n : ℚ := Fintype.card E
    n^2*((n-1)*n)*mass M (fun g => g x=a ∧ g y∈s) ≤ s.card*(n^2+1) := by
  let n : ℚ := Fintype.card E
  have p : 0 ≤ n-1 := sub_nonneg.mpr big
  have v : 0 ≤ n := (by positivity)
  have b := mass_sum_bound (s:=s) (fun b (g : Perm E) => g x=a ∧ g y=b)
    (P:=fun g => g x=a ∧ g y∈s) (M:=M) (fun g _ e => ⟨g y,e.2,e.1,rfl⟩)
  apply (mul_le_mul_of_nonneg_left b (show 0 ≤ n^2*((n-1)*n) by positivity)).trans
  rw [mul_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun b _ => pair_cap h xy a b)

theorem pair_gap (h : Samples M 2) (big : 100 ≤ Fintype.card E)
    (xy : x ≠ y) (s : E → Finset E)
    (gap : ∀ a, 20*(s a).card ≤ 19*Fintype.card E) :
    (1:ℚ)/100 ≤ mass M (fun g => g y ∉ s (g x)) := by
  let n : ℚ := Fintype.card E
  have hn : 100 ≤ n := by unfold n; exact_mod_cast big
  have pn : 0 < n := by linarith
  have p : 0 < n-1 := by linarith
  have sums := mass_sum_bound (s:=univ)
    (fun a (g : Perm E) => g x=a ∧ g y∈s a) (P:=fun g => g y∈s (g x)) (M:=M)
    (fun g _ e => ⟨g x,mem_univ _,rfl,e⟩)
  let q := mass M (fun g => g y ∈ s (g x))
  have upper : n^2*((n-1)*n)*q ≤ n * (19*n/20 * (n^2+1)) := by
    apply (mul_le_mul_of_nonneg_left sums (show 0 ≤ n^2*((n-1)*n) by positivity)).trans
    rw [mul_sum,show n = (univ : Finset E).card by rw [card_univ]]
    conv_rhs => rw [← nsmul_eq_mul,← sum_const]
    rw [card_univ]
    apply sum_le_sum
    intro a _
    apply (pair_row h xy a (s a) (show 1 ≤ n by linarith)).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have le : 20*((s a).card:ℚ) ≤ 19*n := by unfold n; exact_mod_cast gap a
    unfold n at *
    linarith
  change (1:ℚ)/100 ≤ mass M (fun g => ¬ g y ∈ s (g x))
  rw [mass_neg]
  change (1:ℚ)/100 ≤ 1-q
  have ratio : 19*n/20*(n^2+1) ≤ n^2*(n-1)*(99/100) := by
    have f : 4*n^2-99*n-95 ≥ 0 := by nlinarith
    nlinarith [mul_nonneg pn.le f]
  have a := upper.trans (mul_le_mul_of_nonneg_left ratio pn.le)
  have b : q ≤ 99/100 := by
    apply le_of_mul_le_mul_left _ (show 0 < n^2*((n-1)*n) by positivity)
    linarith only [a]
  linarith

end
end DFA.DiameterProof

/-! Splitting by short conjugates of a set of points. This uses the
finite covering argument also employed for transformation tables. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset Equiv Sampling
variable {E : Type} [Fintype E] [DecidableEq E]
  {S : Set (Perm E)} {B : Finset E} {x y : E}

def targets (S : Set (Perm E)) (l : ℕ) (B : Finset E) (x : E) : Finset E :=
  univ.filter fun y => ∃ g, Sampling.Cost S l g ∧ (∀ b ∈ B, g b=b) ∧ g x=y

def splitLength (n : ℕ) := 2*n^43+2

/-- The generated group is transitive on ordered pairs of distinct points. -/
def PairAction (S : Set (Perm E)) :=
  ∀ x y a b : E, x ≠ y → a ≠ b →
    ∃ g ∈ Subgroup.closure S, g x=a ∧ g y=b

lemma Rich.pairs (h : Rich S) (room : 4 ≤ Fintype.card E) : PairAction S := by
  intro x y a b xy ab
  obtain ⟨g,hg,eq⟩ := h.tuples (I:=Bool) (by simpa) (two xy) (two ab)
  exact ⟨g,hg,DFunLike.congr_fun eq false,DFunLike.congr_fun eq true⟩

omit [DecidableEq E] in
lemma PairAction.single (h : PairAction S) (room : 2 ≤ Fintype.card E) (x a : E) :
    ∃ g ∈ Subgroup.closure S, g x=a := by
  haveI : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp room
  obtain ⟨y,yx⟩ := exists_ne x
  obtain ⟨b,ba⟩ := exists_ne a
  obtain ⟨g,hg,hx,_⟩ := h x y a b yx.symm ba.symm
  exact ⟨g,hg,hx⟩

omit [DecidableEq E] in
lemma PairAction.tuples (h : PairAction S) (room : 2 ≤ Fintype.card E)
    (I : Type) [Fintype I] (hi : Fintype.card I ≤ 2) : reachesAll S (relabel I) := by
  intro x y
  cases isEmpty_or_nonempty I with
  | inl empty =>
    exact ⟨1, (Subgroup.closure S).one_mem, Function.Embedding.ext fun i => isEmptyElim i⟩
  | inr inhabited =>
    obtain ⟨i⟩ := inhabited
    by_cases lone : ∀ j : I, i=j
    · obtain ⟨g,hg,eq⟩ := h.single room (x i) (y i)
      refine ⟨g,hg,Function.Embedding.ext ?_⟩
      intro j
      rw [← lone j]
      exact eq
    obtain ⟨j,ij⟩ := not_forall.mp lone
    obtain ⟨g,hg,gi,gj⟩ := h _ _ _ _ (x.injective.ne ij) (y.injective.ne ij)
    have all : ({i,j} : Finset I)=univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simp [ij]; exact hi)
    refine ⟨g,hg,Function.Embedding.ext ?_⟩
    intro t
    have mem : t ∈ ({i,j} : Finset I) := all.symm ▸ mem_univ t
    rcases mem_insert.mp mem with rfl|tj
    · exact gi
    rw [mem_singleton.mp tj]
    exact gj

theorem missed_pairs (h : PairAction S) (big : 100 ≤ Fintype.card E)
    (s : E → Finset E) (gap : ∀ a, 20*(s a).card ≤ 19*Fintype.card E) :
    ∃ T : Finset (Perm E), T.card ≤ 300*(Nat.log 2 (Fintype.card E)+1) ∧
      (∀ g ∈ T, Sampling.Cost S (Fintype.card E^43) g) ∧
      ∀ x y, x ≠ y → ∃ g ∈ T, g y ∉ s (g x) := by
  let n := Fintype.card E
  let L := Nat.log 2 n+1
  have p : n < 2^L := Nat.lt_pow_succ_log_self (by decide) _
  let U := (univ : Finset (E × E)).filter fun z => z.1 ≠ z.2
  have size : U.card ≤ 2^(L+L) := by
    apply (card_le_univ _).trans
    rw [Fintype.card_prod,pow_add]
    exact Nat.mul_le_mul p.le p.le
  obtain ⟨M,cost,test⟩ := tuple_samples (h.tuples (by omega)) (by omega)
  obtain ⟨w,len,good,all⟩ := covers_static M U
    (fun z g => g z.2 ∉ s (g z.1)) (by decide : 0<100) size
    (fun _ hz => pair_gap test big (mem_filter.mp hz).2 s gap)
  refine ⟨w.toFinset,(List.toFinset_card_le _).trans ?_,?_,?_⟩
  · change w.length ≤ 300*L
    have a : 0<L := Nat.succ_pos _
    omega
  · exact fun g hg => cost _ (good _ (List.mem_toFinset.mp hg))
  intro x y ne
  obtain ⟨g,hg,e⟩ := all (x,y) (mem_filter.mpr ⟨mem_univ _,ne⟩)
  exact ⟨g,List.mem_toFinset.mpr hg,e⟩

theorem pair_splitting (h : PairAction S) (big : 100 ≤ Fintype.card E)
    (gap : ∀ a, 20*(targets S (splitLength (Fintype.card E)) B a).card
      ≤ 19*Fintype.card E) :
    Fintype.card S ≤ Fintype.card E ^ (B.card * (300*(Nat.log 2 (Fintype.card E)+1))) := by
  obtain ⟨T,size,cost,all⟩ := missed_pairs h big _ gap
  let f (p : S) (g : T) (x : B) := p.val (g.val.symm x)
  have inj : Function.Injective f := by
    intro p q eq
    apply Subtype.ext
    apply Perm.ext
    intro x
    let u := q.val⁻¹ * p.val
    by_cases fix : x = u x
    · exact ((q.val.eq_symm_apply).mp fix).symm
    obtain ⟨g,hg,miss⟩ := all x (u x) fix
    apply miss.elim
    have cu : Sampling.Cost S 2 u := (Sampling.Cost.letter q.property).inv.mul (Sampling.Cost.letter p.property)
    refine mem_filter.mpr ⟨mem_univ _,g*u*g⁻¹,(cost g hg).conjugate cu,?_,?_⟩
    · intro b hb
      have e := congrFun (congrFun eq ⟨g,hg⟩) ⟨b,hb⟩
      change p.val (g.symm b) = q.val (g.symm b) at e
      change g (q.val.symm (p.val (g.symm b))) = b
      rw [e,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    · simp
  apply (Fintype.card_le_of_injective f inj).trans
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ size)

theorem splitting (h : Rich S) (big : 100 ≤ Fintype.card E)
    (gap : ∀ a, 20*(targets S (splitLength (Fintype.card E)) B a).card
      ≤ 19*Fintype.card E) :
    Fintype.card S ≤ Fintype.card E ^ (B.card * (300*(Nat.log 2 (Fintype.card E)+1))) :=
  pair_splitting (h.pairs (by omega)) big gap

end
end DFA.DiameterProof
