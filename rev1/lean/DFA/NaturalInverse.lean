import DFA.Labels
import DFA.NaturalMixed
import DFA.Costs

/-!
# Simultaneous equal-length inverses in all natural degrees
-/

/-! Uniform mixed recipe in the enlarged dictionary. Use only
degrees in range and use one fixed labeling per input. -/
namespace DFA.Recognition
noncomputable section
open Classical Alt Ranking Selector Sampling Inverting Bounds
variable {I X : Type} [Fintype I] [Fintype X] {n : I → ℕ} {a : X → ∀ i, A (n i)}
  {k L q r : ℕ}

theorem natural_recipe (count : Fintype.card I≤2^q) (large : 10≤k)
    (lo : ∀ i, 10≤n i) (hi : ∀ i, n i≤k) (has : Enough (fun i => cycles (Fin (n i))) a)
    (size : Fintype.card X≤2^L) (cap : k≤2^L) (scale : k≤2^r) :
    ∃ C : Recipe X, (∀ j, (C j).length ≤ naturalLabel (Fintype.card X) k q L) ∧
      ∀ i, Inverting.Valid (atInput a i) C (naturalDuration r) := by
  obtain ⟨β,names⟩ := natural_labels count large lo hi has size cap
  let M := {d : ℕ // 8≤d ∧ d≤k}
  let f (i : I) : M := ⟨n i,le_trans (by decide : 8≤10) (lo i),hi i⟩
  choose c good using fun m : M => uniform_mixed m.property.1 (m.property.2.trans scale)
  refine common_recipe (F:=fun m : M => A m.val) (f:=f)
    (fun i => back (β i)) c good ?_
  intro j
  let z (d : ℕ) := if h : 8≤d ∧ d≤k then c ⟨d,h⟩ j else 1
  have eq (i) : z (n i) = c (f i) j := dif_pos (f i).property
  have ready := names z
  simp only [eq] at ready
  exact ready

end
end DFA.Recognition

/-! Positive inversion over a finite family in natural degree.
Only the original dictionary construction uses the input diameter. -/
namespace DFA.Recognition
noncomputable section
open Classical Alt Ranking Selector Sampling Inverting Bounds
variable {I X : Type} [Fintype I] [Fintype X] [Nonempty X] {n : I → ℕ}
  {k q d r : ℕ}

def levels (y k : ℕ) := Nat.clog 2 (y+k)

lemma fit (y k : ℕ) : y≤2^levels y k ∧ k≤2^levels y k := by
  have h : y+k≤2^levels y k := Nat.le_pow_clog (by decide) _
  omega

def naturalPrice (x k q d r : ℕ) :=
  let J := Fin (k+1)
  let y := x+listSize J (120*k^4) (q+k*k)
  let b := dictPrice x (6*k+1) d (120*k^4) (k*k)
  expansionPrice y (naturalDuration r) (naturalLabel y k q (levels y k))
    (6*k+1) (k*4) (120*k^4) (k*k) (listSize J (120*k^4) q) b

theorem natural_inverses (a : ∀ i, X → A (n i))
    (diam : ∀ i, Diameter (Set.range (a i)) d)
    (count : Fintype.card I≤2^q) (large : 10≤k)
    (lo : ∀ i, 10≤n i) (hi : ∀ i, n i≤k) (scale : k≤2^r) :
    ∃ l ≤ naturalPrice (Fintype.card X) k q d r, ∃ P : Tuple X,
      Fixed P l ∧ ∀ i, Correct (a i) P := by
  have env := natural_sampler k large lo hi
  obtain ⟨D,orig,bd,has⟩ := env.enlarge count a diam
  obtain ⟨sx,sk⟩ := fit (Fintype.card (Alphabet X (Fin (k+1)) (120*k^4) q (k*k))) k
  have deal := natural_recipe count large lo hi has sx sk scale
  have l := invert_named env count a D Sum.inl orig bd has deal
  rw [letters] at l
  exact l

end
end DFA.Recognition

/-! Costs for the natural sampler, before paying the input diameter.
The number of trials and enlarged alphabet do not depend on it. -/
namespace DFA.Bounds
noncomputable section
open Sampling Selector Recognition
variable {r a b x d y k q : ℕ}

lemma upper_hits (v : Upper r 1 k) : Upper r 11 (120*k^4) := by
  have t : Upper r 7 120 :=
    ⟨(by decide : 120≤2^7).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  exact t.mul (v.pow 4)

lemma upper_walk (u : Upper r a x) (v : Upper r 1 k) (w : Upper r b d) :
    Upper r (130+a+5*b) (walkPrice x d (120*k^4) (k*k)) := by
  have h : Upper r (12+b) (reach d (120*k^4) (k*k)) :=
    ((v.mul v).add (w.mul (upper_hits v))).mono (by omega)
  have c := (h.plus.pow 2).times 16
  exact ((((c.pow 2).times 32).mul u.plus).mul h.plus).mono (by omega)

lemma natural_list (u : Upper r a q) (v : Upper r 1 k) :
    Upper r (16+a) (listSize (Fin (k+1)) (120*k^4) q) := by
  have j : Upper r 2 (Fintype.card (Fin (k+1))) := by rw [Fintype.card_fin]; exact v.plus
  exact ((((upper_hits v).times 2).mul j).mul u.plus).mono (by omega)

lemma natural_alphabet (u : Upper r 1 x) (v : Upper r 1 k) (h : Upper r 1 q) :
    Upper r 20 (x+listSize (Fin (k+1)) (120*k^4) (q+k*k)) :=
  u.add (natural_list (h.add (v.mul v)) v)

lemma upper_bit (u : Upper r 20 y) (v : Upper r 1 k) (h : Upper r 1 q) :
    Upper r 466 (cycleBit y k q) := by
  have f := Upper.const (r:=r) 60
  have symbols := (f.mul f).plus.mul ((u.right 2).plus.pow 5)
  have errors := ((Upper.const (r:=r) 5).times 3).add (Upper.const 24)
  have price := (((Upper.const (r:=r) 1).times 5).times 2).add errors
  have w := upper_walk symbols v (v.right 4)
  have l := ((Upper.const 5).add (w.mul price)).mul (v.times 6).plus
  have weight := (((((upper_hits v).times 2).mul v.plus).mul h.plus).plus.pow 2).times 4
  exact weight.mul l

end
end DFA.Bounds

/-! All signed naming costs have a quadratic logarithm. The trial
merges multiply the logarithm by at most a linear factor. -/
namespace DFA.Bounds
noncomputable section
open Sampling Recognition Inverting Selector
variable {y k q r L a h n : ℕ}

lemma selection_log (bd : L≤21*(r+1)) :
    selectionDepth L (compareDepth L)≤9200*(r+1)*(r+1) := by
  unfold selectionDepth compareDepth edgeDepth rankDepth Depth.countDepth firstDepth guessBits
  nlinarith [Nat.mul_le_mul bd bd]

lemma upper_label (u : Upper r 20 y) (v : Upper r 1 k) (w : Upper r 1 q) :
    Upper r (18400*(r+1)+7372) (naturalLabel y k q (Recognition.levels y k)) := by
  have log := selection_log (u.add v).clog
  have l := v.mul ((((u.right 2).plus.pow 300)).mul
    (((four_depth log).mul (upper_bit u v w)).times 5))
  exact l.mono (by omega)

lemma upper_merge (u : Upper r 1633 n) (v : Upper r a h) :
    Upper r (3271+a) (mergeFactor n h) := by
  have left := u.plus.mul v
  have l := ((u.plus.mul (left.add left)).add ((u.pow 2).add (u.times 2))).plus
  exact l.mono (by omega)

lemma upper_factor (u : Upper r 20 y) (v : Upper r 1 k) (w : Upper r 1 q) :
    Upper r (30000*(r+1)) (mergeFactor (naturalDuration r)
      (naturalLabel y k q (Recognition.levels y k))) :=
  (upper_merge (upper_duration r) (upper_label u v w)).mono (by omega)

end
end DFA.Bounds

/-! The logarithm of the original Cayley diameter enters additively.
It is absent from the depth of all trial merges. -/
namespace DFA.Bounds
noncomputable section
open Sampling Recognition Inverting Selector
variable {r s a b m z t x y q k d : ℕ}

lemma Upper.pad (h : Upper r a x) (le : r≤s) : Upper s a x :=
  ⟨h.out.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)))⟩

lemma upper_tail (u : Upper r 20 y) (v : Upper r 1 k) (h : Upper r 1 x) (w : Upper s 1 d) :
    Upper (r+s) 330
      (trialPrice y (6*k+1) (k*4) (120*k^4) (k*k) * dictPrice x (6*k+1) d (120*k^4) (k*k)
      + dictPrice x (6*k+1) d (120*k^4) (k*k)) := by
  have trial := (v.times 6).plus.mul (u.add (upper_walk u v (v.right 4)))
  have sz := v.pad (Nat.le_add_right r s)
  have dict := ((sz.times 6).plus.mul (upper_walk (h.pad (Nat.le_add_right r s)) sz
    (w.pad (Nat.le_add_left s r)))).plus
  exact ((trial.pad (Nat.le_add_right r s)).mul dict).add dict

lemma cubic_cost (factor : Upper r (30000*(r+1)) m) (len : Upper r 17 t)
    (tail : Upper (r+s) 330 z) :
    m^Nat.clog 2 t * z ≤ 2^(510330*(r+1)^3+330*s) := by
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left factor.out _) tail.out).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left _ len.clog) _).trans
  nlinarith [Nat.zero_le (r^3)]

theorem natural_price (sx : x≤2^r) (sk : k≤2^r) (sq : q≤2^r) (sd : d≤2^s) :
    naturalPrice x k q d r ≤ 2^(510330*(r+1)^3+330*s) := by
  have a := Upper.initial sx
  have b := Upper.initial sk
  have c := Upper.initial sq
  have y := natural_alphabet a b c
  exact cubic_cost (upper_factor y b c) (natural_list c b) (upper_tail y b a (Upper.initial sd))

end
end DFA.Bounds

/-! A concrete quasipolynomial bound for common positive inverses.
Only the logarithm of the number of assignments enters the parameter. -/
namespace DFA.Bounds
noncomputable section
open Selector Sampling NormalWords Inverting
variable {r n y k q f x h : ℕ}

lemma short_merge (v : Upper r 124 n) (w : Upper r 316 h) :
    Upper r 569 (mergeFactor n h) := by
  have left := v.plus.mul w
  exact ((v.plus.mul (left.add left)).add ((v.pow 2).add (v.times 2))).plus

lemma short_tail (u : Upper r 8 y) (v : Upper r 1 k) (t : Upper r 1 x) :
    Upper r 184 (trialPrice y 1 k k k * dictPrice x 1 k k k + dictPrice x 1 k k k) := by
  have l := (u.add (short_walk u v)).times 1
  have b := ((short_walk t v).times 1).plus
  exact (l.mul b).add b

end
end DFA.Bounds

/-! Quantify the word before every generating assignment and every
isomorphic copy of the supplied models. -/
namespace DFA.Bounds
noncomputable section
open Classical Sampling Inverting NormalWords Finset
variable {M X : Type} [Fintype M] [Fintype X] {F : M → Type} [∀ m, Group (F m)]
  [∀ m, Fintype (F m)] {r : ℕ}

abbrev Marked (X : Type) {M : Type} (F : M → Type) [∀ m, Group (F m)] :=
  Σ m, {a : X → F m // Subgroup.closure (Set.range a)=⊤}

lemma marked_size (alphabet : Fintype.card X≤2^r)
    (catalogue : Fintype.card M≤2^r) (small : ∀ m, Fintype.card (F m)≤2^r) :
    Fintype.card (Marked X F)≤2^(2^(2*r+1)) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _m : M, (2^r)^(2^r) := by
      apply sum_le_sum
      intro m _
      apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
      rw [Fintype.card_fun]
      exact (Nat.pow_le_pow_left (small m) _).trans (Nat.pow_le_pow_right (by positivity) alphabet)
    _ ≤ 2^r*(2^r)^(2^r) := by
      rw [sum_const,card_univ,smul_eq_mul]
      exact Nat.mul_le_mul_right _ catalogue
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [pow_succ,two_mul,pow_add]
      have h : r≤2^r := Nat.lt_two_pow_self.le
      nlinarith [Nat.one_le_two_pow (n:=r),Nat.mul_le_mul_right (2^r) h]

omit [Fintype X] in
lemma copy_inverse {H K : Type} [Group H] [Group K] (π : H ≃* K) (P : Tuple X)
    (a : X → H) (gen : Subgroup.closure (Set.range a)=⊤)
    (ok : ∀ b : X → K, Subgroup.closure (Set.range b)=⊤ → Correct b P) :
    Correct a P := by
  have eq : Subgroup.closure (Set.range (π.toMonoidHom ∘ a))=⊤ := by
    rw [Set.range_comp,← π.toMonoidHom.map_closure,gen,
      Subgroup.map_top_of_surjective _ π.surjective]
  intro x
  apply π.injective
  have h := ok _ eq x
  rw [map_inv]
  change π.toMonoidHom (val a (P x)) = _
  rw [NormalWords.val,MonoidHom.map_list_prod,List.map_map]
  exact h

end
end DFA.Bounds

/-! One tuple for all degrees through k and all marked lists satisfying
a common diameter bound. No asymptotic diameter theorem is assumed. -/
namespace DFA.Bounds
noncomputable section
open Classical Equiv Ranking Sampling Inverting Recognition Finset
variable {I X : Type} [Fintype X] {k r s d : ℕ}

theorem natural_positive [Nonempty X] [Fintype I] {n : I → ℕ} (r s : ℕ)
    (a : ∀ i, X → A (n i)) (alphabet : Fintype.card X≤2^r)
    (count : Fintype.card I≤2^(2^r)) (large : 10≤k)
    (lo : ∀ i, 10≤n i) (hi : ∀ i, n i≤k) (scale : k≤2^r)
    (diam : ∀ i, Diameter (Set.range (a i)) (2^s)) :
    ∃ l ≤ 2^(510330*(r+1)^3+330*s), ∃ P : Tuple X, Fixed P l ∧ ∀ i, Correct (a i) P := by
  obtain ⟨l,b,h⟩ := natural_inverses a diam count large lo hi scale
  exact ⟨l,b.trans (natural_price alphabet scale le_rfl le_rfl),h⟩

abbrev Degree (k : ℕ) := {j : Fin (k+1) // 10≤j.val}

abbrev NaturalInputs (X : Type) (k d : ℕ) :=
  Σ j : Degree k, {a : X → A j.val.val // Diameter (Set.range a) d}

lemma degree_size (scale : k≤2^r) : Fintype.card (Degree k)≤2^(r+1) := by
  apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
  rw [Fintype.card_fin,pow_succ]
  have := Nat.one_le_two_pow (n:=r)
  omega

lemma natural_count (alphabet : Fintype.card X≤2^r) (scale : k≤2^r) :
    Fintype.card (NaturalInputs X k d)≤2^(2^(3*r+2)) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _j : Degree k, (2^(2^r*2^r))^(2^r) := by
      apply sum_le_sum
      intro j _
      have bound : Fintype.card (Fin j.val.val)≤2^r := by
        rw [Fintype.card_fin]
        exact (Nat.le_of_lt_succ j.val.isLt).trans scale
      have small : Fintype.card (A j.val.val)≤2^(2^r*2^r) :=
        ((Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
          Frame.one_cost).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul bound bound))
      apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
      rw [Fintype.card_fun]
      exact (Nat.pow_le_pow_left small _).trans (Nat.pow_le_pow_right (by positivity) alphabet)
    _ ≤ 2^(r+1)*(2^(2^r*2^r))^(2^r) := by
      rw [sum_const,card_univ,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (degree_size scale)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have a : r+1 ≤ 2^(r+r+r) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right
        (by decide) (by omega))
      have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : r+r+r+1≤3*r+2)
      rw [pow_succ] at b
      omega

end
end DFA.Bounds

/-! The universal quantifiers over groups and letters occur after
the choice of words, including for isomorphic copies. -/
namespace DFA.Bounds
noncomputable section
open Classical Ranking Sampling Inverting
variable {X : Type} [Fintype X] [Nonempty X] {k r s : ℕ}

theorem natural_universal (s : ℕ) (alphabet : Fintype.card X≤2^r)
    (large : 10≤k) (scale : k≤2^r) :
    ∃ l ≤ 2^(13778910*(r+1)^3+330*s), ∃ P : Tuple X, Fixed P l ∧
      ∀ d, 10≤d → d≤k → ∀ a : X → A d, Diameter (Set.range a) (2^s) → Correct a P := by
  have big : 2^r≤2^(3*r+2) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨l,b,P,fixed,ok⟩ := natural_positive (I:=NaturalInputs X k (2^s))
    (n:=fun i => i.1.val.val) (3*r+2) s (fun i => i.2.val) (alphabet.trans big)
    (natural_count alphabet scale) large (fun i => i.1.property)
    (fun i => Nat.le_of_lt_succ i.1.val.isLt) (scale.trans big) (fun i => i.2.property)
  rw [show 510330*(3*r+2+1)^3=13778910*(r+1)^3 by ring] at b
  refine ⟨l,b,P,fixed,?_⟩
  intro d lo hi a diam
  exact ok ⟨⟨⟨d,Nat.lt_succ_of_le hi⟩,lo⟩,a,diam⟩

/-- If a common upper bound for the symmetric Cayley diameter is
supplied on the models, this covers all generating lists on all copies. -/
theorem natural_generated (alphabet : Fintype.card X≤2^r) (large : 10≤k) (scale : k≤2^r)
    (diam : ∀ d, 10≤d → d≤k → ∀ a : X → A d, Subgroup.closure (Set.range a)=⊤ →
      Diameter (Set.range a) (2^s)) :
    ∃ l ≤ 2^(13778910*(r+1)^3+330*s), ∃ P : Tuple X, Fixed P l ∧
      ∀ (G : Type) [Group G], (∃ d, 10≤d ∧ d≤k ∧ Nonempty (A d ≃* G)) →
      ∀ a : X → G, Subgroup.closure (Set.range a)=⊤ → Correct a P := by
  obtain ⟨l,b,P,fixed,ok⟩ := natural_universal s alphabet large scale
  refine ⟨l,b,P,fixed,?_⟩
  rintro G _ ⟨d,lo,hi,⟨π⟩⟩ a gen
  exact copy_inverse π.symm P a gen fun t h => ok d lo hi t (diam d lo hi t h)

end
end DFA.Bounds
