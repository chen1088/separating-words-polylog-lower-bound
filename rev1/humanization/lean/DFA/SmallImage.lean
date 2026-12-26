import DFA.MainResults

/-!
# A lower bound on the image of each short word

A common prefix D and the blocks 0D, 1D turn a transformation identity
on k points into an identity on any finite automaton with at most k
images under D. The automaton may have arbitrarily many states.
-/

namespace DFA
noncomputable section
open Real
universe u

variable {σ : Type u} {k n m d : ℕ} {x y : Word}

/-- Rank counts all possible starting states, including unreachable ones. -/
def wordRank (A : DFA Bool σ) (z : Word) : ℕ :=
  (Set.range fun s => A.evalFrom s z).ncard

theorem wordRank_factor [Fintype σ] (A : DFA Bool σ) (p z q : Word) :
    wordRank A (p ++ z ++ q) ≤ wordRank A z := by
  let f (w : Word) (s : σ) := A.evalFrom s w
  have eq : f (p ++ z ++ q) = f q ∘ (f z ∘ f p) := by
    funext s
    simp only [f, Function.comp_apply, evalFrom_of_append]
  change (Set.range (f (p ++ z ++ q))).ncard ≤ (Set.range (f z)).ncard
  rw [eq, Set.range_comp]
  exact (Set.ncard_image_le (Set.finite_range _)).trans
    (Set.ncard_le_ncard (Set.range_comp_subset_range _ _))

/-- The two encoded letters are arbitrary self-maps of the image of D. -/
theorem TransformationLaw.small_image [Fintype σ] (h : TransformationLaw k x y)
    (A : DFA Bool σ) (D : Word) (size : wordRank A D ≤ k) :
    A.eval (substitute D x) = A.eval (substitute D y) := by
  let S := Set.range fun s => A.evalFrom s D
  letI := Fintype.ofFinite ↥S
  let enter (s : σ) : ↥S := ⟨A.evalFrom s D, s, rfl⟩
  let M : DFA Bool ↥S := ⟨fun s b => enter (A.step s.val b), enter A.start, ∅⟩
  have read (w : Word) (s : ↥S) :
      (M.evalFrom s w).val = A.evalFrom s.val (encode D w) := by
    induction w generalizing s with
    | nil => rfl
    | cons b w ih =>
      change (M.evalFrom (M.step s b) w).val = A.evalFrom (A.step s.val b) (D ++ encode D w)
      rw [ih, evalFrom_of_append]
  have card : Fintype.card ↥S ≤ k := by
    rw [← Nat.card_eq_fintype_card, Set.Nat.card_coe_set_eq]
    exact size
  have e := congrArg Subtype.val (h.eval_eq M card)
  simp only [eval,read] at e
  simp only [eval,substitute,evalFrom_of_append]
  exact e

/-- The length 2 + 3 hT(k) suffices simultaneously for both letters. -/
theorem two_letter_images (k : ℕ) :
    ∃ x y : Word, x ≠ y ∧ x.length = 2 + 3*hT k ∧ y.length = 2 + 3*hT k ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ) (b : Bool),
        wordRank A [b] ≤ k → A.eval x = A.eval y := by
  obtain ⟨x,y,ne,hx,hy,law⟩ := shortest_transformation k
  let D : Word := [false,true]
  refine ⟨substitute D x,substitute D y,fun e => ne (substitute_inj D e),?_,?_,?_⟩
  · rw [substitute_length,hx]; rfl
  · rw [substitute_length,hy]; rfl
  intro σ _ A b small
  apply law.small_image
  cases b
  · exact (wordRank_factor A [] [false] [true]).trans small
  · exact (wordRank_factor A [false] [true] []).trans small

namespace ShortWords

lemma counts (D w : Word) (b : Bool) :
    (encode D w).count b = w.count b + w.length * D.count b := by
  induction w with
  | nil => simp [encode]
  | cons a w ih =>
    simp only [encode,List.count_cons,List.count_append,ih,List.length_cons,add_mul,one_mul]
    omega

/-- A simple covering block, with no optimality claim. -/
def cover (d : ℕ) : Word := (Search.words d).flatten

lemma cover_length (d : ℕ) : (cover d).length = d * 2^d := by
  have num : (Search.words d).length = 2^d := by
    induction d with
    | zero => rfl
    | succ i ih => simp [Search.words,ih,pow_succ,Nat.mul_two]
  have lengths (L : List Word) (h : ∀ w ∈ L, w.length = d) :
      L.flatten.length = d * L.length := by
    induction L with
    | nil => simp
    | cons w L ih =>
      rw [List.flatten_cons,List.length_append,List.length_cons,h w (by simp),
        ih (fun v hv => h v (by simp [hv]))]
      ring
  rw [cover,lengths _ (fun _ h => Search.mem_words.mp h),num]

lemma cover_factor (z : Word) (hz : z.length ≤ d) :
    ∃ p q : Word, cover d = p ++ z ++ q := by
  let tail := List.replicate (d-z.length) false
  have mem : z ++ tail ∈ Search.words d :=
    Search.mem_words.mpr (by rw [List.length_append,List.length_replicate]; omega)
  obtain ⟨l,r,eq⟩ := List.append_of_mem mem
  refine ⟨l.flatten,tail ++ r.flatten,?_⟩
  simp only [cover,eq,List.flatten_append,List.flatten_cons,List.append_assoc]


/-- A single balanced pair works for all words of length at most d.
The length used before padding is d 2^d + (1 + d 2^d) m. -/
theorem fixed_budget (hm : 2 ≤ m) (fits : d*2^d + (1+d*2^d)*m ≤ n) :
    ∃ x y : Word, x ≠ y ∧ x.length = n ∧ y.length = n ∧
      (∀ b : Bool, x.count b = y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        ∀ z : Word, z.length ≤ d → Search.states m ≤ wordRank A z := by
  obtain ⟨ne,hx,hy,same⟩ := Search.pair_valid hm
  let D := cover d
  let L := d*2^d + (1+d*2^d)*m
  let pad := List.replicate (n-L) false
  have len (w : Word) (h : w.length = m) : (substitute D w ++ pad).length = n := by
    rw [List.length_append,substitute_length,h,cover_length,List.length_replicate]
    exact Nat.add_sub_of_le fits
  refine ⟨_,_,?_,len _ hx,len _ hy,?_,?_⟩
  · exact fun h => ne (substitute_inj D (List.append_cancel_right h))
  · intro b
    simp only [substitute,List.count_append,counts,same b,hx,hy]
  intro σ _ A sep z hz
  obtain ⟨p,q,eq⟩ := cover_factor z hz
  have rank : wordRank A D ≤ wordRank A z := by
    rw [show D = _ from eq]
    exact wordRank_factor A p z q
  by_contra! lt
  have law := (Search.price_iff ne (hx.trans hy.symm)).mp lt
  have e := law.small_image A D rank
  apply sep
  rw [mem_accepts,mem_accepts,eval,evalFrom_of_append,evalFrom_of_append]
  exact iff_of_eq (congrArg (fun s => A.evalFrom s pad ∈ A.accept) e)

variable {a r : ℕ}

/-- Set d = a r and m = 2^r. Since d+1 ≤ m ≤ 2^d, the cost is at most
2^d m^2 = 2^((a+2)r). -/
lemma fits (ha : 1 ≤ a) (room : a*r + 1 ≤ 2^r) :
    (a*r)*2^(a*r) + (1+(a*r)*2^(a*r))*2^r ≤ 2^((a+2)*r) := by
  have le : 2^r ≤ 2^(a*r) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left r ha)
  have product := Nat.mul_le_mul_right (2^r+1) room
  have cost : (a*r)*(2^r+1)+1 ≤ 2^r*2^r := by nlinarith
  calc
    _ = (a*r)*(2^r+1)*2^(a*r) + 2^r := by ring
    _ ≤ ((a*r)*(2^r+1)+1)*2^(a*r) := by rw [add_mul,one_mul]; omega
    _ ≤ (2^r*2^r)*2^(a*r) := Nat.mul_le_mul_right _ cost
    _ = _ := by rw [← pow_add,← pow_add,show r+r+a*r = (a+2)*r by ring]

def scale (a n : ℕ) := Nat.log 2 n / (a+2)

lemma scale_large (a b : ℕ) : ∃ N, ∀ n ≥ N, b ≤ scale a n := by
  refine ⟨2^(b*(a+2)),fun _ hn => ?_⟩
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_log_of_pow_le (by decide) hn)

lemma available (ha : 1 ≤ a) : ∃ N, ∀ n ≥ N, 2 ≤ 2^(scale a n) ∧
    (a*scale a n)*2^(a*scale a n) + (1+(a*scale a n)*2^(a*scale a n))*2^(scale a n) ≤ n := by
  obtain ⟨b,hb⟩ := Inverse.beyond a 1
  obtain ⟨N,high⟩ := scale_large a (b+1)
  refine ⟨N+1,?_⟩
  intro n hn
  have large := high n (by omega)
  have room := hb (scale a n) (by omega)
  rw [pow_one,mul_add,mul_one] at room
  refine ⟨Inverse.two_le (by omega),(fits ha (by omega)).trans ?_⟩
  exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_div_le (Nat.log 2 n) (a+2))).trans
    (Nat.pow_log_le_self _ (by omega))


/-- Changing the length parameter from n to 2^r costs a constant
depending on a in the inverse estimate. -/
lemma growth (a : ℕ) (h : SharpConclusion 4) :
    ∃ c N : ℕ, ∀ n ≥ N, Nat.log 2 n <
      c * (Nat.log 2 (Search.states (2^(scale a n))))^4 * (Nat.log 2 (Nat.log 2 n)+1) := by
  obtain ⟨C,B,bound⟩ := Search.states_sharp h
  obtain ⟨N,large⟩ := scale_large a B
  refine ⟨(a+2)*C,N,?_⟩
  intro n hn
  have enough : B ≤ 2^(scale a n) :=
    (large n hn).trans (Nat.lt_two_pow_self.le)
  have h₁ := bound _ enough
  rw [Nat.log_pow (by decide : 1<2)] at h₁
  have h₂ : Nat.log 2 n < (a+2)*(scale a n+1) := Nat.lt_mul_div_succ _ (by omega)
  have h₃ : scale a n ≤ Nat.log 2 n := Nat.div_le_self _ _
  refine h₂.trans_le ((Nat.mul_le_mul_left _ h₁).trans ?_)
  simp only [← mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right h₃) 1)

end ShortWords

/-- The same pair forces large rank simultaneously for all the indicated z.
The fraction a/(a+2) can be taken arbitrarily close to one. -/
theorem SharpInput.large_images (h : SharpInput 4) (a : ℕ) (ha : 1 ≤ a) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ x y : Word,
      x ≠ y ∧ x.length = n ∧ y.length = n ∧ (∀ b : Bool, x.count b = y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        ¬ (x ∈ A.accepts ↔ y ∈ A.accepts) →
        ∀ z : Word, z.length ≤ a * (Nat.log 2 n / (a+2)) →
        exp (c * (log n / log (log n))^(1/4:ℝ)) ≤ (wordRank A z : ℝ) := by
  obtain ⟨c,pos,B,low⟩ := real_lower_bound
    (f := fun n => Search.states (2^(ShortWords.scale a n)))
    (ShortWords.growth a (sharp_inverse (by decide) h))
  obtain ⟨N,high⟩ := ShortWords.available ha
  refine ⟨c,pos,B+N,?_⟩
  intro n hn
  obtain ⟨big,len⟩ := high n (by omega)
  obtain ⟨x,y,ne,hx,hy,same,force⟩ := ShortWords.fixed_budget.{u} big len
  refine ⟨x,y,ne,hx,hy,same,?_⟩
  intro σ _ A sep z hz
  exact (low n (by omega)).trans (by exact_mod_cast force σ A sep z hz)

end
end DFA
