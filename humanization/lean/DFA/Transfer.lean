import DFA.Regularizer

/-!
# Length estimates, shortest identities, and the separation threshold
-/

/-!
A uniform integer-exponent cost certificate. Every non-iterated cost is
bounded by a fixed power of k for k ≥ 2. The computation uses max on sums.
-/
namespace DFA

structure Cost (f : ℕ → ℕ) where
  exp : ℕ
  le : ∀ k, 2 ≤ k → f k ≤ k^exp

namespace Cost
variable {f g : ℕ → ℕ}

def unit : Cost (fun _ => 1) := ⟨0,fun _ _ => le_of_eq (pow_zero _).symm⟩
def var : Cost (fun k => k) := ⟨1,fun _ _ => le_of_eq (pow_one _).symm⟩

def num (a e : ℕ) (h : a ≤ 2^e) : Cost (fun _ => a) :=
  ⟨e,fun _ hk => h.trans (Nat.pow_le_pow_left hk e)⟩

def two : Cost (fun _ => 2) := num 2 1 (by decide)
def three : Cost (fun _ => 3) := num 3 2 (by decide)
def four : Cost (fun _ => 4) := num 4 2 (by decide)
def eight : Cost (fun _ => 8) := num 8 3 (by decide)

def add (a : Cost f) (b : Cost g) : Cost (fun k => f k + g k) where
  exp := max a.exp b.exp + 1
  le k hk := by
    have hp : 0 < k := by omega
    have x := (a.le k hk).trans (Nat.pow_le_pow_right hp (le_max_left _ b.exp))
    have y := (b.le k hk).trans (Nat.pow_le_pow_right hp (le_max_right a.exp _))
    rw [pow_succ']
    apply (Nat.add_le_add x y).trans
    rw [← two_mul]
    exact Nat.mul_le_mul_right _ hk

def mul (a : Cost f) (b : Cost g) : Cost (fun k => f k * g k) where
  exp := a.exp + b.exp
  le k hk := by
    rw [pow_add]
    exact Nat.mul_le_mul (a.le k hk) (b.le k hk)

def power (a : Cost f) (n : ℕ) : Cost (fun k => f k ^ n) where
  exp := a.exp * n
  le k hk := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (a.le k hk) _

def diagonalCost : Cost diagonal := (eight.mul var).mul var
def denCost (a : Cost f) : Cost (fun k => denom k (f k)) :=
  ((eight.mul diagonalCost).mul diagonalCost).mul ((four.mul a).power 3)
def depCost (a : Cost f) : Cost (fun k => depth k (f k)) := (denCost a).mul diagonalCost
def tablesCost := (var.mul var).mul two
def size : Cost listSize :=
  (two.mul diagonalCost).mul ((tablesCost.add (var.add (var.add unit))).add unit)
def cap : Cost capacity := three.add (((size.add unit).mul size).mul var)
def capPlus : Cost capacityPlus := cap.add unit

def lev : Cost level :=
  (unit.add (((two.mul var).add unit).mul (size.mul (depCost cap)))).add (depCost cap)
def leave (a : Cost f) : Cost (fun k => exitCost k (f k)) :=
  (((var.add unit).mul ((a.mul a).mul ((tablesCost.add var).add unit))).mul two).add unit

def entry : Cost (fun k => 1 + exitCost k (capacityPlus k)) :=
  unit.add (leave capPlus)

lemma bound {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    fullCost k r ≤ k^(460*r+124) := by
  have hk' : 2 ≤ k^2 := by nlinarith
  have h := Nat.mul_le_mul (entry.le _ hk') (Nat.pow_le_pow_left (lev.le _ hk') (2*r))
  have e : entry.exp = 62 := by rfl
  have l : lev.exp = 115 := by rfl
  rw [e,l,← pow_mul,← pow_mul,← pow_mul,← pow_add] at h
  unfold fullCost
  convert h using 2
  ring

end Cost

theorem pair_bound {k : ℕ} (hk : 2 ≤ k) : ∃ W : Word, W ≠ [] ∧
    W.length ≤ k^(460*Nat.clog 2 k+124) ∧ Universal k W := by
  obtain ⟨W,ne,len,h⟩ :=
    regularizer_explicit (by omega : 0 < k) (Nat.le_pow_clog (by decide : 1 < 2) k)
  exact ⟨W,ne,len.trans (Cost.bound hk _),h⟩

theorem regularizer_bound {k : ℕ} (hk : 2 ≤ k) : ∃ W : Word, W ≠ [] ∧
    W.length ≤ k^(544*(Nat.clog 2 k+1)) ∧ Universal k W := by
  obtain ⟨W,ne,len,h⟩ := pair_bound hk
  exact ⟨W,ne,len.trans (Nat.pow_le_pow_right (by omega) (by omega)),h⟩

theorem universal_regularizer :
    ∃ c : ℕ, ∀ k : ℕ, 2 ≤ k → ∃ W : Word, W ≠ [] ∧
      W.length ≤ k^(c*(Nat.clog 2 k+1)) ∧ Universal k W := by
  exact ⟨544,fun _ hk => regularizer_bound hk⟩

end DFA

/-!
Positive identities, with agreement of transformations on every table.
The substitution uses only the two equal-length blocks false::W, true::W.
The common prefix W restricts the action to its own image.
-/
namespace DFA
noncomputable section
open Finset
open Classical

def PermutationLaw (k : ℕ) (u v : Word) :=
  ∀ (E : Type) [Fintype E], Fintype.card E ≤ k →
    ∀ t : Table E, (∀ a, Function.Bijective (t a)) → ∀ x, run t x u = run t x v

def TransformationLaw (k : ℕ) (u v : Word) :=
  ∀ (E : Type) [Fintype E], Fintype.card E ≤ k →
    ∀ (t : Table E) x, run t x u = run t x v

variable {E : Type} [Fintype E] {W u v : Word} {k n : ℕ} {t : Table E}

lemma TransformationLaw.restrict (h : TransformationLaw k u v) : PermutationLaw k u v :=
  fun E _ he t _ => h E he t

def encode (W : Word) : Word → Word
  | [] => []
  | b::u => b::(W ++ encode W u)

def substitute (W u : Word) := W ++ encode W u

lemma encode_length (W u : Word) : (encode W u).length = (1+W.length)*u.length := by
  induction u with
  | nil => simp [encode]
  | cons b u ih =>
    simp only [encode,List.length_cons,List.length_append,ih]
    ring

lemma substitute_length (W u : Word) :
    (substitute W u).length = W.length + (1+W.length)*u.length := by
  rw [substitute,List.length_append,encode_length]

lemma encode_inj (W : Word) : Function.Injective (encode W) := by
  intro a b h
  induction a generalizing b with
  | nil => cases b <;> simp_all [encode]
  | cons c a ih =>
    cases b with
    | nil => simp [encode] at h
    | cons d b =>
      have e := List.cons.inj h
      exact congrArg₂ List.cons e.1 (ih (List.append_cancel_left e.2))

lemma substitute_inj (W : Word) : Function.Injective (substitute W) :=
  fun _ _ h => encode_inj W (List.append_cancel_left h)

lemma on_image (reg : Regularizes t W) :
    ∃ q : Table ↥(out t univ W), (∀ b, Function.Bijective (q b)) ∧
      ∀ (x : ↥(out t univ W)) u, (run q x u).val = run t x.val (encode W u) := by
  let S := out t univ W
  have inside (a : Bool) (x : ↥S) : run t x.val (a::W) ∈ S :=
    ends_in t S ((has_marks W).2 a) (belongs _ _ x.property)
  let q : Table ↥S := fun a x => ⟨run t x.val (a::W),inside a x⟩
  refine ⟨q,?_,?_⟩
  · intro a
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_,rfl⟩
    intro y
    have hy : y.val ∈ out t S (a::W) := by
      rw [reg _ ((has_marks W).2 a)]
      exact y.property
    obtain ⟨x,hx,eq⟩ := mem_out.mp hy
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  · intro x u
    induction u generalizing x with
    | nil => rfl
    | cons a u ih =>
      rw [run_cons,ih,encode,run_cons,run_append]
      rfl

lemma Universal.transfer (h : Universal k W) (p : PermutationLaw k u v) :
    TransformationLaw k (substitute W u) (substitute W v) := by
  intro E fe he t x
  obtain ⟨q,b,read⟩ := on_image (h E he t)
  let y : ↥(out t univ W) := ⟨run t x W,belongs t W (mem_univ x)⟩
  have size : Fintype.card ↥(out t univ W) ≤ k := by
    rw [Fintype.card_coe]
    exact upper_card he _
  have eq := congrArg Subtype.val (p _ size q b y)
  rw [read,read] at eq
  rw [substitute,substitute,run_append,run_append]
  exact eq

lemma length_pos (d : u ≠ v) (e : u.length = v.length) : 0 < u.length := by
  by_contra! h
  have a : u = [] := List.length_eq_zero_iff.mp (by omega)
  have b : v = [] := List.length_eq_zero_iff.mp (by omega)
  exact d (a.trans b.symm)

def overhead (k : ℕ) := k^(544*(Nat.clog 2 k+1)+2)

lemma length_overhead (hk : 2 ≤ k) (l : W.length ≤ k^(544*(Nat.clog 2 k+1)))
    (hu : 0 < u.length) : (substitute W u).length ≤ overhead k * u.length := by
  let a := k^(544*(Nat.clog 2 k+1))
  have p : 0 < a := Nat.pow_pos (by omega)
  have le : W.length ≤ a := l
  have big : 3 ≤ k^2 := by nlinarith
  rw [substitute_length,overhead,pow_add]
  calc
    _ ≤ (1+2*W.length)*u.length := by
      nlinarith [Nat.le_mul_of_pos_right W.length hu]
    _ ≤ (a*3)*u.length := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ big)

/-- Transfer any equal-length nontrivial permutation identity. -/
theorem transfer (hk : 2 ≤ k) (d : u ≠ v) (e : u.length = v.length)
    (p : PermutationLaw k u v) :
    ∃ a b : Word, a ≠ b ∧ a.length = b.length ∧
      a.length ≤ overhead k * u.length ∧ TransformationLaw k a b := by
  obtain ⟨W,_,len,reg⟩ := regularizer_bound hk
  refine ⟨substitute W u,substitute W v,fun h => d (substitute_inj W h),?_,
    length_overhead hk len (length_pos d e),reg.transfer p⟩
  rw [substitute_length,substitute_length,e]

/-- No choice of starting state or accepting set separates the two words. -/
def Hard (k n : ℕ) :=
  ∃ a b : Word, a ≠ b ∧ a.length = n ∧ b.length = n ∧
    ∀ (E : Type) [Fintype E], Fintype.card E ≤ k → ∀ (t : Table E) x (final : Set E),
      run t x a ∈ final ↔ run t x b ∈ final

lemma pad (d : u ≠ v) (e : u.length = v.length) (p : TransformationLaw k u v)
    (len : u.length ≤ n) : Hard k n := by
  let z := List.replicate (n-u.length) false
  refine ⟨u++z,v++z,fun h => d (List.append_cancel_right h),?_,?_,?_⟩
  · rw [List.length_append,List.length_replicate,Nat.add_sub_of_le len]
  · rw [List.length_append,List.length_replicate,← e,Nat.add_sub_of_le len]
  · intro E fe he t x final
    rw [run_append,run_append,p E he t x]

theorem separation (hk : 2 ≤ k) (d : u ≠ v) (e : u.length = v.length)
    (p : PermutationLaw k u v) (len : overhead k * u.length ≤ n) : Hard k n := by
  obtain ⟨a,b,ne,eq,le,h⟩ := transfer hk d e p
  exact pad ne eq h (le.trans len)

end
end DFA

/-! The shortest equal-length laws exist. This section makes the transfer
    an inequality between two total natural-valued functions. -/
namespace DFA
noncomputable section
open Classical

variable {E : Type} [Fintype E] {k n : ℕ} {u v : Word}

lemma finite_order (he : Fintype.card E ≤ k) {f : E → E}
    (inj : Function.Injective f) (x : E) :
    f^[k.factorial] x = x := by
  obtain ⟨i,j,lt,le,eq⟩ := repeats_of_card he (fun r => f^[r] x)
  let d := j-i
  have hd : 0 < d := by unfold d; omega
  have low : d ≤ k := by unfold d; omega
  have ret : f^[d] x = x := by
    apply inj.iterate i
    rw [← Function.iterate_add_apply,show i+d=j by unfold d; omega]
    exact eq.symm
  obtain ⟨n,h⟩ := Nat.dvd_factorial hd low
  rw [h,Function.iterate_mul]
  exact Function.iterate_fixed ret n

omit [Fintype E] in
lemma one_letter (t : Table E) (a : Bool) (x : E) (n : ℕ) :
    run t x (List.replicate n a) = (t a)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,run_cons,ih,Function.iterate_succ_apply]

def AtLength (P : Word → Word → Prop) (n : ℕ) :=
  ∃ u v, u ≠ v ∧ u.length = n ∧ v.length = n ∧ P u v

lemma permutation_exists (k : ℕ) : ∃ n, AtLength (PermutationLaw k) n := by
  let r := List.replicate k.factorial false
  refine ⟨k.factorial+1,r++[true],true::r,?_,by simp [r],by simp [r],?_⟩
  · obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.factorial_pos k).ne'
    simp [r,e,List.replicate_succ]
  · intro E fe he t perm x
    have trivial (y : E) : run t y r = y :=
      (one_letter _ _ _ _).trans (finite_order he (perm false).1 _)
    rw [run_append,trivial,run_cons,run_cons,run_nil,trivial]

def hS (k : ℕ) : ℕ := Nat.find (permutation_exists k)

lemma shortest_permutation (k : ℕ) : AtLength (PermutationLaw k) (hS k) :=
  Nat.find_spec (permutation_exists k)

lemma transfer_exists (hk : 2 ≤ k) :
    ∃ n, n ≤ overhead k * hS k ∧ AtLength (TransformationLaw k) n := by
  obtain ⟨u,v,d,a,b,p⟩ := shortest_permutation k
  obtain ⟨x,y,ne,e,le,h⟩ := transfer hk d (a.trans b.symm) p
  exact ⟨x.length,by rwa [← a],x,y,ne,rfl,e.symm,h⟩

lemma transformation_exists (k : ℕ) : ∃ n, AtLength (TransformationLaw k) n := by
  obtain ⟨n,_,u,v,d,a,b,p⟩ := transfer_exists (le_max_right k 2)
  exact ⟨n,u,v,d,a,b,fun E _ he => p E (he.trans (le_max_left k 2))⟩

def hT (k : ℕ) : ℕ := Nat.find (transformation_exists k)

lemma shortest_transformation (k : ℕ) : AtLength (TransformationLaw k) (hT k) :=
  Nat.find_spec (transformation_exists k)

/-- Sharpened numerical version. The old statement below remains available
    under its original name to clients of the transfer module. -/
theorem pair_shortest_transfer (hk : 2 ≤ k) :
    hS k ≤ hT k ∧ hT k ≤ k^(460*Nat.clog 2 k+126) * hS k := by
  constructor
  · obtain ⟨u,v,d,a,b,p⟩ := shortest_transformation k
    exact Nat.find_min' (permutation_exists k) ⟨u,v,d,a,b,p.restrict⟩
  · obtain ⟨u,v,d,a,b,p⟩ := shortest_permutation k
    obtain ⟨W,_,len,reg⟩ := pair_bound hk
    have ne : substitute W u ≠ substitute W v := fun h => d (substitute_inj W h)
    have sz : (substitute W v).length = (substitute W u).length := by
      rw [substitute_length, substitute_length, a, b]
    have ident : AtLength (TransformationLaw k) (substitute W u).length :=
      ⟨_,_,ne,rfl,sz,reg.transfer p⟩
    apply (Nat.find_min' (transformation_exists k) ident).trans
    have hu := length_pos d (a.trans b.symm)
    have p : 0 < k^(460*Nat.clog 2 k+124) := Nat.pow_pos (by omega)
    have big : 3 ≤ k^2 := by nlinarith
    rw [substitute_length, ← a]
    calc
      _ ≤ (1+2*W.length)*u.length := by
        nlinarith [Nat.le_mul_of_pos_right W.length hu]
      _ ≤ (k^(460*Nat.clog 2 k+124)*3)*u.length := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (k^(460*Nat.clog 2 k+124)*k^2)*u.length :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ big)
      _ = _ := by rw [← pow_add]

theorem shortest_transfer (hk : 2 ≤ k) :
    hS k ≤ hT k ∧ hT k ≤ k^(544*(Nat.clog 2 k+1)+2) * hS k := by
  obtain ⟨le,up⟩ := pair_shortest_transfer hk
  exact ⟨le,up.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))⟩

theorem hard_iff : Hard k n ↔ hT k ≤ n := by
  constructor
  · rintro ⟨u,v,d,a,b,hard⟩
    apply Nat.find_min' (transformation_exists k)
    refine ⟨u,v,d,a,b,?_⟩
    intro E fe he t x
    have eq := (hard E he t x {run t x v}).mpr (Set.mem_singleton _)
    exact eq
  · intro hn
    obtain ⟨u,v,d,a,b,p⟩ := shortest_transformation k
    exact pad d (a.trans b.symm) p (a.le.trans hn)

theorem hard_from_permutations (hk : 2 ≤ k) (hn : overhead k * hS k ≤ n) : Hard k n :=
  hard_iff.mpr ((shortest_transfer hk).2.trans hn)

end
end DFA

/-! The worst minimum number of states of a complete deterministic binary
    automaton distinguishing two different length-n words. -/
namespace DFA
noncomputable section
open Classical
open Finset

variable {k m n : ℕ}

/-- A finite prefix tree suffices to separate each given pair. Behavior
    off these two paths may be chosen arbitrarily. -/
def trie (P : Finset Word) : Table ↥P :=
  fun b x => if h : x.val ++ [b] ∈ P then ⟨_,h⟩ else x

lemma read_trie (P : Finset Word) (v : Word) (x : ↥P)
    (h : ∀ u : Word, u <+: v → x.val++u ∈ P) :
    (run (trie P) x v).val = x.val ++ v := by
  induction v generalizing x with
  | nil => simp
  | cons b v ih =>
    have h₁ : x.val++[b] ∈ P := h _ ⟨v,rfl⟩
    have step : (trie P b x).val = x.val++[b] := by simp [trie,h₁]
    rw [run_cons,ih,step,List.append_assoc,List.singleton_append]
    intro u hu
    rw [step,List.append_assoc,List.singleton_append]
    obtain ⟨r,hr⟩ := hu
    exact h _ ⟨r,congrArg (List.cons b) hr⟩

lemma trie_bound (n : ℕ) : ¬ Hard (2*(n+1)) n := by
  rintro ⟨u,v,d,a,b,hard⟩
  let P := u.inits.toFinset ∪ v.inits.toFinset
  have left (w : Word) (hw : w <+: u) : w ∈ P :=
    mem_union.mpr (.inl (List.mem_toFinset.mpr ((List.mem_inits _ _).mpr hw)))
  have right (w : Word) (hw : w <+: v) : w ∈ P :=
    mem_union.mpr (.inr (List.mem_toFinset.mpr ((List.mem_inits _ _).mpr hw)))
  let x : ↥P := ⟨[],left _ List.nil_prefix⟩
  have size : Fintype.card ↥P ≤ 2*(n+1) := by
    rw [Fintype.card_coe]
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)).trans
    rw [List.length_inits,List.length_inits,a,b,two_mul]
  have eq : run (trie P) x u = run (trie P) x v :=
    (hard _ size (trie P) x {run (trie P) x v}).mpr (Set.mem_singleton _)
  have words := congrArg Subtype.val eq
  rw [read_trie P u x left,read_trie P v x right] at words
  exact d (List.append_cancel_left words)

lemma Hard.down (h : Hard k n) (le : m ≤ k) : Hard m n := by
  obtain ⟨u,v,d,a,b,p⟩ := h
  exact ⟨u,v,d,a,b,fun E _ he => p E (he.trans le)⟩

lemma separates_all (n : ℕ) : ∃ k : ℕ, ¬Hard k n := ⟨_,trie_bound n⟩

def separationNumber (n : ℕ) := Nat.find (separates_all n)

theorem separation_iff : k < separationNumber n ↔ Hard k n := by
  constructor
  · intro lt
    exact of_not_not (Nat.find_min (separates_all n) lt)
  · intro hard
    by_contra! le
    exact (Nat.find_spec (separates_all n)) (hard.down le)

theorem separation_threshold : k < separationNumber n ↔ hT k ≤ n :=
  separation_iff.trans hard_iff

theorem lower_bound (hk : 2 ≤ k) (h : k^(544*(Nat.clog 2 k+1)+2) * hS k ≤ n) :
    k < separationNumber n := separation_iff.mpr (hard_from_permutations hk h)

end
end DFA
