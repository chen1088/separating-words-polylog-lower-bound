import DFA.Phases
import DFA.Reachability
import DFA.Mixing

/-!
# Mixed identities, merging, and positive inverses of equal duration
-/

/-! A mixed identity of any sufficiently large length on any finite
nonabelian simple group of bounded order. The final constant is trivial.
The length threshold is an explicit polynomial in the order bound. -/
namespace DFA.Mixed
noncomputable section
open Classical Sampling
variable {G : Type} [Group G]

def evaluate (g : G) (c : ℕ → G) (n : ℕ) :=
  ((List.range n).map (fun i => g * c i)).prod

def realize (c : ℕ → G) (n : ℕ) :=
  ((List.range n).map (fun i => diag G (1+i) (c i))).prod

lemma telescope (g : G) (c : ℕ → G) (n : ℕ) :
    evaluate g c n = (realize c n) g * g^n := by
  induction n with
  | zero => simp [evaluate,realize]
  | succ n ih =>
    have e : evaluate g c (n+1) = evaluate g c n * (g*c n) := by
      simp [evaluate,List.range_succ]
    have q : realize c (n+1) = realize c n * diag G (1+n) (c n) := by
      simp [realize,List.range_succ]
    rw [e,q,ih,Pi.mul_apply,Nat.add_comm 1 n]
    change _ = (realize c n g * (g^(n+1)*c n*(g^(n+1))⁻¹)) * g^(n+1)
    rw [mul_assoc,mul_assoc,mul_assoc,mul_assoc,inv_mul_cancel,mul_one,pow_succ,mul_assoc]

lemma pad {c : ℕ → G} {m n : ℕ} (le : m ≤ n) (hc : ∀ i, m ≤ i → c i = 1) :
    realize c n = realize c m := by
  induction n, le using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    simpa [realize,List.range_succ,hc n hn] using ih

def duration (K : ℕ) := 2*Reach.span (K*K) (productCost K K) 2

variable [Fintype G] [IsSimpleGroup G] {K : ℕ}

omit [Fintype G] [IsSimpleGroup G] in
lemma cost_mono {a b : ℕ} (le : a ≤ b) : productCost a a ≤ productCost b b := by
  unfold productCost unitCost
  gcongr

omit [Group G] [IsSimpleGroup G] in
lemma total_order (card : Fintype.card G ≤ K) : Fintype.card (G → G) ≤ 2^(K*K) := by
  rw [Fintype.card_fun,pow_mul]
  apply (Nat.pow_le_pow_left (card.trans Nat.lt_two_pow_self.le) _).trans
  exact Nat.pow_le_pow_right (by positivity) card

theorem mixed_schedule (card : Fintype.card G ≤ K) (ha : Nonabelian G) (target : G → G) :
    ∃ c : ℕ → G, (∀ i, duration K ≤ i → c i=1) ∧ realize c (duration K) = target := by
  have p : 0<K := lt_of_lt_of_le Fintype.card_pos card
  have hd : 0 < productCost K K := by unfold productCost unitCost; positivity
  obtain ⟨f,hf,eq⟩ := quick_slots (layers G) (K*K) (productCost K K) 2 hd
    (total_order card) (fun s => (layer_diameter ha s).weaken (cost_mono card)) 1 target
  have ex (i : ℕ) : ∃ z : G, (duration K ≤ i → z=1) ∧ (i < duration K → diag G (1+i) z = f i) := by
    by_cases h : i < duration K
    · obtain ⟨z,hz⟩ := MonoidHom.mem_range.mp (hf i h)
      exact ⟨z,fun le => (not_le_of_gt h le).elim,fun _ => hz⟩
    exact ⟨1,fun _ => rfl,fun hi => (h hi).elim⟩
  choose c stop good using ex
  refine ⟨c,stop,?_⟩
  have same : (List.range (duration K)).map (fun i => diag G (1+i) (c i)) =
      (List.range (duration K)).map f :=
    List.map_congr_left fun i hi => good i (List.mem_range.mp hi)
  rw [realize,same]
  exact eq

theorem bounded_mixed (card : Fintype.card G ≤ K) (ha : Nonabelian G)
    (L : ℕ) (large : duration K < L) :
    ∃ c : ℕ → G, c (L-1)=1 ∧ ∀ g : G, evaluate g c L=1 := by
  obtain ⟨c,hc,eq⟩ := mixed_schedule card ha (fun g => (g^L)⁻¹)
  refine ⟨c,hc (L-1) (by omega),fun g => ?_⟩
  rw [telescope,pad large.le hc,eq,inv_mul_cancel]

end
end DFA.Mixed

/-! A mixed word with L constants has L−1 occurrences of the argument.
Expansion at a tuple of inverse guesses gives a positive word. -/
namespace DFA.Inverting
open NormalWords
variable {X G : Type} [Group G]

def applyWord (c : ℕ → List X) (z : List X) : ℕ → List X
  | 0 => c 0
  | n+1 => applyWord c z n ++ z ++ c (n+1)

def applyGroup (c : ℕ → G) (z : G) : ℕ → G
  | 0 => c 0
  | n+1 => applyGroup c z n * z * c (n+1)

def total (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => c 0
  | n+1 => total c n + c (n+1)

lemma apply_value (a : X → G) (c : ℕ → List X) (z : List X) (n : ℕ) :
    val a (applyWord c z n) = applyGroup (fun i => val a (c i)) (val a z) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [applyWord,applyGroup,val_append,val_append,ih]

lemma apply_mass (l : X → ℕ) (c : ℕ → List X) (z : List X) (n : ℕ) :
    mass l (applyWord c z n) = total (fun i => mass l (c i)) n + n*mass l z := by
  induction n with
  | zero => simp [applyWord,total]
  | succ n ih =>
    rw [applyWord,total,mass_append,mass_append,ih]
    ring

lemma apply_eq (c : ℕ → G) (g : G) (n : ℕ) :
    g * applyGroup c g n = Mixed.evaluate g c (n+1) := by
  induction n with
  | zero => simp [applyGroup,Mixed.evaluate,List.range_succ]
  | succ n ih =>
    have step : Mixed.evaluate g c (n+1+1) = Mixed.evaluate g c (n+1) * (g*c (n+1)) := by
      simp [Mixed.evaluate,List.range_succ,mul_assoc]
    rw [applyGroup,step,← ih]
    simp only [mul_assoc]

lemma mixed_inverse (c : ℕ → G) (n : ℕ) (h : ∀ g, Mixed.evaluate g c (n+1)=1) (z : G) :
    applyGroup c z n = z⁻¹ := by
  apply mul_left_cancel (a:=z)
  rw [apply_eq,h,mul_inv_cancel]

abbrev Recipe (X : Type) := ℕ → Signed X

def Valid (a : X → G) (C : Recipe X) (n : ℕ) :=
  ∀ z : G, Mixed.evaluate z (fun i => val (signs a) (C i)) (n+1)=1

def size (C : Recipe X) (n : ℕ) := total (fun i => (C i).length) n
def constants (C : Recipe X) (P : Tuple X) (i : ℕ) := expand P (C i)

lemma recipe_cost {l : X → ℕ} {b : ℕ} {P : Tuple X} (h : Within l b P)
    (C : Recipe X) (n : ℕ) :
    total (fun i => mass l (constants C P i)) n ≤ size C n*b := by
  unfold size
  induction n with
  | zero => exact expand_cost h (C 0)
  | succ n ih =>
    rw [total,total,Nat.add_mul]
    exact Nat.add_le_add ih (expand_cost h (C _))

lemma recipe_inverse {a : X → G} {C : Recipe X} {n : ℕ} {P : Tuple X}
    (valid : Valid a C n) (h : Correct a P) (z : G) :
    applyGroup (fun i => val a (constants C P i)) z n = z⁻¹ := by
  simp only [constants,expansion h]
  exact mixed_inverse _ n valid z

end DFA.Inverting

/-! A positive inverse merger and the exact length after expanding an
auxiliary alphabet. At the next step the fixed mixed template is rebuilt. -/
namespace DFA.Inverting
open NormalWords
variable {X G : Type} [Group G]

def combine (A C : ℕ → List X) (n : ℕ) (z : List X) :=
  applyWord A (applyWord C z n ++ z) n ++ applyWord C (z ++ applyWord A [] n) n

lemma merger (A C : G → G) (z : G) (h : (∀ u, A u=u⁻¹) ∨ ∀ u, C u=u⁻¹) :
    A (C z*z) * C (z*A 1) = z⁻¹ := by
  rcases h with h|h
  · rw [h,h,inv_one,mul_one,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  · rw [h,h,inv_mul_cancel,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]

def merge (C : Recipe X) (n : ℕ) (P Q : Tuple X) : Tuple X :=
  fun i => combine (constants C P) (constants C Q) n [i]

theorem merge_correct {a : X → G} {C : Recipe X} {n : ℕ} {P Q : Tuple X}
    (valid : Valid a C n) (h : Correct a P ∨ Correct a Q) : Correct a (merge C n P Q) := by
  intro i
  simp only [merge,combine,val_append,apply_value,val_nil,val_cons,mul_one]
  exact merger (fun z => applyGroup (fun j => val a (constants C P j)) z n)
    (fun z => applyGroup (fun j => val a (constants C Q j)) z n)
    (a i) (h.imp (recipe_inverse valid) (recipe_inverse valid))

theorem merge_cost (l : X → ℕ) (C : Recipe X) (n : ℕ) (P Q : Tuple X) (i : X) :
    mass l (merge C n P Q i) =
      (n+1) * (total (fun j => mass l (constants C P j)) n +
        total (fun j => mass l (constants C Q j)) n) + (n^2+2*n)*l i := by
  simp only [merge,combine,mass_append,apply_mass,mass_nil,mass_cons]
  ring

def multiplier (C : Recipe X) (n : ℕ) := (n+1)*(size C n+size C n) + (n^2+2*n) + 1

theorem merge_bound {l : X → ℕ} {b : ℕ} (C : Recipe X) (n : ℕ) {P Q : Tuple X}
    (hp : Within l b P) (hq : Within l b Q) :
    Within l (multiplier C n*b) (merge C n P Q) := by
  constructor
  · intro i
    exact (hp.1 i).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  intro i
  rw [merge_cost]
  refine (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add (recipe_cost hp C n) (recipe_cost hq C n)))
    (Nat.mul_le_mul_left _ (hp.1 i))).trans ?_
  unfold multiplier
  rw [Nat.add_mul _ 1 b]
  apply le_trans _ (Nat.le_add_right _ _)
  exact le_of_eq (by ring)

end DFA.Inverting

/-! A single positive tuple works on every assignment covered by the
trials. The assignment may be a coordinate of a larger input. -/
namespace DFA.Inverting
open Classical Finset
variable {I X : Type}

def Uniform (l : X → ℕ) (P : Tuple X) :=
  ∀ i j, l i=l j → mass l (P i) = mass l (P j)

lemma merge_uniform (l : X → ℕ) (C : Recipe X) (n : ℕ) (P Q : Tuple X) :
    Uniform l (merge C n P Q) := by
  intro i j h
  rw [merge_cost,merge_cost,h]

theorem merge_trials (l : X → ℕ) (b : ℕ) (C : Recipe X) (n : ℕ) (P : I → Tuple X)
    (hl : ∀ i, l i ≤ b) (hp : ∀ i, Within l b (P i)) (hu : ∀ i, Uniform l (P i))
    (t : ℕ) (s : Finset I) (hs : s.card ≤ 2^t) :
    ∃ U : Tuple X, Within l (multiplier C n ^ t * b) U ∧ Uniform l U ∧
      ∀ (G : Type) [Group G] (a : X → G), Valid a C n →
        (∃ i ∈ s, Correct a (P i)) → Correct a U := by
  induction t generalizing s with
  | zero =>
    rw [pow_zero,one_mul]
    rw [pow_zero] at hs
    by_cases ne : s.Nonempty
    · obtain ⟨i,hi⟩ := ne
      refine ⟨P i,hp i,hu i,?_⟩
      rintro G inst a hv ⟨j,hj,ok⟩
      rwa [card_le_one_iff.mp hs hi hj]
    refine ⟨fun _ => [],⟨hl,fun _ => Nat.zero_le _⟩,fun _ _ _ => rfl,?_⟩
    rintro G inst a hv ⟨j,hj,_⟩
    exact (ne ⟨j,hj⟩).elim
  | succ t ih =>
    obtain ⟨r,_,hr,hq⟩ := Sampling.halve s hs
    obtain ⟨A,ba,_,ha⟩ := ih r hr
    obtain ⟨B,bb,_,hb⟩ := ih (s \ r) hq
    rw [pow_succ',Nat.mul_assoc]
    refine ⟨merge C n A B,merge_bound C n ba bb,merge_uniform _ _ _ _ _,?_⟩
    rintro G inst a hv ⟨i,hi,ok⟩
    apply merge_correct hv
    by_cases mem : i ∈ r
    · exact .inl (ha G a hv ⟨i,mem,ok⟩)
    · exact .inr (hb G a hv ⟨i,mem_sdiff.mpr ⟨hi,mem⟩,ok⟩)

theorem uniform_inverses [Fintype I] (l : X → ℕ) (b : ℕ) (C : Recipe X) (n : ℕ)
    (P : I → Tuple X) (hl : ∀ i, l i ≤ b) (hp : ∀ i, Within l b (P i))
    (hu : ∀ i, Uniform l (P i)) :
    ∃ U : Tuple X, Within l (multiplier C n ^ Nat.clog 2 (Fintype.card I) * b) U ∧ Uniform l U ∧
      ∀ (G : Type) [Group G] (a : X → G), Valid a C n →
        (∃ i, Correct a (P i)) → Correct a U := by
  obtain ⟨U,bU,eU,hU⟩ := merge_trials l b C n P hl hp hu (Nat.clog 2 (Fintype.card I)) univ
    (by rw [card_univ]; exact Nat.le_pow_clog (by decide) _)
  refine ⟨U,bU,eU,?_⟩
  rintro G inst a hv ⟨i,hi⟩
  exact hU G a hv ⟨i,mem_univ _,hi⟩

end DFA.Inverting

/-! Cyclic deletion of designated occurrences in a positive word
gives all the inverse trials needed at a single leaf. -/
namespace DFA.Inverting
open NormalWords Classical
variable {X I : Type}

theorem cut_trial (l : X → ℕ) (w : List X) (h : ∀ i, i ∈ w) :
    ∃ P : Tuple X, (∀ i, mass l (P i) + l i = mass l w) ∧
      ∀ (G : Type) [Group G] (a : X → G), val a w=1 → Correct a P := by
  choose u v he using fun i => List.append_of_mem (h i)
  refine ⟨fun i => v i ++ u i,?_,?_⟩
  · intro i
    rw [he i,mass_append,mass_append,mass_cons]
    omega
  intro G inst a eq i
  rw [he i,val_append,val_cons] at eq
  have hv := (mul_eq_one_iff_inv_eq.mp eq).symm
  rw [val_append,eq_comm,← mul_eq_one_iff_inv_eq,← mul_assoc,hv,inv_mul_cancel]

theorem invert_cover [Fintype I] (l : X → ℕ) (b : ℕ) (C : Recipe X) (n : ℕ)
    (W : I → List X) (hl : ∀ i, l i ≤ b) (contains : ∀ i j, j ∈ W i)
    (bounded : ∀ i, mass l (W i) ≤ b) :
    ∃ U : Tuple X, Within l (multiplier C n ^ Nat.clog 2 (Fintype.card I) * b) U ∧ Uniform l U ∧
      ∀ (G : Type) [Group G] (a : X → G), Valid a C n →
        (∃ i, val a (W i)=1) → Correct a U := by
  choose P sizes ok using fun i => cut_trial l (W i) (contains i)
  have hp (i) : Within l b (P i) := by
    refine ⟨hl,?_⟩
    intro j
    exact (Nat.le_add_right _ _).trans ((sizes i j).le.trans (bounded i))
  have hu (i) : Uniform l (P i) := by
    intro x y eq
    have e := (sizes i x).trans (sizes i y).symm
    rw [eq] at e
    exact Nat.add_right_cancel e
  obtain ⟨U,bu,eu,good⟩ := uniform_inverses l b C n P hl hp hu
  refine ⟨U,bu,eu,?_⟩
  rintro G inst a hv ⟨i,hi⟩
  exact good G a hv ⟨i,ok i G a hi⟩

end DFA.Inverting

/-! Exact common length. A degree-zero signed expression for the
inverse of one designated letter supplies the second padding word. -/
namespace DFA.Inverting
open NormalWords
variable {G X : Type} [Group G] {m : ℕ} {P : Tuple X}

def Zeros (w : Signed X) := w.countP (fun i => !i.2)
def Ones (w : Signed X) := w.countP Prod.snd
def Fixed (P : Tuple X) (m : ℕ) := ∀ i, (P i).length = m

lemma expand_length (fixed : Fixed P m) (w : Signed X) :
    (expand P w).length = Zeros w + Ones w * m := by
  induction w with
  | nil => simp [expand,Zeros,Ones]
  | cons i w ih =>
    have e : expand P (i::w) = replace P i ++ expand P w := List.flatMap_cons
    rw [e,List.length_append,ih]
    rcases i with ⟨i,_|_⟩ <;>
      simp only [replace, Bool.false_eq_true, ↓reduceIte, List.length_cons,List.length_nil,
        Zeros,Ones,List.countP_cons,Bool.not_false,Bool.not_true,fixed i,Nat.add_mul] <;> omega

lemma length_dvd (fixed : Fixed P m) (V : Signed X) (zero : Zeros V = Ones V) :
    m+1 ∣ (expand P V).length := by
  rw [expand_length fixed,zero]
  exact ⟨Ones V,by ring⟩

theorem two_sizes (m b n : ℕ) (h : m+1 ∣ b) (le : m*(b+1) ≤ n) :
    ∃ i j : ℕ, j ≤ m ∧ i*(m+1) + j*(b+1) = n := by
  let j := n % (m+1)
  have hj : j ≤ m := Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos _))
  have e : b+1 ≡ 1 [MOD m+1] := (Nat.modEq_zero_iff_dvd.mpr h).add_right 1
  have r : j*(b+1) ≡ n [MOD m+1] := by
    have r' := e.mul_left j
    rw [mul_one] at r'
    exact r'.trans (Nat.mod_modEq n (m+1))
  have small := (Nat.mul_le_mul_right (b+1) hj).trans le
  obtain ⟨i,eq⟩ := (Nat.modEq_iff_dvd' small).mp r
  refine ⟨i,j,hj,?_⟩
  rw [Nat.mul_comm i,← eq,Nat.sub_add_cancel small]

def copies (w : List X) : ℕ → List X
  | 0 => []
  | n+1 => copies w n ++ w

lemma copies_length (w : List X) (n : ℕ) : (copies w n).length = n*w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul]

lemma copies_one {a : X → G} {w : List X} (h : val a w=1) (n : ℕ) :
    val a (copies w n)=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,val_append,ih,h,one_mul]

theorem prescribed (fixed : Fixed P m) (i : X) (V W : Signed X) (zero : Zeros V = Ones V)
    (L : ℕ) (large : (expand P W).length + m*((expand P V).length+1) ≤ L) :
    ∃ w : List X, w.length = L ∧ ∀ (H : Type) [Group H] (a : X → H),
      Correct a P → val (signs a) V = (a i)⁻¹ → val a w = val (signs a) W := by
  obtain ⟨u,v,_,eq⟩ := two_sizes m _ (L-(expand P W).length) (length_dvd fixed V zero) (by omega)
  refine ⟨expand P W ++ copies (i :: P i) u ++ copies (i :: expand P V) v,?_,?_⟩
  · rw [List.length_append,List.length_append,copies_length,copies_length,
      List.length_cons,List.length_cons,fixed]
    omega
  intro H inst a hp hv
  have id1 : val a (i :: P i) = 1 := by rw [val_cons,hp i,mul_inv_cancel]
  have id2 : val a (i :: expand P V) = 1 := by rw [val_cons,expansion hp,hv,mul_inv_cancel]
  rw [val_append,val_append,copies_one id1,copies_one id2,mul_one,mul_one,expansion hp]

end DFA.Inverting

/-! Return from an auxiliary alphabet to the original letters. Only
the positions designated for original letters need length one. -/
namespace DFA.Inverting
open NormalWords
variable {X Y I : Type} [Nonempty X]

theorem original_inverses [Fintype I]
    (D : Y → List X) (ι : X → Y) (orig : ∀ i, D (ι i)=[i])
    (b : ℕ) (C : Recipe Y) (n : ℕ) (W : I → List Y)
    (hl : ∀ i, (D i).length ≤ b) (contains : ∀ i j, j ∈ W i)
    (bounded : ∀ i, ((W i).flatMap D).length ≤ b) :
    ∃ m ≤ multiplier C n ^ Nat.clog 2 (Fintype.card I) * b, ∃ P : Tuple X, Fixed P m ∧
      ∀ (G : Type) [Group G] (a : X → G), Valid (val a ∘ D) C n →
        (∃ i, val a ((W i).flatMap D)=1) → Correct a P := by
  let l := fun i => (D i).length
  have small (i) : mass l (W i) ≤ b := by rw [← flatten_mass]; exact bounded i
  obtain ⟨U,bu,eu,good⟩ := invert_cover l b C n W hl contains small
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨mass l (U (ι x)),bu.2 _,fun i => (U (ι i)).flatMap D,?_,?_⟩
  · intro i
    rw [flatten_mass]
    exact eu _ _ (by simp [l,orig])
  rintro G inst a valid ⟨j,hj⟩ i
  rw [flatten_value] at hj
  have hi := good G (val a ∘ D) valid ⟨j,hj⟩ (ι i)
  rw [flatten_value]
  simpa only [Function.comp_def,orig,val_cons,val_nil,mul_one] using hi

omit [Nonempty X] in
lemma expand_limit {P : Tuple X} {m : ℕ} (fixed : Fixed P m) (w : Signed X) :
    (expand P w).length ≤ w.length*(m+1) := by
  have h : Within (fun _ => 1) (m+1) P := by
    refine ⟨fun _ => Nat.succ_le_succ (Nat.zero_le _),fun i => ?_⟩
    rw [mass_one,fixed]
    exact Nat.le_succ _
  simpa only [mass_one] using expand_cost h w

def threshold (u v b : ℕ) := u*(b+1) + b*(v*(b+1)+1)

omit [Nonempty X] in
theorem exact_length {b m : ℕ} {P : Tuple X} (fixed : Fixed P m) (le : m ≤ b)
    (i : X) (V W : Signed X) (zero : Zeros V=Ones V)
    (L : ℕ) (large : threshold W.length V.length b ≤ L) :
    ∃ w : List X, w.length = L ∧ ∀ (H : Type) [Group H] (a : X → H),
      Correct a P → val (signs a) V = (a i)⁻¹ → val a w = val (signs a) W := by
  apply prescribed fixed i V W zero L
  apply le_trans _ large
  unfold threshold
  have h (w : Signed X) : (expand P w).length ≤ w.length*(b+1) :=
    (expand_limit fixed w).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le))
  exact Nat.add_le_add (h W) (Nat.mul_le_mul le (Nat.succ_le_succ (h V)))

end DFA.Inverting
