import DFA.Products
import DFA.Socle
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype

/-!
# Short random words on prescribed tuples
-/

/-! Short representatives in an orbit. Fibers need only be respected
by left multiplication, as for an ordered tuple of points or a coset. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset Sampling
variable {G Y : Type} [Group G] {S : Set G} {f : G → Y}

def Respects (f : G → Y) : Prop :=
  ∀ a g h, f g = f h → f (a*g) = f (a*h)

def Reaches (S : Set G) (f : G → Y) (n : ℕ) (y : Y) :=
  ∃ h, Sampling.Cost S n h ∧ f h = y

lemma stable_path {d : ℕ} (ok : Respects f)
    (stop : ∀ y, Reaches S f (d+1) y → Reaches S f d y)
    {g : G} (hg : g ∈ Subgroup.closure S) : Reaches S f d (f g) := by
  obtain ⟨_,w,rfl,len,hw⟩ := (short_iff _).mp hg
  clear hg len
  induction w with
  | nil => exact ⟨1,Sampling.Cost.one _ _,rfl⟩
  | cons a l ih =>
    obtain ⟨h,c,e⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    have p : Sampling.Cost S 1 a := by
      rcases hw a List.mem_cons_self with x|x
      · exact Sampling.Cost.letter x
      simpa using (Sampling.Cost.letter x).inv
    exact stop _ ⟨a*h,(p.mul c).weaken (by omega),ok a _ _ e⟩

variable [Fintype Y]

theorem short_path (ok : Respects f) {g : G} (hg : g ∈ Subgroup.closure S) :
    Reaches S f (Fintype.card Y) (f g) := by
  let U (i : ℕ) := univ.filter (Reaches S f i)
  have mem (y : Y) (i : ℕ) : y ∈ U i ↔ Reaches S f i y := by simp [U]
  have go (i : ℕ) : Reaches S f i (f g) ∨ i < (U i).card := by
    induction i with
    | zero =>
      exact .inr (card_pos.mpr ⟨f 1,(mem _ _).mpr ⟨1,Sampling.Cost.one _ _,rfl⟩⟩)
    | succ i ih =>
      rcases ih with ⟨u,p,h⟩|many
      · exact .inl ⟨u,p.weaken (by omega),h⟩
      by_cases stop : U (i+1) ⊆ U i
      · obtain ⟨u,p,h⟩ := stable_path (d:=i) ok
          (fun y hy => (mem y i).mp (stop ((mem y (i+1)).mpr hy))) hg
        exact .inl ⟨u,p.weaken (by omega),h⟩
      have sub : U i ⊆ U (i+1) := by
        intro y hy
        obtain ⟨u,p,h⟩ := (mem _ _).mp hy
        exact (mem _ _).mpr ⟨u,p.weaken (by omega),h⟩
      exact .inr (lt_of_le_of_lt many (card_lt_card ⟨sub,stop⟩))
  exact (go (Fintype.card Y)).resolve_right (not_lt.mpr (card_le_univ _))

theorem short_tuple {E I : Type} [Fintype E] [Fintype I]
    (act : G →* Equiv.Perm E) (v : I → E) {g : G} (hg : g ∈ Subgroup.closure S) :
    ∃ a, Sampling.Cost S (Fintype.card E ^ Fintype.card I) a ∧ ∀ i, act a (v i) = act g (v i) := by
  let u (a : G) (i : I) := act a (v i)
  have ok : Respects u := by
    intro a h k eq
    funext i
    simp only [u,map_mul,Equiv.Perm.mul_apply]
    exact congrArg (act a) (congrFun eq i)
  obtain ⟨a,p,w⟩ := short_path ok hg
  rw [Fintype.card_fun] at p
  exact ⟨a,p,congrFun w⟩

end
end DFA.DiameterProof

/-! Extending a partial bijection to an even permutation. Two spare
points suffice, including when the prescribed points form a single list. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Function
variable {E I : Type} [Fintype E] [Fintype I] [DecidableEq E]

omit [DecidableEq E] in
lemma extend_embedding (x y : I ↪ E) : ∃ a : Perm E, ∀ i, a (x i) = y i := by
  let e := x.toEquivRange.symm.trans y.toEquivRange
  refine ⟨e.extendSubtype,?_⟩
  intro i
  rw [extendSubtype_apply_of_mem e _ (Set.mem_range_self i)]
  change (e (x.toEquivRange i)).val = _
  simp [e]

theorem even_extension (x y : I ↪ E) (h : Fintype.card I + 2 ≤ Fintype.card E) :
    ∃ a ∈ alternatingGroup E, ∀ i, a (x i) = y i := by
  obtain ⟨g,hg⟩ := extend_embedding x y
  rcases Int.units_eq_one_or (sign g) with even|odd
  · exact ⟨g,mem_alternatingGroup.mpr even,hg⟩
  have space : 1 < Fintype.card ((Set.range y)ᶜ : Set E) := by
    rw [Fintype.card_compl_set,← Fintype.card_congr y.toEquivRange]
    omega
  obtain ⟨p,q,ne⟩ := Fintype.one_lt_card_iff.mp space
  refine ⟨Equiv.swap p.val q.val * g,mem_alternatingGroup.mpr ?_,?_⟩
  · rw [map_mul,sign_swap (fun eq => ne (Subtype.ext eq)),odd]
    simp
  intro i
  rw [Perm.mul_apply,hg]
  exact swap_apply_of_ne_of_ne (fun eq => p.property ⟨i,eq⟩)
    (fun eq => q.property ⟨i,eq⟩)

omit [Fintype E] [Fintype I] [DecidableEq E] in
def relabel (I : Type) : Perm E →* Perm (I ↪ E) where
  toFun a :=
    { toFun := fun x => x.trans a.toEmbedding
      invFun := fun x => x.trans a.symm.toEmbedding
      left_inv := by intro x; ext i; exact a.symm_apply_apply (x i)
      right_inv := by intro x; ext i; exact a.apply_symm_apply (x i) }
  map_one' := by ext x i; rfl
  map_mul' _ _ := by ext x i; rfl

omit [Fintype E] [Fintype I] [DecidableEq E] in
lemma relabel_point (a : Perm E) (x : I ↪ E) (i : I) :
    relabel I a x i = a (x i) := rfl

end
end DFA.DiameterProof

/-! A short common distribution for all the small quotient actions.
We reuse the finite almost-invariant walk from the word construction. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset Sampling NormalWords
variable {G : Type} [Group G] [Fintype G] {S : Set G} {R : ℕ}

theorem subalphabet (S : Set G) (h : Fintype.card G ≤ 2^R) :
    ∃ T : Finset G, (T : Set G) ⊆ S ∧ T.card ≤ R ∧
      Subgroup.closure (T : Set G) = Subgroup.closure S := by
  have go (j : ℕ) :
      ∃ T : Finset G, (T : Set G) ⊆ S ∧ T.card ≤ j ∧
        (Subgroup.closure (T : Set G) = Subgroup.closure S ∨
          2^j ≤ Nat.card (Subgroup.closure (T : Set G))) := by
    induction j with
    | zero => exact ⟨∅,by simp,le_rfl,.inr (by rw [pow_zero]; exact Nat.card_pos)⟩
    | succ j ih =>
      obtain ⟨T,sub,size,hT⟩ := ih
      by_cases done : Subgroup.closure (T : Set G) = Subgroup.closure S
      · exact ⟨T,sub,Nat.le_succ_of_le size,.inl done⟩
      have miss : ¬ S ⊆ Subgroup.closure (T : Set G) := fun h' =>
        done ((Subgroup.closure_mono sub).antisymm ((Subgroup.closure_le _).mpr h'))
      obtain ⟨x,hx,hxt⟩ := Set.not_subset.mp miss
      refine ⟨insert x T,?_,(card_insert_le _ _).trans (Nat.succ_le_succ size),.inr ?_⟩
      · simpa using Set.insert_subset hx sub
      rw [pow_succ']
      apply (Nat.mul_le_mul_left _ (hT.resolve_left done)).trans
      exact Socle.twice (Subgroup.closure_mono (by
        intro z hz; exact mem_insert_of_mem hz))
        (fun le => hxt (le (Subgroup.subset_closure (mem_insert_self _ _))))
  obtain ⟨T,sub,size,done⟩ := go R
  refine ⟨T,sub,size,?_⟩
  by_contra no
  have big := Socle.twice (Subgroup.closure_mono sub)
    (fun le => no ((Subgroup.closure_mono sub).antisymm le))
  have lim := Nat.card_le_card_of_injective _ (Subgroup.closure S).subtype_injective
  rw [Nat.card_eq_fintype_card (α:=G)] at lim
  have := done.resolve_left no
  have := Nat.two_pow_pos R
  omega

/-- The distribution is chosen once for a whole set of observables. -/
def Walk (S : Set G) (R : ℕ) (M : Law G) : Prop :=
  (∀ g, M.ok g → Sampling.Cost S (NormalWords.budget R R) g) ∧
    ∃ T : Set G, Subgroup.closure T = Subgroup.closure S ∧
      ∀ g ∈ T, Sampling.Moves true M (rate R) 7 g

theorem short_walk (S : Set G) (h : Fintype.card G ≤ 2^R) :
    ∃ M : Law G, Walk S R M := by
  obtain ⟨T,sub,size,gen⟩ := subalphabet S h
  let a : T → G := Subtype.val
  refine ⟨(sample T R).map (val a),?_,(T : Set G),gen,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    refine ⟨w.map a,rfl,?_,?_⟩
    · rw [List.length_map]
      apply (sample_length hw).trans
      unfold NormalWords.budget
      rw [Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ size))
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact .inl (sub i.property)
  intro x hx f lo hi
  exact letter_shift a R h f lo hi ⟨x,hx⟩

end
end DFA.DiameterProof

/-! Pointwise estimates on a finite transitive action from the common
word distribution. The parameter u gives relative error at most 1/u. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Finset Equiv NormalWords Sampling
variable {G Y : Type} [Group G] [Fintype Y]
  {S : Set G} {M : Law G} {R u : ℕ}

def mass (M : Law G) (P : G → Prop) := M.avg fun g => bit (P g)

def mixing (M : Law G) (φ : G →* Perm Y) (u : ℕ) : Prop :=
  ∀ x y : Y, let p := mass M (fun g => φ g x = y)
             (u:ℚ)-1 ≤ (u:ℚ)*Fintype.card Y*p ∧
             (u:ℚ)*Fintype.card Y*p ≤ (u:ℚ)+1

def reachesAll (S : Set G) (φ : G →* Perm Y) : Prop :=
  ∀ x y, ∃ g ∈ Subgroup.closure S, φ g x = y

omit [Group G] in
lemma mass_sum (M : Law G) (f : G → Y) :
    (∑ y : Y, mass M (fun g => f g = y)) = 1 := by
  unfold mass
  rw [← M.sum]
  simp [bit,Law.fixed]

lemma Walk.difference (h : Walk S R M) {φ : G →* Perm Y}
    (tr : reachesAll S φ) (x y z : Y) :
    (rate R:ℚ)*(mass M (fun g => φ g x = y) - mass M (fun g => φ g x = z))
      ≤ 7*Fintype.card Y := by
  obtain ⟨_,T,eq,step⟩ := h
  obtain ⟨a,ha,e⟩ := tr y z
  have ok : Respects (fun b => φ b y) := by
    intro b c d same
    simp only [map_mul,Perm.mul_apply]
    exact congrArg (φ b) same
  obtain ⟨b,⟨w,rfl,len,hw⟩,v⟩ := short_path (S:=T) ok (eq.ge ha)
  have move := word_moves step w hw (fun g => bit (φ g x = z))
    (fun _ => bit_nonneg _) (fun _ => bit_le _)
  have same (g : G) : φ (w.prod*g) x = z ↔ φ g x = y := by
    rw [map_mul,Perm.mul_apply,← e,← v,Equiv.apply_eq_iff_eq]
  change (rate R:ℚ)*(M.avg (fun g => bit (φ (w.prod*g) x = z)) -
    mass M (fun g => φ g x = z)) ≤ _ at move
  simp_rw [same] at move
  exact move.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast len) (by norm_num))

lemma Walk.mixes (h : Walk S R M) {φ : G →* Perm Y}
    (tr : reachesAll S φ) (pu : 1≤u) (big : u*Fintype.card Y ≤ R) :
    mixing M φ u := by
  intro x y
  let N := Fintype.card Y
  let p (z : Y) := mass M (fun g => φ g x = z)
  have sum : ∑ z : Y, p z = 1 := mass_sum _ _
  have r : (0:ℚ)<rate R := by unfold rate; positivity
  have e : (u:ℚ)*(N:ℚ)*(7*N) ≤ rate R := by
    have hn : N ≤ u*N := Nat.le_mul_of_pos_left N pu
    have w := Nat.mul_le_mul big (hn.trans big)
    change u*N*N ≤ R*R at w
    exact_mod_cast (show u*N*(7*N) ≤ rate R by unfold rate; nlinarith)
  have one (a b : Y) : (rate R:ℚ)*((u:ℚ)*(N:ℚ)*(p a - p b)) ≤ rate R := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (h.difference tr x a b) (by positivity)).trans e
  have diff (a b : Y) : (u:ℚ)*(N:ℚ)*(p a - p b) ≤ 1 :=
    le_of_mul_le_mul_left (by rw [mul_one]; exact one a b) r
  have pn : (0:ℚ) < N := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨x⟩ : 0 < N)
  have s := sum_le_sum (s:=univ) (fun z _ => diff z y)
  have t := sum_le_sum (s:=univ) (fun z _ => diff y z)
  rw [←mul_sum,sum_sub_distrib,sum,sum_const,card_univ,nsmul_eq_mul,sum_const,
    card_univ,nsmul_eq_mul] at s t
  change (u:ℚ)-1 ≤ u*(N:ℚ)*p y ∧ u*(N:ℚ)*p y ≤ u+1
  change (u:ℚ)*N*(1-N*p y) ≤ N*1 at s
  change (u:ℚ)*N*(N*p y-1) ≤ N*1 at t
  constructor <;> apply le_of_mul_le_mul_left _ pn <;> linarith only [s,t]

end
end DFA.DiameterProof

/-! One random short word for all prescriptions on at most k points.
The error relative to the uniform probability is at most n⁻². -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Sampling
variable {E I : Type} [Fintype E] [DecidableEq E] [Fintype I]
  {S : Set (Perm E)} {k n : ℕ} {M : Law (Perm E)}

def Rich (S : Set (Perm E)) := alternatingGroup E ≤ Subgroup.closure S

theorem Rich.tuples (h : Rich S) (room : Fintype.card I + 2 ≤ Fintype.card E) :
    reachesAll S (relabel I) := by
  intro x y
  obtain ⟨a,even,e⟩ := even_extension x y room
  exact ⟨a,h even,Function.Embedding.ext e⟩

theorem Rich.represent (h : Rich S) (x y : I ↪ E)
    (room : Fintype.card I + 2 ≤ Fintype.card E) :
    ∃ g, Sampling.Cost S (Fintype.card E ^ Fintype.card I) g ∧ ∀ i, g (x i) = y i := by
  obtain ⟨a,even,e⟩ := even_extension x y room
  obtain ⟨g,p,agree⟩ := short_tuple (MonoidHom.id (Perm E)) x (h even)
  exact ⟨g,p,fun i => (agree i).trans (e i)⟩

lemma walk_budget (hn : 2 ≤ n) (k : ℕ) :
    NormalWords.budget (n^(2+k)) (n^(2+k)) ≤ n^(6*k+31) := by
  have p : 0<n := by omega
  have low : 1 ≤ n^(2+k) := Nat.pow_pos p
  have big : n^(2+k)+1 ≤ n^(3+k) := by
    rw [show 3+k=2+k+1 by omega,pow_succ]
    apply le_trans _ (Nat.mul_le_mul_left _ hn)
    omega
  calc
    _ = 2^13 * (n^(2+k)+1)^6 := by unfold NormalWords.budget NormalWords.rate; ring
    _ ≤ n^13 * (n^(3+k))^6 := Nat.mul_le_mul (Nat.pow_le_pow_left hn _)
      (Nat.pow_le_pow_left big _)
    _ = _ := by rw [←pow_mul,←pow_add]; congr 1; omega

lemma perm_card_bound (E : Type) [Fintype E] [DecidableEq E] :
    Fintype.card (Perm E) ≤ 2^(Fintype.card E ^ 2) := by
  have h := Fintype.card_le_of_injective (fun g : Perm E => (g : E → E))
    (fun _ _ e => Perm.ext (congrFun e))
  rw [Fintype.card_fun] at h
  rw [pow_two,pow_mul]
  exact h.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

def Samples (M : Law (Perm E)) (k : ℕ) : Prop :=
  ∀ I : Type, ∀ [Fintype I], Fintype.card I ≤ k →
    mixing M (relabel I) (Fintype.card E ^ 2)

theorem tuple_samples (h : ∀ I : Type, ∀ [Fintype I], Fintype.card I ≤ k →
    reachesAll S (relabel I)) (room : 2 ≤ Fintype.card E) :
    ∃ M : Law (Perm E), (∀ g, M.ok g → Sampling.Cost S (Fintype.card E^(6*k+31)) g) ∧ Samples M k := by
  let r := Fintype.card E
  have p : 0 < r := by unfold r; omega
  have e : Fintype.card (Perm E) ≤ 2^(r^(2+k)) :=
    (perm_card_bound E).trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right p (Nat.le_add_right 2 k)))
  obtain ⟨M,b⟩ := short_walk S e
  refine ⟨M,fun g hg => (b.1 g hg).weaken (walk_budget (by omega) _),?_⟩
  intro I _ hi
  apply b.mixes (h I hi) (Nat.pow_pos p)
  rw [Fintype.card_embedding_eq,pow_add]
  exact Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans
    (Nat.pow_le_pow_right p hi))

theorem Rich.samples (h : Rich S) (room : k+2 ≤ Fintype.card E) :
    ∃ M : Law (Perm E), (∀ g, M.ok g → Sampling.Cost S (Fintype.card E^(6*k+31)) g) ∧ Samples M k :=
  tuple_samples (fun _ _ _ => h.tuples (by omega)) (by omega)

omit [DecidableEq E] in
theorem Samples.event (h : Samples M k) (x y : I ↪ E) (hi : Fintype.card I ≤ k) :
    let r := Fintype.card E
    let u := (r:ℚ)^2
    let p := mass M (fun g => ∀ i, g (x i) = y i)
    u-1 ≤ u*(r.descFactorial (Fintype.card I):ℚ)*p ∧
    u*(r.descFactorial (Fintype.card I):ℚ)*p ≤ u+1 := by
  have m := h I hi x y
  have eq (g : Perm E) : relabel I g x = y ↔ ∀ i, g (x i) = y i :=
    ⟨fun he i => DFunLike.congr_fun he i,fun h' => Function.Embedding.ext (fun i => h' i)⟩
  simpa only [eq,Fintype.card_embedding_eq,Nat.cast_pow] using m

end
end DFA.DiameterProof

/-! The estimates on one, two or three prescribed images. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Finset
variable {E : Type} {x y z a b c : E} {M : Law (Perm E)} {k : ℕ}

def two (h : x ≠ y) : Bool ↪ E where
  toFun i := if i then y else x
  inj' := by
    intro i j e
    cases i <;> cases j <;> simp_all

def three (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : Option Bool ↪ E where
  toFun i := i.elim z (two xy)
  inj' := by
    rintro (_|i) (_|j) e
    · rfl
    · cases j <;> simp [two,xz.symm,yz.symm] at e
    · cases i <;> simp [two,xz,yz] at e
    · exact congrArg some ((two xy).injective e)

variable [Fintype E]

theorem Samples.one_point (h : Samples M k) (hi : 1 ≤ k) (x a : E) :
    let n : ℚ := Fintype.card E
    n^2-1 ≤ n^2*n*mass M (fun g => g x = a) ∧
    n^2*n*mass M (fun g => g x = a) ≤ n^2+1 := by
  let v (x : E) : Unit ↪ E := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩
  have event := h.event (v x) (v a) (by simpa)
  simpa [v] using event

theorem Samples.two_points (h : Samples M k) (hi : 2 ≤ k) (xy : x ≠ y) (ab : a ≠ b) :
    let n : ℚ := Fintype.card E
    let p := mass M (fun g => g x=a ∧ g y=b)
    n^2-1 ≤ n^2*((n-1)*n)*p ∧ n^2*((n-1)*n)*p ≤ n^2+1 := by
  have event := h.event (two xy) (two ab) (by simpa)
  have eq (g : Perm E) : (∀ i, g (two xy i) = two ab i) ↔ g x=a ∧ g y=b :=
    ⟨fun t => ⟨t false,t true⟩,by rintro ⟨u,v⟩ (_|_) <;> assumption⟩
  have pos : 1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨x⟩
  simpa only [eq,Fintype.card_bool,Nat.descFactorial_succ,Nat.descFactorial_zero,
    Nat.sub_zero,mul_one,Nat.cast_mul,Nat.cast_sub pos,Nat.cast_one] using event

theorem Samples.three_points (h : Samples M k) (hi : 3 ≤ k)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    let n : ℚ := Fintype.card E
    let p := mass M (fun g => g x=a ∧ g y=b ∧ g z=c)
    n^2-1 ≤ n^2*((n-2)*((n-1)*n))*p ∧ n^2*((n-2)*((n-1)*n))*p ≤ n^2+1 := by
  have event := h.event (three xy xz yz) (three ab ac bc) (by simpa)
  have eq (g : Perm E) : (∀ i, g (three xy xz yz i) = three ab ac bc i) ↔
      g x=a ∧ g y=b ∧ g z=c :=
    ⟨fun t => ⟨t (some false),t (some true),t none⟩,by
      rintro ⟨u,v,w⟩ (_|(_|_)) <;> assumption⟩
  have pos : 2 ≤ Fintype.card E := Fintype.one_lt_card_iff.mpr ⟨x,y,xy⟩
  simpa only [eq,Fintype.card_option,Fintype.card_bool,Nat.descFactorial_succ,
    Nat.descFactorial_zero,Nat.sub_zero,mul_one,Nat.cast_mul,Nat.cast_sub pos,
    Nat.cast_sub (show 1 ≤ Fintype.card E by omega),Nat.cast_one,Nat.cast_ofNat] using event

end
end DFA.DiameterProof
