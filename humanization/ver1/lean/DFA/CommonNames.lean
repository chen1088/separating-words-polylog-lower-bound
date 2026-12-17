import DFA.Isolation

/-!
# Selecting names equivariantly and applying a mixed recipe
-/

/-! Return any element of the model once its candidate is faithful.
The model for natural groups need only have five points. -/
namespace DFA.Selector
noncomputable section
open Classical Equiv Sampling Inverting NormalWords Rows Alt Ranking
variable {I X J F : Type} [Group F] {G : I → Type} [∀ i, Group (G i)]
  {T : F → ∀ i, G i} {B : Set (∀ i, G i)} {S : Set F} {P : I → Prop} {h e q d m k D : ℕ}

def gateHom (T : F → ∀ i, G i) (P : I → Prop) : F →* (∀ i, G i) :=
  MonoidHom.mk' (wire T P) (by
    intro x y
    funext i
    by_cases ok : faithful T i ∧ P i
    · obtain ⟨π,hπ,_⟩ := ok.1
      simp only [wire,granted,Pi.mul_apply,if_pos ok,hπ,map_mul]
    simp only [wire,granted,Pi.mul_apply,if_neg ok,one_mul])

lemma Gives.all (given : Gives B S T d P) (gen : Diameter S m) (z : F) :
    Cost B (m*d) (wire T P z) := by
  have l := Cost.project (gen z) (gateHom T P)
  exact l.bind (by rintro _ ⟨x,hx,rfl⟩; exact given _ hx)

theorem Gives.word {a : X → ∀ i, G i} (given : Gives (Set.range a) S T d P)
    (gen : Diameter S m) (z : F) :
    ∃ w : Signed X, w.length≤m*d ∧ ∀ i,
      val (signs (atInput a i)) w=if faithful T i ∧ P i then T z i else 1 := by
  obtain ⟨w,l,v⟩ := spell (given.all gen z)
  refine ⟨w,l,?_⟩
  intro i
  rw [← evaluate_signs,v]
  by_cases ok : faithful T i ∧ P i <;> simp only [wire,granted,ok,↓reduceIte]

variable [Fintype X] [Fintype I]

abbrev five := A 5

theorem natural_gate {n : I → ℕ} (a : X → ∀ i, A (n i)) (T : five → ∀ i, A (n i))
    (count : Fintype.card I ≤ 2^q) (base : 10≤k) (lo : ∀ i, 10≤n i) (hi : ∀ i, n i≤k)
    (has : Enough (fun i => cycles (Fin (n i))) a)
    (names : ∀ f, Cost (Set.range a) h (T f)) (depth : Depth (Atom (Set.range a) e) D P)
    (z : five) :
    ∃ w : Signed X, w.length ≤ 5*(4^D*bitPrice (Fintype.card X) (Fintype.card five)
        (k+1) 1 e h q (k*k) (k*4) (120*k^4) (6*k+1)) ∧ ∀ i,
      val (signs (atInput a i)) w=if faithful T i ∧ P i then T z i else 1 := by
  have data := natural_sampler k base lo hi
  have setting := data.setup count has (cycles_closed (by simp : 5≤Fintype.card (Fin 5)))
    (triple_fixed k)
  have free (x : X) : Cost (Set.range a) 1 (a x) := Cost.letter ⟨x,rfl⟩
  have l := Gives.word (circuit setting free names depth) cycle_diameter z
  simpa only [Fintype.card_fin] using l

end
end DFA.Selector

/-! A bounded candidate passes precisely when the proposed images
give an isomorphism. The dictionary supplies surjectivity. -/
namespace DFA.Selector
noncomputable section
open Classical Sampling Inverting NormalWords
variable {I X F : Type} [Group F] {G : I → Type} [∀ i, Group (G i)]
  {T : F → ∀ i, G i} {a : X → ∀ i, G i} {B : Set (∀ i, G i)}
  {e h L : ℕ} {i : I}

def Pass (T : F → ∀ i, G i) (i : I) := ∃ π : F ≃* G i, ∀ z, T z i=π z

lemma Pass.faith (ok : Pass T i) : faithful T i := by
  obtain ⟨π,hπ⟩ := ok
  exact ⟨π.toMonoidHom,hπ,π.injective⟩

lemma pass_iff [IsSimpleGroup F] [∀ i, Nontrivial (G i)] (has : Enough (fun _ => Set.univ) a) :
    Pass T i ↔ clean (table T 1) i ∧ ∀ x, ∃ z, a x i=T z i := by
  constructor
  · rintro ⟨π,e⟩
    refine ⟨table_clean.mpr ⟨rfl,π.toMonoidHom,e⟩,?_⟩
    intro x
    obtain ⟨f,hf⟩ := π.surjective (a x i)
    exact ⟨f,(e f).trans hf |>.symm⟩
  · rintro ⟨ok,all⟩
    obtain ⟨_,π,e⟩ := table_clean.mp ok
    have onto : Function.Surjective π := by
      intro g
      obtain ⟨x,hx⟩ := has i (Set.mem_univ g)
      obtain ⟨f,hf⟩ := all x
      exact ⟨f,(e f).symm.trans (hf.symm.trans hx)⟩
    exact ⟨MulEquiv.ofBijective π ⟨simple_injective π onto,onto⟩,e⟩

lemma atom_eq {x y : ∀ i, G i} {u v : ℕ} (hx : Cost B u x) (hy : Cost B v y) (l : u+v≤e) :
    Depth (Atom B e) 0 (fun i => x i=y i) := by
  refine .atom ⟨x*y⁻¹,(hx.mul hy.inv).weaken l,?_⟩
  funext i
  simp only [Pi.mul_apply,Pi.inv_apply,mul_inv_eq_one]

def checkDepth (L : ℕ) := 2*L+3
def checkCost (h : ℕ) := 3*h+1

theorem pass_depth [IsSimpleGroup F] [Fintype F] [Fintype X] [∀ i, Nontrivial (G i)]
    (has : Enough (fun _ => Set.univ) a)
    (sx : Fintype.card X≤2^L) (sf : Fintype.card F≤2^L)
    (names : ∀ z, Cost (Set.range a) h (T z)) :
    Depth (Atom (Set.range a) (checkCost h)) (checkDepth L) (Pass T) := by
  have amt : Fintype.card (Option (F × F)) ≤ 2^(2*L+1) := by
    rw [Fintype.card_option,Fintype.card_prod,pow_succ,two_mul,pow_add]
    have base := Nat.mul_le_mul sf sf
    have pos : 0 < 2^L*2^L := by positivity
    omega
  have tab : Depth (Atom (Set.range a) (checkCost h)) (2*L+2) (clean (table T 1)) := by
    have one (b : Option (F × F)) : Depth (Atom (Set.range a) (checkCost h)) 0
        (fun i => table T 1 b i=1) :=
      .atom ⟨_,table_price names (Cost.one _ 1) b,rfl⟩
    exact (Depth.every amt one).weaken (by omega)
  have each (x : X) (z : F) : Depth (Atom (Set.range a) (checkCost h)) 0
      (fun i => a x i=T z i) :=
    atom_eq (Cost.letter ⟨x,rfl⟩) (names z) (by unfold checkCost; omega)
  have all := Depth.every sx (fun x => Depth.some_of sf (each x))
  have l := tab.both (all.weaken (by omega))
  exact l.iff_at (fun _ => pass_iff has)

end
end DFA.Selector

/-! Simultaneous shallow selection of the first passing candidate
under an arbitrary fixed enumeration. -/
namespace DFA.Selector
noncomputable section
open Classical Finset Sampling
variable {I R : Type} [Fintype R] {input : (I → Prop) → Prop} {L d : ℕ}

theorem choose_first (small : Fintype.card R≤2^L)
    (P : R → I → Prop) (test : ∀ r, Depth input d (P r)) (cover : ∀ i, ∃ r, P r i) :
    ∃ pick : I → R, (∀ i, P (pick i) i) ∧
      ∀ r, Depth input (d+L+2) (fun i => pick i=r) := by
  let rank := Fintype.equivFin R
  let S (i : I) := univ.filter (fun r => P r i)
  have pos (i : I) : (S i).Nonempty := by
    obtain ⟨r,h⟩ := cover i
    exact ⟨r,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  choose pick hit le using fun i => exists_min_image (S i) rank (pos i)
  have yes (i) := (mem_filter.mp (hit i)).2
  refine ⟨pick,yes,?_⟩
  intro r
  let t := univ.filter (fun s => rank s<rank r)
  have avoid := Depth.all_on t ((card_le_univ t).trans small)
    (f:=fun s i => ¬ P s i) (fun s _ => (test s).neg)
  have both := ((test r).weaken (by omega)).both avoid
  apply (both.weaken (by omega)).iff_at
  intro i
  constructor
  · intro e
    refine ⟨e ▸ yes i,?_⟩
    intro s hs ps
    have l := le i s (mem_filter.mpr ⟨mem_univ _,ps⟩)
    rw [e] at l
    exact (not_le_of_gt (mem_filter.mp hs).2) l
  · rintro ⟨pr,least⟩
    apply rank.injective
    refine le_antisymm (le i _ (mem_filter.mpr ⟨mem_univ _,pr⟩)) ?_
    exact le_of_not_gt (fun lt => least _ (mem_filter.mpr ⟨mem_univ _,lt⟩) (yes i))

variable {F : R → Type} [∀ r, Group (F r)] [∀ r, Fintype (F r)] [∀ r, IsSimpleGroup (F r)]
  {G : I → Type} [∀ i, Group (G i)] [∀ i, Nontrivial (G i)]
  {X : Type} [Fintype X] {a : X → ∀ i, G i} {n : ℕ}

def nameDepth (L : ℕ) := checkDepth L + L + 2

theorem choose_model (T : ∀ r, F r → ∀ i, G i)
    (has : Enough (fun _ => Set.univ) a)
    (sx : Fintype.card X≤2^L) (sr : Fintype.card R≤2^L) (sf : ∀ r, Fintype.card (F r)≤2^L)
    (names : ∀ r z, Cost (Set.range a) n (T r z)) (cover : ∀ i, ∃ r, Pass (T r) i) :
    ∃ pick : I → R, ∃ iso : ∀ i, F (pick i) ≃* G i,
      (∀ i f, T (pick i) f i=iso i f) ∧
      ∀ r, Depth (Atom (Set.range a) (checkCost n)) (nameDepth L) (fun i => pick i=r) := by
  have test (r) := pass_depth has sx (sf r) (names r)
  obtain ⟨pick,ok,gate⟩ := choose_first sr (fun r => Pass (T r)) test cover
  unfold Pass at ok
  choose iso good using ok
  exact ⟨pick,iso,good,gate⟩

end
end DFA.Selector

/-! Multiply all branches in one fixed order. At most one is active
at each input, so the order does not matter. -/
namespace DFA.Selector
noncomputable section
open Classical Sampling Finset Inverting NormalWords
variable {I X R : Type} {G : I → Type} [∀ i, Group (G i)]
  {B : Set (∀ i, G i)} {n u v e h q t d m c j x : ℕ}

theorem unique_branch [Fintype R] (pick : I → R) (w : ∀ i, G i)
    (cost : ∀ r, Cost B n (granted (fun i => pick i=r) w)) :
    Cost B (Fintype.card R*n) w := by
  have cover (s : Finset R) : Cost B (s.card*n) (granted (fun i => pick i∈s) w) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : granted (fun i => pick i∈(∅ : Finset R)) w=1 := by
        funext i
        simp [granted]
      rw [e]
      exact Cost.one _ _
    | @insert r s hr ih =>
      have e : granted (fun i => pick i∈insert r s) w=
          granted (fun i => pick i∈s) w * granted (fun i => pick i=r) w := by
        funext i
        by_cases h : pick i=r
        · simp [granted,h,hr]
        · simp [granted,h]
      rw [e,card_insert_of_not_mem hr,Nat.succ_mul]
      exact ih.mul (cost r)
  have l := cover univ
  have e : granted (fun i => pick i∈(univ : Finset R)) w=w := by funext i; simp [granted]
  rwa [e,card_univ] at l

lemma bit_price_mono (le : u≤v) : bitPrice x u j t e h q v d m c ≤ bitPrice x v j t e h q v d m c := by
  unfold bitPrice detectorPrice treeCost leafPrice walkPrice budget
  gcongr

lemma literal_cost {a : X → ∀ i, G i} {w : Signed X} (len : w.length ≤ n)
    {z : ∀ i, G i} (ok : ∀ i, val (signs (atInput a i)) w=z i) :
    Cost (Set.range a) n z := by
  have e : val (signs a) w = z := by
    funext i
    rw [evaluate_signs,ok]
  rw [← e]
  exact (signed_cost _).weaken len

end
end DFA.Selector

/-! Gating the same candidate on a prescribed condition. Every
carrier in each product is switched by the same predicate. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling NormalWords Selector
variable {I X : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype I] [Fintype X]
  {a : X → ∀ i, G i} {q r t D : ℕ} {P : I → Prop}

def treeHeight (r q D : ℕ) := testDepth (2^r) q+D
def treeBudget (x r q D t : ℕ) :=
  limit (width r) (treeHeight r q D) (baseLength x (2^r) t (budget x r))
def switchBudget (x r q D t : ℕ) := trialSpan x r q * (2+treeBudget x r q D t)

lemma branch_switch (count : Fintype.card I≤2^q)
    (size : ∀ i, Fintype.card (G i)≤2^r) (all : Enough (fun _ => Set.univ) a)
    (pos : 1≤t) (test : Depth (Atom (Set.range a) t) D P)
    {B : X → Reserve q → ∀ i, G i}
    (use : ∀ x j, B x j∈Forest a (a x) r (treeHeight r q D))
    (w : List (Orchard X q)) (price : w.length≤trialSpan (Fintype.card X) r q) :
    Cost (Set.range a) (switchBudget (Fintype.card X) r q D t)
      (granted P (val (seeds a B) w)) := by
  have one (x : X) : Cost (Set.range a) 1 (a x) := Cost.letter ⟨x,rfl⟩
  have hit (j : Orchard X q) : Partial (Set.range a) P (fun i => ¬P i)
      (2+treeBudget (Fintype.card X) r q D t) (seeds a B j) := by
    have h := conditional_tower count (Nat.two_pow_pos _) size all
      (e:=budget (Fintype.card X) r) (m:=width r) ((one j.1).weaken pos) test
    exact (h _ (use j.1 j.2.2)).conj (one j.2.1)
  have raw := written (seeds a B) (fun j => Cost.letter (Set.mem_range_self j)) w
  rw [mul_one] at raw
  have h := Partial.bind raw (fun z hz => by obtain ⟨j,rfl⟩ := hz; exact hit j)
  exact h.complete.weaken (Nat.mul_le_mul_right _ price)

theorem branches_ready (count : Fintype.card I≤2^q)
    (size : ∀ i, Fintype.card (G i)≤2^r) (nonab : ∀ i, Nonabelian (G i))
    (all : Enough (fun _ => Set.univ) a) (target : ∀ i, G i) (D : ℕ) :
    ∃ v : Trials r q → ∀ i, G i, (∀ i, ∃ j, v j i=target i) ∧
      (∀ j, Cost (Set.range a) (switchBudget (Fintype.card X) r q D 1) (v j)) ∧
      ∀ j t, 1≤t → ∀ P, Depth (Atom (Set.range a) t) D P →
        Cost (Set.range a) (switchBudget (Fintype.card X) r q D t) (granted P (v j)) := by
  obtain ⟨B,use,W,price,yes⟩ := chosen_seeds count size nonab all target (treeHeight r q D)
  refine ⟨fun j => val (seeds a B) (W j),yes,?_,fun j t pos P h =>
    branch_switch count size all pos h use _ (price j)⟩
  intro j
  have h := branch_switch count size all (le_refl 1) (Depth.truth.weaken (Nat.zero_le D))
    use _ (price j)
  rwa [show granted (fun _ => True) (val (seeds a B) (W j))=val (seeds a B) (W j)
    by funext i; simp [granted]] at h

end
end DFA.Uniform

/-! A uniform signed word on arbitrary finite nonabelian simple
groups. No group catalogue, labels or generating pairs are required.
The logarithm of the input count, including all extra data, enters
the length polynomially before the depth-dependent factor. -/
namespace DFA.Uniform
noncomputable section
open Classical Sampling NormalWords Selector
variable {I X : Type} {G : I → Type} [∀ i, Group (G i)] {A : Set (∀ i, G i)}
  {a : X → ∀ i, G i} {q r t t' D : ℕ} {P : I → Prop} {target : ∀ i, G i}

lemma widen (h : Depth (Atom A t) D P) (le : t≤t') : Depth (Atom A t') D P := by
  induction h with
  | atom a =>
    obtain ⟨w,c,e⟩ := a
    exact .atom ⟨w,c.weaken le,e⟩
  | truth => exact .truth
  | neg _ ih => exact .neg ih
  | both _ _ ih ig => exact .both ih ig
  | later _ ih => exact .later ih

def chooseDepth (r q : ℕ) := Nat.clog 2 (listSize Unit (2^r) q)+2
def fullDepth (r q D : ℕ) := chooseDepth r q+D+1
def testBudget (x r q D t : ℕ) := switchBudget x r q (fullDepth r q D) 1+t+1
def gateCost (x r q D t : ℕ) :=
  listSize Unit (2^r) q * switchBudget x r q (fullDepth r q D) (testBudget x r q D t)

variable [∀ i, Fintype (G i)] [∀ i, IsSimpleGroup (G i)] [Fintype I] [Fintype X]

theorem universal_gate (count : Fintype.card I≤2^q)
    (size : ∀ i, Fintype.card (G i)≤2^r) (nonab : ∀ i, Nonabelian (G i))
    (all : Enough (fun _ => Set.univ) a) (cost : Cost (Set.range a) t target)
    (test : Depth (Atom (Set.range a) t) D P) :
    Cost (Set.range a) (gateCost (Fintype.card X) r q D t) (granted P target) := by
  let x := Fintype.card X
  let b := testBudget x r q D t
  let d := chooseDepth r q+D
  let k := listSize Unit (2^r) q
  obtain ⟨v,ok,price,turn⟩ := branches_ready count size nonab all target (d+1)
  have cap : Fintype.card (Trials r q)≤2^(Nat.clog 2 k) := by
    rw [Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _
  have bound : switchBudget x r q (d+1) 1+t≤b := Nat.le_succ _
  have matchD (j : Trials r q) : Depth (Atom (Set.range a) b) 0 (fun i => v j i=target i) :=
    atom_eq (price _) cost bound
  obtain ⟨pick,good,which⟩ := choose_first cap (fun j i => v j i=target i) matchD ok
  have term : Depth (Atom (Set.range a) b) d P :=
    (widen test ((Nat.le_add_left t _).trans bound)).weaken (Nat.le_add_left _ _)
  have one (j : Trials r q) : Cost (Set.range a) (switchBudget x r q (d+1) b)
      (granted (fun i => pick i=j) (granted P target)) := by
    have l : 0+Nat.clog 2 k+2≤d := by
      unfold d chooseDepth k
      omega
    have chosen := (which j).weaken l
    have h := turn j b (Nat.succ_pos _) _ (chosen.both term)
    have eq : granted (fun i => pick i=j) (granted P target) =
        granted (fun i => pick i=j ∧ P i) (v j) := by
      funext i
      by_cases f : pick i=j
      · subst j
        simp [granted,good i]
      simp [granted,f]
    rwa [eq]
  have total := unique_branch pick (granted P target) one
  rw [Fintype.card_fin] at total
  exact total

end
end DFA.Uniform

/-! From named constants to the mixed recipe used by positive
inversion. All constants use one and the same isomorphism per input. -/
namespace DFA.Selector
noncomputable section
open Classical Sampling Inverting NormalWords
variable {I M X H K : Type} [Group H] [Group K] {n k b : ℕ}

lemma transfer_mixed (π : H ≃* K) (c : ℕ → H)
    (ok : ∀ g, Mixed.evaluate g c n=1) (g : K) :
    Mixed.evaluate g (fun j => π (c j)) n=1 := by
  obtain ⟨u,rfl⟩ := π.surjective g
  have h := congrArg π (ok u)
  simpa only [Mixed.evaluate,map_list_prod,List.map_map,Function.comp_def,map_mul,map_one] using h

variable {F : M → Type} [∀ m, Group (F m)] {G : I → Type} [∀ i, Group (G i)]
  {a : X → ∀ i, G i} {f : I → M}

/-- This form allows later specializations in which only the
constants in the recipe, rather than the full model, are named. -/
theorem common_recipe (iso : ∀ i, F (f i) ≃* G i)
    (c : ∀ m, ℕ → F m) (valid : ∀ m g, Mixed.evaluate g (c m) (n+1)=1)
    (cost : ∀ j, Cost (Set.range a) b (fun i => iso i (c (f i) j))) :
    ∃ C : Recipe X, (∀ j, (C j).length ≤ b) ∧ ∀ i, Valid (atInput a i) C n := by
  choose C l good using fun j => spell (cost j)
  refine ⟨C,l,?_⟩
  intro i z
  have e : (fun j => val (signs (atInput a i)) (C j)) = fun j => iso i (c (f i) j) := by
    funext j
    rw [← evaluate_signs,good]
  rw [e]
  exact transfer_mixed (iso i) (c (f i)) (valid _) z

end
end DFA.Selector

/-! Cost reduction for common positive inverses. No cost expression
below depends on the values of the chosen recipe. -/
namespace DFA.Selector
noncomputable section
open Sampling Inverting
variable {I X Y J : Type} {G : I → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {p : J → ℕ} {U : ∀ i, Set (G i)} {m h d q c R b n : ℕ}

def mergeFactor (n h : ℕ) := (n+1)*((n+1)*h+(n+1)*h)+(n^2+2*n)+1

def expansionPrice (y n h c d m R l b : ℕ) :=
  mergeFactor n h ^ Nat.clog 2 l * (trialPrice y c d m R * b + b)

lemma factor_bound {C : Recipe Y} (price : ∀ j, (C j).length≤h) (n : ℕ) :
    multiplier C n ≤ mergeFactor n h := by
  have sum (i) : size C i ≤ (i+1)*h := by
    induction i with
    | zero => rw [size,total,zero_add,one_mul]; exact price _
    | succ i ih =>
      unfold size at *
      rw [total,Nat.succ_mul (i+1)]
      exact Nat.add_le_add ih (price _)
  unfold multiplier mergeFactor
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (sum _) (sum _))

theorem invert_named [Nonempty X] [Fintype I] [Fintype Y] [Fintype J] [Nonempty J]
    (env : Sampler U p R d m c) (count : Fintype.card I≤2^q)
    (a : ∀ i, X → G i) (D : Y → List X) (ι : X → Y) (orig : ∀ x, D (ι x)=[x])
    (bd : ∀ j, (D j).length≤b) (has : Enough U (mark a D))
    (deal : ∃ C : Recipe Y, (∀ j, (C j).length≤h) ∧ ∀ i, Valid (atInput (mark a D) i) C n) :
    ∃ l ≤ expansionPrice (Fintype.card Y) n h c d m R (listSize J m q) b,
      ∃ P : Tuple X, Fixed P l ∧ ∀ i, Correct (a i) P := by
  obtain ⟨C,cost,valid⟩ := deal
  obtain ⟨l,bl,P,fixed,good⟩ := env.invert count a D ι orig bd has C n valid
  exact ⟨l,bl.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (factor_bound cost n) _)),
    P,fixed,good⟩

lemma letters [Fintype X] [Fintype J] :
    Fintype.card (Alphabet X J m q R)=Fintype.card X + listSize J m (q+R) := by
  rw [Fintype.card_sum,Fintype.card_fin]

end
end DFA.Selector
