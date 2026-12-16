import DFA.Tests
import Mathlib.Data.Fintype.Sum
import DFA.Circuits
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Common positive samples and short dictionaries
-/

/-! The alphabet is a disjoint union. The left summand keeps all
original positions even if they have equal values. -/
namespace DFA.Sampling
noncomputable section
open Classical Finset NormalWords
variable {I X J : Type} {G : I → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [Fintype I] [Fintype X] [Fintype J] [Nonempty J] {m d R q c : ℕ}

abbrev Alphabet (X J : Type) [Fintype J] (m q R : ℕ) := X ⊕ Fin (listSize J m (q+R))

def dictPrice (x c d m R : ℕ) := c*walkPrice x d m R + 1

def Includes (a : ∀ i, X → G i) (S : ∀ i, Set (G i)) {Y : Type} (D : Y → List X) :=
  ∀ i, S i ⊆ Set.range (val (a i) ∘ D)

omit [∀ i, Group (G i)] in
lemma targets_bound (count : Fintype.card I ≤ 2^q) (hc : ∀ i, Fintype.card (G i)≤2^R)
    (S : ∀ i, Set (G i)) : Fintype.card (Σ i, S i) ≤ 2^(q+R) := by
  rw [Fintype.card_sigma,pow_add]
  calc
    _ ≤ ∑ _i : I, 2^R := sum_le_sum (fun i _ =>
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (hc i))
    _ ≤ _ := by
      rw [sum_const,card_univ,smul_eq_mul]
      exact Nat.mul_le_mul_right _ count

theorem dictionary (a : ∀ i, X → G i) (S : ∀ i, Set (G i)) (p : J → ℕ)
    (count : Fintype.card I ≤ 2^q) (hc : ∀ i, Fintype.card (G i)≤2^R)
    (diam : ∀ i, Diameter (Set.range (a i)) d)
    (pos : 0 < m) (rangeP : ∀ j, 0 < p j ∧ p j≤c)
    (many : ∀ i, ∀ z ∈ S i, powers p m z) :
    ∃ D : Alphabet X J m q R → List X, (∀ x, D (.inl x)=[x]) ∧
      (∀ j, (D j).length ≤ dictPrice (Fintype.card X) c d m R) ∧ Includes a S D := by
  let B := (fun t : Σ i, S i => G t.1)
  obtain ⟨W,len,_,hit⟩ := power_list (G:=B) (fun t => a t.1) (fun t => t.2.val) p
    (targets_bound count hc S) (fun t => hc t.1) (fun t => diam t.1) pos rangeP
    (fun t => many _ _ t.2.property) []
  refine ⟨Sum.elim (fun x => [x]) W,fun _ => rfl,?_,?_⟩
  · rintro (x|j)
    · exact Nat.le_add_left _ _
    · have l := len j
      rw [List.length_nil,zero_add] at l
      exact l.trans (Nat.le_succ _)
  · intro i z hz
    obtain ⟨j,hj⟩ := hit ⟨i,z,hz⟩
    exact ⟨.inr j,hj⟩

end
end DFA.Sampling

/-! A covering list of actual trial words. The same list is used
for every marking and every group in the input family. -/
namespace DFA.Inverting
noncomputable section
open Classical Finset NormalWords Sampling
variable {I X Y J : Type} {G : I → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [Fintype I] [Fintype Y] [Fintype J] [Nonempty J] {m d R q c b : ℕ}

def trialPrice (y c d m R : ℕ) := c*(y+walkPrice y d m R)

theorem trial_words (a : ∀ i, Y → G i) (p : J → ℕ)
    (count : Fintype.card I ≤ 2^q) (hc : ∀ i, Fintype.card (G i)≤2^R)
    (diam : ∀ i, Diameter (Set.range (a i)) d)
    (pos : 0 < m) (rangeP : ∀ j, 0 < p j ∧ p j≤c)
    (many : ∀ i, powers p m (1 : G i)) :
    ∃ W : Fin (listSize J m q) → List Y,
      (∀ j, (W j).length ≤ trialPrice (Fintype.card Y) c d m R) ∧
      (∀ j y, y∈W j) ∧ ∀ i, ∃ j, val (a i) (W j)=1 := by
  obtain ⟨W,len,full,hit⟩ := power_list a (fun _ => 1) p count hc diam pos rangeP many univ.toList
  refine ⟨W,?_,fun j y => full j y (mem_toList.mpr (mem_univ _)),hit⟩
  simpa only [length_toList,card_univ,trialPrice] using len

omit [Fintype Y] in
lemma expanded_price (D : Y → List X) (bd : ∀ y, (D y).length ≤ b) (w : List Y) :
    (w.flatMap D).length ≤ w.length*b := by
  induction w with
  | nil => simp
  | cons y w ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (bd y)

def inversePrice (C : Recipe Y) (n y c d m R l b : ℕ) :=
  multiplier C n ^ Nat.clog 2 l * (trialPrice y c d m R * b + b)

/-- The sole recipe assumption is a common signed mixed identity
in the enlarged alphabet. The trial coverage is proved here. -/
theorem sampled_inverses [Nonempty X] (a : ∀ i, X → G i) (D : Y → List X)
    (ι : X → Y) (orig : ∀ x, D (ι x)=[x]) (bd : ∀ j, (D j).length≤b)
    (p : J → ℕ) (count : Fintype.card I ≤ 2^q) (hc : ∀ i, Fintype.card (G i)≤2^R)
    (diam : ∀ i, Diameter (Set.range (val (a i) ∘ D)) d)
    (pos : 0 < m) (rangeP : ∀ j, 0 < p j ∧ p j≤c)
    (many : ∀ i, powers p m (1 : G i))
    (C : Recipe Y) (n : ℕ) (valid : ∀ i, Valid (val (a i) ∘ D) C n) :
    ∃ l ≤ inversePrice C n (Fintype.card Y) c d m R (listSize J m q) b,
      ∃ P : Tuple X, Fixed P l ∧ ∀ i, Correct (a i) P := by
  obtain ⟨W,len,full,hit⟩ := trial_words (fun i => val (a i) ∘ D) p count hc diam pos rangeP many
  let cost := trialPrice (Fintype.card Y) c d m R * b + b
  have h (j) : ((W j).flatMap D).length ≤ cost :=
    ((expanded_price D bd _).trans (Nat.mul_le_mul_right _ (len j))).trans (Nat.le_add_right _ b)
  obtain ⟨l,bl,P,fixed,ok⟩ := original_inverses D ι orig cost C n W
    (fun j => (bd j).trans (Nat.le_add_left _ _)) full h
  rw [Fintype.card_fin] at bl
  refine ⟨l,bl,P,fixed,?_⟩
  intro i
  obtain ⟨j,e⟩ := hit i
  exact ok (G i) (a i) (valid i) ⟨j,(flatten_value _ _ _).trans e⟩

end
end DFA.Inverting

/-! Discharge the coverage hypotheses once for each family.
The same powers are used for the dictionary, the inverse trials and
leaves that detect a nonidentity error. -/
namespace DFA.Selector
noncomputable section
open Classical Sampling NormalWords Inverting Rows
variable {I X Y J F : Type} {G : I → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {U : ∀ i, Set (G i)} {p : J → ℕ} {m R c d q r : ℕ}

structure Sampler (U : ∀ i, Set (G i)) (p : J → ℕ) (R d m c : ℕ) : Prop where
  size : ∀ i, Fintype.card (G i)≤2^R
  pos : 0 < m
  bound : ∀ j, 0 < p j ∧ p j≤c
  hit : ∀ i, powers p m (1 : G i)
  marked : ∀ i, ∀ z ∈ U i, powers p m z
  diam : ∀ i, Diameter (U i) d
  spread : ∀ i, ∀ g : G i, g≠1 → Diameter (cone (U i) 5 g) d

def Enough (U : ∀ i, Set (G i)) (a : X → ∀ i, G i) :=
  ∀ i, U i ⊆ Set.range (atInput a i)

def mark (a : ∀ i, X → G i) (D : Y → List X) (y : Y) (i : I) := val (a i) (D y)

lemma Sampler.effective (env : Sampler U p R d m c) {a : X → ∀ i, G i} (has : Enough U a) :
    Effective a d := by
  intro i g ne z
  apply Cost.mono (env.spread i g ne z)
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨t,ht.mono (has i),rfl⟩

theorem Sampler.setup [Group F] [Fintype I] (env : Sampler U p R d m c)
    (count : Fintype.card I≤2^q) {a : X → ∀ i, G i} (has : Enough U a)
    {S : Set F} (cl : ClosedTargets S) (fix : ∀ z∈S, ∀ j, z^(p j)=z) :
    Setting a p S q R d m c :=
  ⟨count,env.size,env.effective has,env.pos,fun j => (env.bound j).2,env.hit,fix,cl⟩

variable [Fintype I] [Fintype J] [Nonempty J]

theorem Sampler.enlarge [Fintype X] (env : Sampler U p R d m c)
    (count : Fintype.card I≤2^q) (a : ∀ i, X → G i)
    (diam : ∀ i, Diameter (Set.range (a i)) r) :
    ∃ D : Alphabet X J m q R → List X, (∀ x, D (.inl x)=[x]) ∧
      (∀ j, (D j).length ≤ dictPrice (Fintype.card X) c r m R) ∧ Enough U (mark a D) :=
  dictionary a U p count env.size diam env.pos env.bound env.marked

theorem Sampler.invert [Nonempty X] [Fintype Y] (env : Sampler U p R d m c)
    (count : Fintype.card I≤2^q) (a : ∀ i, X → G i) (D : Y → List X)
    (ι : X → Y) (orig : ∀ x, D (ι x)=[x]) {b : ℕ} (bd : ∀ j, (D j).length≤b)
    (has : Enough U (mark a D)) (C : Recipe Y) (n : ℕ)
    (valid : ∀ i, Valid (val (a i) ∘ D) C n) :
    ∃ l ≤ inversePrice C n (Fintype.card Y) c d m R (listSize J m q) b,
      ∃ P : Tuple X, Fixed P l ∧ ∀ i, Correct (a i) P :=
  sampled_inverses a D ι orig bd p count env.size
    (fun i g => Cost.mono (env.diam i g) (has i)) env.pos env.bound env.hit C n valid

end
end DFA.Selector

/-! Consequences of the explicit conjugator estimates, including
simplicity and a commutator decomposition for every 3-cycle. -/
namespace DFA.Alt
noncomputable section
open Equiv Perm Sampling
variable {E : Type} [Fintype E] [DecidableEq E]

theorem alt_simple (size : 8 ≤ Fintype.card E) : IsSimpleGroup (alternatingGroup E) := by
  letI := alternatingGroup.nontrivial_of_three_le_card (α:=E) (by omega)
  constructor
  intro H hn
  by_cases eq : H=⊥
  · exact Or.inl eq
  rw [H.eq_bot_iff_forall] at eq
  push_neg at eq
  obtain ⟨f,hf,ne⟩ := eq
  right
  have gen := Diameter.generates (alt_class size f ne)
  apply top_unique
  rw [← gen]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨g,rfl⟩
  exact hn.conj_mem f hf g

theorem alt_nonab (size : 4 ≤ Fintype.card E) : Nonabelian (alternatingGroup E) := by
  letI := alternatingGroup.nontrivial_of_three_le_card (α:=E) (by omega)
  obtain ⟨f,hf⟩ := exists_ne (1 : alternatingGroup E)
  obtain ⟨t,ht,nc⟩ := noncentral (f:=f.val) (fun e => hf (Subtype.ext e)) size
  exact ⟨f,⟨t,ht.mem_alternatingGroup⟩,fun comm => nc (congrArg Subtype.val comm.eq)⟩

lemma cycle_conj {x : alternatingGroup E} (hx : x ∈ cycles E) (g : alternatingGroup E) :
    MulAut.conj g x ∈ cycles E := by
  change (g.val*x.val*g.val⁻¹).IsThreeCycle
  rw [← card_support_eq_three_iff,card_support_conj]
  exact (show x.val.IsThreeCycle from hx).card_support

theorem cycles_closed (size : 5 ≤ Fintype.card E) : Rows.ClosedTargets (cycles E) := by
  intro f hf
  have ht : f.val.IsThreeCycle := hf
  have hc := ht.card_support
  have ne : f.val ≠ 1 := fun e => by rw [e,support_one,Finset.card_empty] at hc; omega
  obtain ⟨t,ht',tw⟩ := last_twist ne (by omega)
  let r : alternatingGroup E := ⟨t,ht'.mem_alternatingGroup⟩
  let q := bracket f⁻¹ r⁻¹
  have hq : q ∈ cycles E := by
    have e : q = twist f r := by simp only [q,bracket,twist,mul_inv_rev,inv_inv,mul_assoc]
    rw [e]
    exact tw
  obtain ⟨g,_,hg⟩ := reach_cycle size hq hf
  have fr : f⁻¹ ∈ cycles E := ht.inv
  have rr : r⁻¹ ∈ cycles E := ht'.inv
  refine ⟨_,cycle_conj fr g,_,cycle_conj rr g,?_⟩
  change bracket ((MulAut.conj g).toMonoidHom f⁻¹) ((MulAut.conj g).toMonoidHom r⁻¹) = _
  rw [← bracket_map]
  exact hg

end
end DFA.Alt

/-! Use only exponents 1 modulo 6. This needs up to five extra
fixed points, and needs no choice of orientation of a triple. -/
namespace DFA.Selector
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {t k : ℕ}

def exponent (t : ℕ) := 6*t+1

lemma fixed {G : Type} [Group G] {g : G} (h : g^3=1) (t : ℕ) : g^exponent t=g := by
  rw [exponent,show 6*t=3*(2*t) by omega,pow_succ,pow_mul,h,one_pow,one_mul]

def long (E : Type) [Fintype E] [DecidableEq E] (t : ℕ) :=
  univ.filter (fun g : Perm E => g.cycleType={exponent t})

lemma long_properties {g : Perm E} (h : g∈long E t) : sign g=1 ∧ g^exponent t=1 := by
  have c := (mem_filter.mp h).2
  constructor
  · rw [sign_of_cycleType,c,Multiset.sum_singleton,Multiset.card_singleton,
      show exponent t+1=2*(3*t+1) by unfold exponent; omega,pow_mul]
    norm_num
  · have o : orderOf g=exponent t := by rw [← lcm_cycleType,c]; simp
    exact o ▸ pow_orderOf_eq_one g

lemma long_size (E : Type) [Fintype E] [DecidableEq E] (t : ℕ)
    (two : 2 ≤ exponent t) (fit : exponent t ≤ Fintype.card E) :
    (long E t).card * ((Fintype.card E-exponent t).factorial*exponent t) =
      (Fintype.card E).factorial := by
  simpa [long,fit,two] using card_of_cycleType_mul_eq E {exponent t}

lemma factorial_skip {a b : ℕ} (diff : b≤a+3) (lo : a≤b) (cap : b≤k) (pos : 1≤k) :
    b.factorial ≤ a.factorial*k^3 := by
  have e : a+(b-a)=b := Nat.add_sub_of_le lo
  have c := Nat.ascFactorial_le_pow_add a (b-a)
  rw [e] at c
  have r := Nat.factorial_mul_ascFactorial a (b-a)
  rw [e] at r
  rw [← r]
  exact Nat.mul_le_mul_left _ (c.trans ((Nat.pow_le_pow_left cap _).trans
    (Nat.pow_le_pow_right pos (by omega))))

omit [DecidableEq E] in
lemma count_cover {B : Type} [Fintype B] [DecidableEq B]
    (lo : 7≤Fintype.card B) (small : Fintype.card B ≤ Fintype.card E)
    (diff : Fintype.card E ≤ Fintype.card B+3) (cap : Fintype.card E≤k) :
    ∃ j : Fin (k+1), (Fintype.card E).factorial ≤ (long B j.val).card * (120*k^4) := by
  let t := (Fintype.card B-1)/6
  have two : 2 ≤ exponent t := by unfold exponent t; omega
  have fit : exponent t ≤ Fintype.card B := by unfold exponent t; omega
  have gap : Fintype.card B-exponent t ≤ 5 := by unfold exponent t; omega
  refine ⟨⟨t,by unfold t; omega⟩,?_⟩
  have fac : (Fintype.card B-exponent t).factorial ≤ 120 :=
    (Nat.factorial_le gap).trans (by decide)
  have l := Nat.mul_le_mul fac (fit.trans (small.trans cap))
  apply (factorial_skip diff small cap (by omega)).trans
  rw [← long_size B t two fit,mul_assoc]
  apply Nat.mul_le_mul_left
  exact (Nat.mul_le_mul_right _ l).trans_eq (by rw [pow_succ' k 3,mul_assoc])

end
end DFA.Selector

/-! A common counting lemma for positive dictionaries, error tests
and initial inverse tuples. It applies both to a specified triple
and to the identity. -/
namespace DFA.Selector
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {t k : ℕ}

def rest (x : alternatingGroup E) := x.val.supportᶜ

lemma commutes_rest (x : alternatingGroup E) (a : Perm (rest x)) :
    Commute (ofSubtype a) x.val := by
  apply Perm.Disjoint.commute
  rw [disjoint_iff_disjoint_support,support_ofSubtype]
  apply Finset.disjoint_left.mpr
  intro y hy
  obtain ⟨z,_,rfl⟩ := mem_map.mp hy
  exact mem_compl.mp z.property

def implant (x : alternatingGroup E) (t : ℕ) (a : long (rest x) t) : alternatingGroup E :=
  ⟨ofSubtype a.val * x.val,mem_alternatingGroup.mpr (by
    rw [map_mul,mem_alternatingGroup.mp x.property,mul_one]
    apply (sign_ofSubtype a.val).trans
    convert (long_properties a.property).1 using 3)⟩

lemma inject (x : alternatingGroup E) (t : ℕ) : Function.Injective (implant x t) := by
  intro a b h
  apply Subtype.ext
  apply ofSubtype_injective
  exact mul_right_cancel (b:=x.val) (congrArg Subtype.val h)

lemma prescribed (x : alternatingGroup E) (hx : x^3=1) (t : ℕ) (a : long (rest x) t) :
    (implant x t a)^exponent t=x := by
  apply Subtype.ext
  rw [Subgroup.coe_pow]
  change (ofSubtype a.val*x.val)^exponent t=x.val
  rw [(commutes_rest x a.val).mul_pow,← map_pow,(long_properties a.property).2,
    map_one,one_mul,← Subgroup.coe_pow,fixed hx]

lemma ample {D H : Type} [Fintype D] [Fintype H] {m : ℕ} {P : H → Prop}
    (size : Fintype.card H ≤ Fintype.card D * m)
    (f : D → H) (hit : ∀ a, P (f a)) (inj : Function.Injective f) : Frequent m P := by
  unfold Frequent
  apply size.trans
  apply Nat.mul_le_mul_right
  rw [← card_univ]
  exact card_le_card_of_injOn f (fun a _ => mem_filter.mpr ⟨mem_univ _,hit a⟩) inj.injOn

theorem cycle_hit (size : 10 ≤ Fintype.card E) (cap : Fintype.card E≤k)
    (x : alternatingGroup E) (small : x.val.support.card ≤ 3) (hx : x^3=1) :
    ∃ j : Fin (k+1), Frequent (120*k^4) (fun g : alternatingGroup E => g^exponent j.val=x) := by
  have h : Fintype.card (rest x)=Fintype.card E-x.val.support.card := by
    rw [Fintype.card_coe,rest,card_compl]
  obtain ⟨j,l⟩ := count_cover (B:=rest x) (by omega) (by omega) (by omega) cap
  refine ⟨j,?_⟩
  have n : Fintype.card (alternatingGroup E) ≤ Fintype.card (Perm E) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [Fintype.card_perm] at n
  rw [← Fintype.card_coe] at l
  exact ample (n.trans l) (implant x j.val) (prescribed x hx _) (inject x j.val)

theorem triple_hit (size : 10 ≤ Fintype.card E) (cap : Fintype.card E≤k)
    (x : alternatingGroup E) (hx : x∈Alt.cycles E) :
    ∃ j : Fin (k+1), Frequent (120*k^4) (fun g : alternatingGroup E => g^exponent j.val=x) := by
  have cx : x.val.IsThreeCycle := hx
  apply cycle_hit size cap x cx.card_support.le
  apply Subtype.ext
  rw [Subgroup.coe_pow,← cx.orderOf,pow_orderOf_eq_one]
  rfl

theorem identity_hit (size : 10 ≤ Fintype.card E) (cap : Fintype.card E≤k) :
    ∃ j : Fin (k+1), Frequent (120*k^4) (fun g : alternatingGroup E => g^exponent j.val=1) :=
  cycle_hit size cap 1 (by simp) (by simp)

end
end DFA.Selector
