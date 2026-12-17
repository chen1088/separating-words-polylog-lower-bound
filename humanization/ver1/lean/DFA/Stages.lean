import DFA.Differences
import DFA.Products
import DFA.NaturalRead
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Stages of comparisons and the time needed for a quotient
-/

/-! Subnormality in a fixed ambient group. We need both images
and inverse images of the chain, including non-surjective maps. -/
namespace DFA.Descent
open Function
variable {P G : Type} [Group P] [Group G] {H U V : Subgroup P}

inductive Below (H : Subgroup P) : Subgroup P → Prop
  | same : Below H H
  | step {U V : Subgroup P} (chain : Below H U) (le : V≤U) (norm : U≤V.normalizer) : Below H V

lemma Below.le (h : Below H U) : U≤H := by
  induction h with
  | same => exact le_rfl
  | step _ sub _ ih => exact sub.trans ih

lemma Below.trans (h : Below H U) (g : Below U V) : Below H V := by
  induction g with
  | same => exact h
  | step _ sub norm ih => exact .step ih sub norm

lemma norm_image (f : P →* G) (norm : H≤U.normalizer) :
    H.map f ≤ (U.map f).normalizer := by
  rintro _ ⟨x,hx,rfl⟩
  have ok := Subgroup.mem_normalizer_iff.mp (norm hx)
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_, (ok z).mp hz,by rw [map_mul,map_mul,map_inv]⟩
  rintro ⟨z,hz,e⟩
  refine ⟨x⁻¹*z*x, (ok _).mpr ?_,?_⟩
  · simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one,mul_inv_cancel_left] using hz
  rw [map_mul,map_mul,map_inv,e]
  simp [mul_assoc]

lemma Below.map (h : Below H U) (f : P →* G) : Below (H.map f) (U.map f) := by
  induction h with
  | same => exact .same
  | step _ sub norm ih => exact .step ih (Subgroup.map_mono sub) (norm_image _ norm)

lemma norm_preimage (f : G →* P) (norm : H≤U.normalizer) :
    H.comap f ≤ (U.comap f).normalizer := by
  intro x hx
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  rw [Subgroup.mem_comap,Subgroup.mem_comap,map_mul,map_mul,map_inv]
  exact Subgroup.mem_normalizer_iff.mp (norm hx) _

lemma Below.pull (h : Below H U) (f : G →* P) : Below (H.comap f) (U.comap f) := by
  induction h with
  | same => exact .same
  | step _ sub norm ih => exact .step ih (Subgroup.comap_mono sub) (norm_preimage _ norm)

lemma Below.simple [IsSimpleGroup P] (h : Below ⊤ U) : U=⊥ ∨ U=⊤ := by
  induction h with
  | same => exact .inr rfl
  | step _ sub norm ih =>
    rcases ih with e|e
    · exact .inl (bot_unique (sub.trans e.le))
    rw [e] at norm
    exact (Subgroup.normalizer_eq_top_iff.mp (top_unique norm)).eq_bot_or_eq_top

end DFA.Descent

/-! Later subgroup images are subnormal in the old image, even
when the target homomorphism is only defined on the old subgroup. -/
namespace DFA.Descent
open Function
variable {P G S : Type} [Group P] [Group G] [Group S]
  {H U : Subgroup P} {V : Subgroup G}

lemma Below.localize (h : Below H U) : Below ⊤ (U.subgroupOf H) := by
  have p := h.pull H.subtype
  rwa [Subgroup.comap_subtype,Subgroup.subgroupOf_self] at p

lemma Below.image (h : Below H U) (f : H →* G) :
    Below f.range (f.comp (Subgroup.inclusion h.le)).range := by
  have e : (Subgroup.inclusion h.le).range=U.subgroupOf H := by
    apply Subgroup.ext
    intro y
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property
    exact fun hy => ⟨⟨y.val,hy⟩,rfl⟩
  rw [MonoidHom.range_comp,e,MonoidHom.range_eq_map]
  exact h.localize.map f

lemma Below.project {f : P →* G} (h : Below ⊤ f.range) (g : G →* S) (onto : Surjective g) :
    Below ⊤ (g.comp f).range := by
  rw [MonoidHom.range_comp]
  have t := h.map g
  rwa [Subgroup.map_top_of_surjective _ onto] at t

lemma Below.inside {f : P →* G} (h : Below ⊤ f.range) (land : ∀ x, f x∈V) :
    Below ⊤ (f.codRestrict V land).range := by
  have e : (f.codRestrict V land).range=f.range.comap V.subtype := by
    apply Subgroup.ext
    intro y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,rfl⟩
    rintro ⟨x,hx⟩
    exact ⟨x,Subtype.ext hx⟩
  rw [e]
  have t := h.pull V.subtype
  rwa [Subgroup.comap_top] at t

lemma Below.dichotomy [IsSimpleGroup G] {f : P →* G} (h : Below ⊤ f.range) :
    (∀ x, f x=1) ∨ Surjective f := by
  rcases h.simple with b|t
  · left
    intro x
    exact Subgroup.mem_bot.mp (b ▸ (show f x∈f.range from ⟨x,rfl⟩))
  exact .inr (MonoidHom.range_eq_top.mp t)

end DFA.Descent

/-! A comparison at some intermediate step acts also on every
subnormal image of the group at the start of the stage. -/
namespace DFA.Descent
open Function NormalWords
variable {P G S : Type} [Group P] [Group G] [Group S]
  {H U V : Subgroup P}

def Peels (H U : Subgroup P) (G : Type) [Group G] :=
  ∀ f : H →* G, Below ⊤ f.range → ∀ x : H, x.val∈U → f x=1

lemma of_simple [IsSimpleGroup S] (kill : Kills H U S) : Peels H U S := by
  intro f h
  rcases h.dichotomy with zero|onto
  · exact fun x _ => zero x
  exact kill.on_element f onto

lemma of_comm (kill : ∀ A : Type, ∀ [CommGroup A], Kills H U A)
    (A : Type) [CommGroup A] : Peels H U A := by
  intro f _ x hx
  exact congrArg Subtype.val
    ((kill f.range).on_element f.rangeRestrict f.rangeRestrict_surjective x hx)

lemma Peels.copy (h : Peels H U G) (e : G ≃* S) : Peels H U S := by
  intro f chain x hx
  apply e.symm.injective
  rw [map_one]
  exact h _ (chain.project e.symm.toMonoidHom e.symm.surjective) x hx

lemma Peels.earlier (h : Peels U V S) (old : Below H U) (le : V≤U) : Peels H V S := by
  intro f chain x hx
  exact h _ (chain.trans (old.image f)) ⟨x.val,le hx⟩ hx

lemma Peels.later (h : Peels H U S) (le : V≤U) : Peels H V S :=
  fun f chain x hx => h f chain x (le hx)

end DFA.Descent

/-! A complete stage. Small simple targets are scheduled by logarithm
of order, natural alternating targets by logarithm of degree. -/
namespace DFA.Descent
open Ranking Sampling
variable {P : Type} [Group P] {U V H : Subgroup P} {r t b g : ℕ}

def Abelian (H U : Subgroup P) := ∀ A : Type, ∀ [CommGroup A], Peels H U A

def Bounded (H U : Subgroup P) (b : ℕ) :=
  ∀ S : Type, ∀ [Group S] [Fintype S] [IsSimpleGroup S],
    Nonabelian S → Fintype.card S≤2^b → Peels H U S

def Natural (H U : Subgroup P) (g : ℕ) :=
  ∀ d, 10≤d → d≤2^g → Peels H U (A d)

structure Level (H U : Subgroup P) (r g : ℕ) : Prop where
  nat : Natural H U g
  bound : Bounded H U ((r+1)*g)

def height (r : ℕ) := Nat.clog 2 (r+1)

structure Stage (r t : ℕ) (H U : Subgroup P) : Prop where
  chain : Below H U
  ab : Abelian H U
  level : ∀ i≤height r, 2^i ∣ (t+1) → Level H U r (2^i)

structure Calendar (r : ℕ) (H : ℕ → Subgroup P) : Prop where
  step : ∀ t, Stage r t (H t) (H (t+1))

lemma Level.earlier (h : Level U V r g) (old : Below H U) (le : V≤U) :
    Level H V r g where
  nat d a b := (h.nat d a b).earlier old le
  bound S _ _ _ ha b := (h.bound S ha b).earlier old le

lemma Level.later (h : Level H U r g) (le : V≤U) : Level H V r g where
  nat d a b := (h.nat d a b).later le
  bound S _ _ _ ha b := (h.bound S ha b).later le

lemma commutative {S : Type} [Group S] (ha : ¬Nonabelian S) :
    ∀ x y : S, x*y=y*x := by
  intro x y
  by_contra n
  exact ha ⟨x,y,n⟩

lemma Stage.simple (h : Stage r t H U) (S : Type) [Group S] [Fintype S] [IsSimpleGroup S]
    (i : ℕ) (hi : i≤height r) (time : 2^i ∣ (t+1))
    (small : Fintype.card S≤2^((r+1)*2^i)) : Peels H U S := by
  by_cases ha : Nonabelian S
  · exact (h.level i hi time).bound _ ha small
  letI : CommGroup S := { (inferInstance : Group S) with mul_comm := commutative ha }
  exact h.ab S

end DFA.Descent

/-! A chain of stages, with intervals beginning at any stage. -/
namespace DFA.Descent
open Function
variable {P G : Type} [Group P] [Group G] {H : ℕ → Subgroup P}
  {r t s a b : ℕ}

def Gone (H : ℕ → Subgroup P) (t a : ℕ) (f : H t →* G) :=
  ∀ x : H t, x.val ∈ H (t+a) → f x=1

namespace Calendar
variable (C : Calendar r H)
include C

lemma chain (le : t≤s) : Below (H t) (H s) := by
  induction s,le using Nat.le_induction with
  | base => exact .same
  | succ j _ ih => exact ih.trans (C.step j).chain

lemma dec (le : t≤s) : H s ≤ H t := (C.chain le).le

lemma extend {f : H t →* G} (done : Gone H t a f) (le : a≤b) : Gone H t b f :=
  fun x hx => done x (C.dec (Nat.add_le_add_left le _) hx)

lemma interval (lo : t≤s) (hi : s<t+a) (h : Peels (H s) (H (s+1)) G) :
    Peels (H t) (H (t+a)) G :=
  (h.earlier (C.chain lo) (C.step s).chain.le).later (C.dec hi)

lemma next_level {i : ℕ} (hi : i≤height r) (t : ℕ) : Level (H t) (H (t+2^i)) r (2^i) := by
  let g := 2^i
  let s := t+g-(t%g+1)
  have rem : t%g < g := Nat.mod_lt _ (by unfold g; positivity)
  have lo : t≤s := by unfold s; omega
  have up : s<t+g := by unfold s; omega
  have time : g ∣ (s+1) := by
    refine ⟨t/g+1,?_⟩
    rw [Nat.mul_succ]
    have := Nat.mod_add_div t g
    unfold s
    omega
  exact (((C.step s).level i hi time).earlier (C.chain lo) (C.step s).chain.le).later
    (C.dec up)

lemma between {i : ℕ} (hi : i≤height r) (t : ℕ) (S : Type)
    [Group S] [Fintype S] [IsSimpleGroup S] (size : Fintype.card S≤2^((r+1)*2^i)) :
    Peels (H t) (H (t+2^i)) S := by
  by_cases ha : Sampling.Nonabelian S
  · exact (C.next_level hi t).bound _ ha size
  letI : CommGroup S := { (inferInstance : Group S) with mul_comm := commutative ha }
  exact C.interval le_rfl (Nat.lt_add_of_pos_right (by positivity)) ((C.step t).ab S)

def after (f : H t →* G) (a : ℕ) : H (t+a) →* G :=
  f.comp (Subgroup.inclusion (C.dec (Nat.le_add_right _ _)))

lemma image {f : H t →* G} (chain : Below ⊤ f.range) (a : ℕ) :
    Below ⊤ (C.after f a).range := chain.trans ((C.chain (Nat.le_add_right t a)).image f)

lemma join {f : H t →* G} (last : Gone H (t+a) b (C.after f a)) :
    Gone H t (a+b) f := by
  intro x hx
  rw [← Nat.add_assoc] at hx
  exact last ⟨x.val,C.dec (Nat.le_add_right _ _) hx⟩ hx

end Calendar
end DFA.Descent

/-! After killing a projection the same action lands in its
kernel. This applies both to composition factors and to blocks. -/
namespace DFA.Descent.Calendar
open Function
variable {P G S : Type} [Group P] [Group G] [Group S]
  {H : ℕ → Subgroup P} {r t a b : ℕ} {f : H t →* G}
  {p : G →* S} (C : Calendar r H)

def land (hit : Gone H t a (p.comp f)) : H (t+a) →* p.ker :=
  (C.after f a).codRestrict p.ker
    (fun x => MonoidHom.mem_ker.mpr (hit (Subgroup.inclusion (C.dec (Nat.le_add_right t a)) x)
      x.property))

lemma land_subnormal (chain : Below ⊤ f.range) (hit : Gone H t a (p.comp f)) :
    Below ⊤ (C.land hit).range := (C.image chain _).inside _

lemma land_join (hit : Gone H t a (p.comp f)) (done : Gone H (t+a) b (C.land hit)) :
    Gone H t (a+b) f := by
  apply C.join
  exact fun x hx => congrArg Subtype.val (done x hx)

end DFA.Descent.Calendar

/-! The minimal eligible scale has a bound linear in the logarithm.
The factor a is one for natural degree and r+1 for order. -/
namespace DFA.Descent
open Classical
variable {n a r x y : ℕ}

lemma level_for (pos : 0<n) (room : n≤2^(a*(r+1))) :
    ∃ i≤height r, n≤2^(a*2^i) ∧ a*2^i ≤ a+2*Nat.log 2 n := by
  have at_last : n≤2^(a*2^height r) :=
    room.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)))
  have can : ∃ i : ℕ, n≤2^(a*2^i) := ⟨_,at_last⟩
  refine ⟨Nat.find can,Nat.find_min' can at_last,Nat.find_spec can,?_⟩
  cases e : Nat.find can with
  | zero => simp
  | succ i =>
    have h : 2^(a*2^i)<n := lt_of_not_ge (Nat.find_min can (by omega : i<Nat.find can))
    have le := (Nat.pow_le_iff_le_log (by decide : 1<2) pos.ne').mp h.le
    rw [pow_succ,← Nat.mul_assoc]
    omega

lemma log_product (hx : 0<x) (hy : 0<y) :
    Nat.log 2 x + Nat.log 2 y ≤ Nat.log 2 (x*y) := by
  apply (Nat.pow_le_iff_le_log (by decide : 1<2) (Nat.mul_pos hx hy).ne').mp
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self _ hx.ne') (Nat.pow_log_le_self _ hy.ne')

variable {P G : Type} [Group P] [Group G] {H : ℕ → Subgroup P}
  (C : Calendar r H) {t : ℕ}

include C in
theorem wait_simple [Fintype G] [IsSimpleGroup G] (f : H t →* G)
    (chain : Below ⊤ f.range) (small : Fintype.card G ≤ 2^((r+1)^2)) :
    ∃ w, Gone H t w f ∧ (r+1)*w ≤ (r+1)+2*Nat.log 2 (Fintype.card G) := by
  rw [pow_two] at small
  obtain ⟨i,hi,cover,price⟩ := level_for Fintype.card_pos small
  exact ⟨_, C.between hi t G cover f chain,price⟩

end DFA.Descent

/-! A composition series can be recorded using quotient maps.
Waiting for a simple factor costs at most one stage plus twice
the binary logarithm of its order divided by r+1. -/
namespace DFA.Descent
noncomputable section
open Classical Function

inductive Factors : (G : Type) → [Group G] → ℕ → Prop where
  | trivial (G : Type) [Group G] [Subsingleton G] : Factors G 0
  | next {G S : Type} [Group G] [Group S] [Fintype S] [IsSimpleGroup S]
      (π : G →* S) (onto : Surjective π) {n : ℕ} (rest : Factors π.ker n) : Factors G (n+1)

variable {P G S : Type} [Group P] [Group G] [Group S] {r t n : ℕ} {H : ℕ → Subgroup P}

lemma factor_size [Fintype G] [Fintype S] (π : G →* S) (onto : Surjective π) :
    Fintype.card G=Fintype.card S * Fintype.card π.ker := by
  rw [← Nat.card_eq_fintype_card,Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π onto).toEquiv,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]

theorem factor_steps [fin : Fintype G] (C : Calendar r H) (series : Factors G n)
    (small : Fintype.card G≤2^((r+1)^2))
    (f : H t →* G) (chain : Below ⊤ f.range) :
    ∃ w, Gone H t w f ∧ (r+1)*w ≤ (r+1)*n + 2*Nat.log 2 (Fintype.card G) := by
  revert fin
  induction series generalizing t with
  | trivial G =>
    intro fin _
    exact ⟨0,fun x _ => Subsingleton.elim _ _,by simp⟩
  | @next G S _ _ _ _ π onto n _ ih =>
    intro fin small
    have ss := (Fintype.card_le_of_surjective π onto).trans small
    obtain ⟨a,hit,first⟩ := wait_simple C (π.comp f) (chain.project π onto) ss
    have ks := (Fintype.card_le_of_injective π.ker.subtype π.ker.subtype_injective).trans small
    obtain ⟨b,done,last⟩ := ih (C.land hit) (C.land_subnormal chain hit) ks
    refine ⟨a+b,C.land_join hit done,?_⟩
    rw [factor_size π onto,Nat.mul_add,Nat.mul_succ]
    have add := log_product (Fintype.card_pos (α:=S)) (Fintype.card_pos (α:=π.ker))
    omega

end
end DFA.Descent

/-! Cost of a small primitive image. The floor logarithm is
superadditive on products, as needed for blocks. -/
namespace DFA.Descent
noncomputable section
open Classical
variable {P G : Type} [Group P] [Group G] {r n t : ℕ} {H : ℕ → Subgroup P}

def timeFor (n : ℕ) := 16*Nat.log 2 n
def smallOrder (n : ℕ) := n ^ max 64 (Nat.log 2 n+1)

lemma order_price (big : 64≤r) (up : n≤2^r) :
    smallOrder n ≤ 2^((r+1)*(Nat.log 2 n+1)) ∧ Nat.log 2 n≤r := by
  have l : Nat.log 2 n≤r := by
    have := Nat.log_mono_right (b:=2) up
    rwa [Nat.log_pow (by decide : 1<2)] at this
  refine ⟨?_,l⟩
  rw [smallOrder,Nat.mul_comm, pow_mul]
  exact (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le _).trans
    (Nat.pow_le_pow_right (by positivity) (by omega))

theorem small_steps [Fintype G] (C : Calendar r H) (big : 64≤r) (lo : 2≤n)
    (up : n≤2^r) (small : Fintype.card G ≤ smallOrder n)
    (series : ∃ j≤4*(Nat.log 2 n+1), Factors G j)
    (f : H t →* G) (chain : Below ⊤ f.range) :
    Gone H t (timeFor n) f := by
  obtain ⟨j,short,comp⟩ := series
  obtain ⟨cap,l⟩ := order_price big up
  have top : (r+1)*(Nat.log 2 n+1)≤(r+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ l)
  have size := small.trans cap
  have lg := Nat.log_mono_right (b:=2) size
  rw [Nat.log_pow (by decide : 1<2)] at lg
  obtain ⟨w,done,cost⟩ := factor_steps C comp
    (size.trans (Nat.pow_le_pow_right (by decide) top)) f chain
  apply C.extend done
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
  have pos : 1≤Nat.log 2 n :=
    (Nat.pow_le_iff_le_log (by decide) (by omega : n≠0)).mp (by simpa using lo)
  apply cost.trans
  unfold timeFor
  nlinarith only [Nat.mul_le_mul_left (r+1) short,lg,Nat.mul_le_mul_left (r+1) pos]

end
end DFA.Descent

/-! Remove the sign and then dispose of a subnormal alternating
image. The action of the starting image may also be symmetric. -/
namespace DFA.Descent
open Equiv Perm
variable {P G : Type} [Group P] [Group G] {r n t : ℕ} {H : ℕ → Subgroup P}

lemma over_kernel {A : Type} [CommGroup A] (p : G →* A) {U : Subgroup G} (h : p.ker≤U) :
    Below ⊤ U := by
  have norm : U.Normal := by
    constructor
    intro x hx g
    have key : g*x*g⁻¹*x⁻¹ ∈ p.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,map_inv]
      simp [mul_comm (p g) (p x),mul_assoc]
    simpa only [inv_mul_cancel_right] using U.mul_mem (h key) hx
  exact .step .same le_top (Subgroup.normalizer_eq_top_iff.mpr norm).ge

lemma range_comm {A : Type} [CommGroup A] (p : G →* A) : Below ⊤ p.range := by
  have norm : p.range.Normal := by
    constructor
    intro x hx g
    simpa only [mul_comm g x,mul_inv_cancel_right] using hx
  exact .step .same le_top (Subgroup.normalizer_eq_top_iff.mpr norm).ge

theorem natural_steps (C : Calendar r H) (lo : 10≤n) (up : n≤2^r)
    (f : H t →* Perm (Fin n)) (large : alternatingGroup (Fin n) ≤ f.range) :
    Gone H t (timeFor n) f := by
  have chain := over_kernel sign large
  have hit : Gone H t 1 (sign.comp f) :=
    (C.step t).ab _ _ (range_comm (sign.comp f))
  have room : n≤2^(1*(r+1)) := up.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨i,hi,bound,cost⟩ := level_for (by omega : 0<n) room
  rw [one_mul] at bound cost
  have last := (C.next_level hi (t+1)).nat n lo bound
  have done : Gone H (t+1) (2^i) (C.land hit) :=
    last _ (C.land_subnormal chain hit)
  apply C.extend (C.land_join hit done)
  unfold timeFor
  have pos : 1≤Nat.log 2 n :=
    (Nat.pow_le_iff_le_log (by decide) (by omega : n≠0)).mp (by omega)
  omega

end DFA.Descent
