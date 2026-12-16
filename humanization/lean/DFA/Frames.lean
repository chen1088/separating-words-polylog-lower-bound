import DFA.NaturalRead
import DFA.Mixing
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Data.Fintype.Sum
import DFA.Reachability

/-!
# Subdirect products, conjugate streams, and short generating windows
-/

/-! A family of projections may repeat the same kernel many times.
Keep one representative per kernel. Equality of two projected values
is constant on one kernel class for the fixed pair of arguments. -/
namespace DFA.Subdirect
noncomputable section
open Classical Sampling
variable {G I : Type} [Group G] {Q : I → Type} [∀ i, Group (Q i)]
  (π : ∀ i, G →* Q i)

abbrev Key := Set.range (fun i => (π i).ker)

def pick (k : Key π) : I := Classical.choose k.property

lemma pick_eq (k : Key π) : (π (pick π k)).ker = k.val :=
  Classical.choose_spec k.property

def key (i : I) : Key π := ⟨(π i).ker,i,rfl⟩

lemma same (i : I) (x y : G) :
    π (pick π (key π i)) x=π (pick π (key π i)) y ↔ π i x=π i y := by
  have e : (π (pick π (key π i))).ker = (π i).ker := pick_eq π _
  have mem : x*y⁻¹ ∈ (π (pick π (key π i))).ker ↔ x*y⁻¹ ∈ (π i).ker := by rw [e]
  simpa only [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] using mem

def Joint := ∀ x y : G, (∀ i, π i x=π i y) → x=y

lemma selected_joint (all : Joint π) :
    Joint (fun k => π (pick π k)) := by
  intro x y h
  exact all x y (fun i => (same π i x y).mp (h _))

abbrev factor (k : Key π) := Q (pick π k)
def probe (k : Key π) : G →* factor π k := π (pick π k)

lemma no_match {S : Set G} (gen : Subgroup.closure S=⊤) (i j : Key π) (ne : i≠j) :
    ¬ ∃ e : factor π j ≃* factor π i, ∀ t ∈ S, e (probe π j t) = probe π i t := by
  rintro ⟨e,he⟩
  have h (x : G) : e (probe π j x)=probe π i x := by
    have hx : x ∈ Subgroup.closure S := gen.symm ▸ Subgroup.mem_top _
    induction hx using Subgroup.closure_induction with
    | mem z hz => exact he z hz
    | one => simp
    | mul a b _ _ ia ib => rw [map_mul,map_mul,ia,ib,map_mul]
    | inv a _ ia => rw [map_inv,map_inv,ia,map_inv]
  apply ne
  apply Subtype.ext
  rw [← pick_eq π i,← pick_eq π j]
  ext x
  change x ∈ (probe π i).ker ↔ x ∈ (probe π j).ker
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← h,e.map_eq_one_iff]

end
end DFA.Subdirect

/-! A generating list whose projections have small diameters also has
a small diameter on the whole group if the projections are jointly
faithful and simple. This form allows any number of redundant labels. -/
namespace DFA.Subdirect
noncomputable section
open Classical Sampling
variable {G I : Type} [Group G] {Q : I → Type} [∀ i, Group (Q i)]
  {π : ∀ i, G →* Q i} {S : Set G} {d R : ℕ}

instance keys [Fintype G] (π : ∀ i, G →* Q i) : Fintype (Key π) := by
  let f : Key π → Set G := fun k => k.val
  have hi : Function.Injective f := by
    intro a b e
    exact Subtype.ext (SetLike.coe_injective e)
  exact Fintype.ofInjective f hi

structure Controls (S : Set G) (π : ∀ i, G →* Q i) (d : ℕ) : Prop where
  joint : Joint π
  gen : Subgroup.closure S=⊤
  diam : ∀ i, Diameter (π i '' S) d
  cls : ∀ i, ClassDiameter (Q i) d
  nonab : ∀ i, Nonabelian (Q i)

variable [∀ i, IsSimpleGroup (Q i)]

lemma Controls.mark (h : Controls S π d) :
    Marking S (probe π) d := by
  letI simpGroup (k : Key π) : IsSimpleGroup (factor π k) :=
    inferInstanceAs (IsSimpleGroup (Q (pick π k)))
  exact simple_marking (fun k => h.diam (pick π k))
    (fun k => h.cls (pick π k)) (fun k => h.nonab (pick π k)) (no_match π h.gen)

variable [Fintype G]

lemma Controls.count (h : Controls S π d) (size : Fintype.card G ≤ 2^R) :
    Fintype.card (Key π) ≤ R := by
  choose z ne using fun i => exists_ne (1 : Q i)
  let bits := Key π → Bool
  let T : bits → (k : Key π) → factor π k :=
    fun b k => if b k then z (pick π k) else 1
  choose encode cost eq using fun b : bits => simultaneous h.mark (T b)
  have inj : Function.Injective encode := by
    intro a b e
    funext k
    have r : T a k=T b k := (eq a k).symm.trans ((congrArg (probe π k) e).trans (eq b k))
    have bad := ne (pick π k)
    change (if a k then z (pick π k) else 1) = (if b k then z (pick π k) else 1) at r
    cases ha : a k <;> cases hb : b k <;> simp_all only
      [Bool.false_eq_true,↓reduceIte,not_false_eq_true,ne_eq,eq_comm]
  have c := (Fintype.card_le_of_injective _ inj).trans size
  unfold bits at c
  rw [Fintype.card_fun,Fintype.card_bool] at c
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp c

theorem Controls.short (h : Controls S π d) (size : Fintype.card G ≤ 2^R) :
    Diameter S (productCost R d) := by
  intro g
  obtain ⟨w,cw,e⟩ := simultaneous h.mark (fun i => probe π i g)
  have same : w=g := selected_joint π h.joint w g e
  rw [← same]
  apply cw.weaken
  have le := h.count size
  unfold productCost unitCost
  gcongr

end
end DFA.Subdirect

/-! A conditional on equality in each projected simple group. Even
omitted coordinates obey this rule. -/
namespace DFA.Subdirect
noncomputable section
open Classical Sampling
variable {G I : Type} [Group G] [Fintype G] {Q : I → Type} [∀ i, Group (Q i)]
  [∀ i, IsSimpleGroup (Q i)] {π : ∀ i, G →* Q i} {S : Set G} {d R : ℕ}

def Conditional (π : ∀ i, G →* Q i) (a b c w : G) :=
  ∀ i, (π i a=π i b → π i w=π i c) ∧ (π i a≠π i b → π i w=1)

theorem Controls.conditional (h : Controls S π d) (a b c : G) :
    ∃ w, Conditional π a b c w := by
  let request (k : Key π) : factor π k :=
    if probe π k a = probe π k b then probe π k c else 1
  obtain ⟨w,_,e⟩ := simultaneous h.mark request
  refine ⟨w,fun i => ?_⟩
  have eq := e (key π i)
  unfold request probe at eq
  constructor
  · intro hi
    rw [if_pos ((same π i a b).mpr hi)] at eq
    exact (same π i w c).mp eq
  intro hi
  rw [if_neg (mt (same π i a b).mp hi)] at eq
  rw [← map_one (π i)]
  apply (same π i w 1).mp
  rw [map_one]
  exact eq

end
end DFA.Subdirect

/-! Normal closure relative to a possibly proper marked subgroup.
Cardinality estimates for the descending and ascending chains. -/
namespace DFA.NormalWords
noncomputable section
open Finset Classical
variable {X G : Type} [Group G]

def group (a : X → G) : Subgroup G := Subgroup.closure (Set.range a)

lemma letter_mem (a : X → G) (x : X) : a x ∈ group a :=
  Subgroup.subset_closure (Set.mem_range_self x)

lemma word_mem (a : X → G) (w : List X) : val a w ∈ group a := by
  induction w with
  | nil => rw [val_nil]; exact (group a).one_mem
  | cons x w ih => rw [val_cons]; exact (group a).mul_mem (letter_mem _ _) ih

def orbit (a : X → G) (w : G) : Set G :=
  {g | ∃ z ∈ group a, MulAut.conj z w = g}
def normal (a : X → G) (w : G) : Subgroup G := Subgroup.closure (orbit a w)

lemma member {a : X → G} {w z : G} (hz : z ∈ group a) :
    MulAut.conj z w ∈ normal a w :=
  Subgroup.subset_closure (show MulAut.conj z w ∈ orbit a w from ⟨z,hz,rfl⟩)

lemma self_mem (a : X → G) (w : G) : w ∈ normal a w := by
  simpa using member (w:=w) (group a).one_mem

lemma normal_le {a : X → G} {w : G} {U : Subgroup G} :
    normal a w ≤ U ↔ ∀ z ∈ group a, MulAut.conj z w ∈ U := by
  constructor
  · exact fun h _ hz => h (member hz)
  · intro h
    apply (Subgroup.closure_le U).mpr
    rintro _ ⟨z,hz,rfl⟩
    exact h z hz

lemma contained {a : X → G} {w : G} {U : Subgroup G}
    (h : group a ≤ U.normalizer) (hw : w ∈ U) : normal a w ≤ U := by
  refine normal_le.mpr fun z hz => ?_
  exact ((Subgroup.mem_normalizer_iff.mp (h hz)) w).mp hw

variable [Fintype G]

lemma forwards {z : G} {U : Subgroup G}
    (h : ∀ g ∈ U, MulAut.conj z g ∈ U) : z ∈ U.normalizer := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  refine ⟨h g,?_⟩
  intro hg
  let f : U → U := fun u => ⟨MulAut.conj z u,h u u.property⟩
  have fi : Function.Injective f :=
    fun _ _ he => Subtype.ext ((MulAut.conj z).injective (congrArg Subtype.val he))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective fi ⟨_,hg⟩
  have eq : (x:G) = g := (MulAut.conj z).injective (congrArg Subtype.val hx)
  exact eq ▸ x.property

lemma normalizes (a : X → G) (w : G) : group a ≤ (normal a w).normalizer := by
  intro z hz
  apply forwards
  have incl : normal a w ≤ (normal a w).comap (MulAut.conj z).toMonoidHom := by
    apply normal_le.mpr
    intro y hy
    change MulAut.conj z (MulAut.conj y w) ∈ normal a w
    rw [← MulAut.mul_apply, ← map_mul]
    exact member ((group a).mul_mem hz hy)
  exact fun _ hg => incl hg

def size (U : Subgroup G) := Fintype.card U
lemma size_pos (U : Subgroup G) : 0 < size U := Fintype.card_pos
lemma size_le (U : Subgroup G) : size U ≤ Fintype.card G :=
  Fintype.card_le_of_injective U.subtype U.subtype_injective

lemma size_mono {U V : Subgroup G} (le : U ≤ V) : size U ≤ size V :=
  Fintype.card_le_of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)

lemma double {U V : Subgroup G} {g : G} (le : U ≤ V) (hv : g ∈ V) (hu : g ∉ U) :
    2*size U ≤ size V := by
  let f : (U ⊕ U) → V := Sum.elim (Subgroup.inclusion le)
    (fun y => ⟨g * y, V.mul_mem hv (le y.property)⟩)
  have no (x y : U) : ¬ (x:G) = g * y := by
    intro h
    have e := U.mul_mem x.property (U.inv_mem y.property)
    rw [h,mul_inv_cancel_right] at e
    exact hu e
  have fi : Function.Injective f := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun u : V => (u:G)) h))
    · exact (no x y (congrArg Subtype.val h)).elim
    · exact (no y x (congrArg Subtype.val h.symm)).elim
    · exact congrArg Sum.inr (Subtype.ext (mul_left_cancel (a:=g) (congrArg Subtype.val h)))
  simpa only [Fintype.card_sum, size, two_mul] using Fintype.card_le_of_injective f fi

end
end DFA.NormalWords

/-! A time-indexed homomorphism transported by a fixed injective
endomorphism. Consecutive ranges generate the whole image group in
logarithmically many steps, independently of the starting time. -/
namespace DFA.Subdirect
noncomputable section
open Classical Sampling NormalWords
variable {C H : Type} [Group C] [Group H] {D : ℕ → C →* H} {φ : H →* H}

structure Stream (D : ℕ → C →* H) (φ : H →* H) : Prop where
  inj : Function.Injective φ
  step : ∀ i c, φ (D i c) = D (i+1) c
  full : ∀ U : Subgroup H, (∀ t c, D t c ∈ U) → U=⊤

def panel (D : ℕ → C →* H) (t : ℕ) := (D t).range
def span (D : ℕ → C →* H) (s n : ℕ) := Subgroup.closure (chunk (panel D) s n)

lemma member_span (D : ℕ → C →* H) (s : ℕ) {i n : ℕ} (le : i<n) (c : C) :
    D (s+i) c ∈ span D s n :=
  Subgroup.subset_closure ⟨i,le,MonoidHom.mem_range.mpr ⟨c,rfl⟩⟩

lemma span_le (D : ℕ → C →* H) (s n : ℕ) : span D s n ≤ span D s (n+1) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,hi,hm⟩
  exact Subgroup.subset_closure ⟨i,hi.trans (Nat.lt_succ_self _),hm⟩

lemma Stream.next (u : Stream D φ) (s n : ℕ) {x : H} (hx : x ∈ span D s n) :
    φ x ∈ span D s (n+1) := by
  have sub : span D s n ≤ (span D s (n+1)).comap φ := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,hi,hm⟩
    obtain ⟨c,rfl⟩ := MonoidHom.mem_range.mp hm
    change φ (D (s+i) c) ∈ span D s (n+1)
    rw [u.step,Nat.add_assoc]
    exact member_span _ _ (by omega) _
  exact sub hx

variable [Fintype H]

lemma backward (inj : Function.Injective φ) (U : Subgroup H) (fwd : ∀ x ∈ U, φ x ∈ U)
    (x : H) (hx : φ x ∈ U) : x ∈ U := by
  let act : U → U := fun u => ⟨φ u,fwd u u.property⟩
  have one : Function.Injective act :=
    fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective one ⟨φ x,hx⟩
  exact (show z.val=x from inj (congrArg Subtype.val hz)) ▸ z.property

lemma Stream.stop (u : Stream D φ) (s n : ℕ) (stop : span D s (n+1) ≤ span D s n) :
    span D s n = ⊤ := by
  let U := span D s n
  have fwd (x) (hx : x ∈ U) : φ x ∈ U := stop (u.next s n hx)
  have at_start (c : C) : D s c ∈ U := stop (member_span D s (i:=0) (Nat.succ_pos _) c)
  have first (c : C) : D 0 c ∈ U := by
    have back (t : ℕ) (ht : D t c ∈ U) : D 0 c ∈ U := by
      induction t with
      | zero => exact ht
      | succ t ih =>
        rw [← u.step] at ht
        exact ih (backward u.inj U fwd _ ht)
    exact back s (at_start c)
  apply u.full
  intro t c
  induction t with
  | zero => exact first c
  | succ t ih => rw [← u.step]; exact fwd _ ih

lemma Stream.grow (u : Stream D φ) (s n : ℕ) :
    span D s n=⊤ ∨ 2^n ≤ size (span D s n) := by
  induction n with
  | zero => exact .inr (size_pos _)
  | succ n ih =>
    have le := span_le D s n
    by_cases stop : span D s (n+1) ≤ span D s n
    · exact .inl (top_unique ((u.stop s n stop).symm.le.trans le))
    obtain ⟨g,hg,ne⟩ : ∃ g ∈ span D s (n+1), g ∉ span D s n := by
      by_contra! h
      exact stop (fun g hg => h g hg)
    rcases ih with top|lo
    · exact .inl (top_unique (top.symm.le.trans le))
    right
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ lo).trans (double le hg ne)

theorem Stream.generates (u : Stream D φ) (s R : ℕ) (card : Fintype.card H ≤ 2^R) :
    Subgroup.closure (chunk (panel D) s (R+1))=⊤ := by
  rcases u.grow s (R+1) with yes|too
  · exact yes
  have bad := too.trans ((size_le _).trans card)
  exact (not_le_of_gt (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self R)) bad).elim

end
end DFA.Subdirect

/-! Uniformly realizing conditional group elements by one actual
constant at each prescribed time. -/
namespace DFA.Subdirect
noncomputable section
open Classical Sampling Schedule
variable {G H C I : Type} [Group G] [Group C] [Group H] [Fintype H]
  {D : ℕ → C →* H} {φ : H →* H} {Q : I → Type} [∀ i, Group (Q i)]
  [∀ i, IsSimpleGroup (Q i)] {π : ∀ i, H →* Q i} {R d : ℕ}

def length (R d : ℕ) := 2*Reach.span R (productCost R d + 1) (R+1)

theorem prescribe (card : Fintype.card H ≤ 2^R)
    (mark : ∀ s, Controls (chunk (panel D) s (R+1)) π d)
    (b : ℕ) (z : H) :
    ∃ c : ℕ → C, product (fun i => D (b+i) (c i)) (length R d) = z := by
  obtain ⟨u,hu,e⟩ := quick_slots (panel D) R (productCost R d + 1) (R+1)
    (Nat.succ_pos _) card (fun s => ((mark s).short card).weaken
      (Nat.le_succ _)) b z
  have one (i : ℕ) : ∃ x : C, i < length R d → D (b+i) x=u i := by
    by_cases hi : i<length R d
    · obtain ⟨x,hx⟩ := MonoidHom.mem_range.mp (hu i hi)
      exact ⟨x,fun _ => hx⟩
    exact ⟨1,fun hi' => (hi hi').elim⟩
  choose c ok using one
  exact ⟨c,(Control.prod_agree ok).trans e⟩

omit [Fintype H] in
lemma image_full {S : Set H} (gen : Subgroup.closure S=⊤) (f : H →* G)
    (surj : Function.Surjective f) : Subgroup.closure (f '' S)=⊤ := by
  rw [← MonoidHom.map_closure,gen]
  refine top_unique (fun y _ => ?_)
  obtain ⟨x,rfl⟩ := surj y
  exact ⟨x,Subgroup.mem_top _,rfl⟩

end
end DFA.Subdirect

/-! Local mixed words. Name the points of S. At time t we may
choose one even permutation supported inside S, transported by g^t
simultaneously at every g. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Finset Subdirect Mixed
variable {E : Type} [Fintype E] [DecidableEq E]

def allowed (S : Finset E) : Subgroup (Perm E) where
  carrier := {x | sign x=1 ∧ x.support ⊆ S}
  one_mem' := ⟨map_one _,by simp⟩
  mul_mem' := by
    rintro x y ⟨hx,sx⟩ ⟨hy,sy⟩
    exact ⟨by rw [map_mul,hx,hy,one_mul],(support_mul_le _ _).trans (union_subset sx sy)⟩
  inv_mem' := by
    rintro x ⟨hx,sx⟩
    exact ⟨by rw [map_inv,hx,inv_one],by rwa [support_inv]⟩

variable {S : Finset E}

def pointwise (t : ℕ) (c : allowed S) := diag (Perm E) t c.val
def system (S : Finset E) : Subgroup (Perm E → Perm E) :=
  Subgroup.closure {x | ∃ t, ∃ c : allowed S, x=pointwise t c}

lemma inside (t : ℕ) (c : allowed S) : pointwise t c ∈ system S :=
  Subgroup.subset_closure ⟨t,c,rfl⟩

def slice (S : Finset E) (t : ℕ) : allowed S →* system S where
  toFun c := ⟨pointwise t c,inside _ _⟩
  map_one' := Subtype.ext (map_one (diag (Perm E) t))
  map_mul' c d := Subtype.ext (map_mul (diag (Perm E) t) c.val d.val)

lemma at_perm (t : ℕ) (c : allowed S) (g : Perm E) :
    (slice S t c).val g=MulAut.conj (g^t) c.val := rfl

def rotate (E : Type) := MulAut.conj (fun g : Perm E => g)

lemma rotate_next (t : ℕ) (c : allowed S) :
    rotate E (pointwise t c) = pointwise (t+1) c := by
  funext g
  change MulAut.conj g (MulAut.conj (g^t) c.val) = MulAut.conj (g^(t+1)) c.val
  rw [pow_succ',map_mul MulAut.conj,MulAut.mul_apply]

lemma rotate_inside {u : Perm E → Perm E} (hu : u ∈ system S) : rotate E u ∈ system S := by
  have sub : system S ≤ (system S).comap (rotate E).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨t,c,rfl⟩
    change rotate E (pointwise t c) ∈ system S
    rw [rotate_next]
    exact inside _ _
  exact sub hu

def motion (S : Finset E) : system S →* system S where
  toFun x := ⟨rotate E x.val,rotate_inside x.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul (rotate E) x.val y.val)

theorem stream (S : Finset E) : Stream (slice S) (motion S) where
  inj _ _ h := Subtype.ext ((rotate E).injective (congrArg Subtype.val h))
  step t c := Subtype.ext (rotate_next t c)
  full := by
    intro U h
    have incl : system S ≤ U.map (system S).subtype := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨t,c,rfl⟩
      exact ⟨_,h t c,rfl⟩
    apply top_unique
    intro x _
    obtain ⟨y,hy,eq⟩ := incl x.property
    exact (show y=x from Subtype.ext eq) ▸ hy

end
end DFA.Frame

/-! A record of distances between named points decides all equalities
between their translates. No cycle disjoint from the names is recorded. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Function
variable {E : Type} [Fintype E] {S : Finset E} {g h : Perm E}

def distance (g : Perm E) (a b : E) : ℕ :=
  if ok : ∃ t < minimalPeriod g a, (g^t) a=b then ok.choose else Fintype.card E

lemma distance_le (g : Perm E) (a b : E) : distance g a b ≤ Fintype.card E := by
  unfold distance
  split
  · rename_i ok
    exact ok.choose_spec.1.le.trans minimalPeriod_le_card
  exact le_rfl

lemma min_pos (g : Perm E) (a : E) : 0 < minimalPeriod g a := by
  rw [minimalPeriod_pos_iff_mem_periodicPts,injective_iff_periodicPts_eq_univ.mp g.injective]
  exact Set.mem_univ _

lemma distance_iff (g : Perm E) (a b : E) (t : ℕ) :
    (g^t) a=b ↔ t % minimalPeriod g a = distance g a b := by
  let p := minimalPeriod g a
  have lt : t%p < p := Nat.mod_lt _ (min_pos _ _)
  have eq : (g^(t%p)) a=(g^t) a := iterate_mod_minimalPeriod_eq (f:=g) (x:=a) (n:=t)
  rw [← eq]
  unfold distance
  split
  · rename_i ok
    exact (show (g^(t%p)) a=b ↔ t%p=ok.choose by
      constructor
      · intro e
        exact (iterate_eq_iterate_iff_of_lt_minimalPeriod lt ok.choose_spec.1).mp
          (e.trans ok.choose_spec.2.symm)
      intro e
      rw [e]
      exact ok.choose_spec.2)
  rename_i bad
  exact iff_of_false (fun hit => bad ⟨t%p,lt,hit⟩)
    (ne_of_lt (lt.trans_le minimalPeriod_le_card))

abbrev Code (S : Finset E) :=
  (S → Fin (Fintype.card E+1)) × (S → S → Fin (Fintype.card E+1))

def record (S : Finset E) (g : Perm E) : Code S :=
  (fun i => ⟨minimalPeriod g i.val,Nat.lt_succ_of_le minimalPeriod_le_card⟩,
    fun i j => ⟨distance g i.val j.val,Nat.lt_succ_of_le (distance_le _ _ _)⟩)

lemma hit (eq : record S g=record S h) {a b : E} (ha : a ∈ S) (hb : b ∈ S) (t : ℕ) :
    (g^t) a=b ↔ (h^t) a=b := by
  have per : minimalPeriod g a=minimalPeriod h a :=
    congrArg (fun k : Code S => (k.1 ⟨a,ha⟩).val) eq
  have dist : distance g a b=distance h a b :=
    congrArg (fun k : Code S => (k.2 ⟨a,ha⟩ ⟨b,hb⟩).val) eq
  rw [distance_iff,distance_iff,per,dist]

lemma common_hit (eq : record S g=record S h) {a b : E} (ha : a ∈ S) (hb : b ∈ S)
    (t u : ℕ) : (g^t) a=(g^u) b ↔ (h^t) a=(h^u) b := by
  rcases le_total u t with le|le
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [pow_add,pow_add,Perm.mul_apply,Perm.mul_apply,(g^u).injective.eq_iff,
      (h^u).injective.eq_iff,hit eq ha hb]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_add,Perm.mul_apply,Perm.mul_apply,(g^t).injective.eq_iff,
    (h^t).injective.eq_iff,eq_comm,eq_comm (a:=a)]
  exact hit eq hb ha l

end
end DFA.Frame

/-! A partial matching of the marked orbits suffices. Extend it through
the generators, then through products. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Finset
variable {E : Type} [Fintype E] {S : Finset E} {g h : Perm E} {x y : E}

omit [Fintype E] in
def Linked (S : Finset E) (g h : Perm E) (x y : E) :=
  ∃ a ∈ S, ∃ t : ℕ, (g^t) a=x ∧ (h^t) a=y

omit [Fintype E] in
lemma Linked.symm (l : Linked S g h x y) : Linked S h g y x := by
  obtain ⟨a,ha,t,rfl,rfl⟩ := l
  exact ⟨a,ha,t,rfl,rfl⟩

lemma Linked.unique (eq : record S g=record S h) {z : E}
    (l : Linked S g h x y) (r : Linked S g h x z) : y=z := by
  obtain ⟨a,ha,t,s,rfl⟩ := l
  obtain ⟨b,hb,u,r,rfl⟩ := r
  exact (common_hit eq ha hb t u).mp (s.trans r.symm)

variable [DecidableEq E]

lemma system_induction {P : (Perm E → Perm E) → Prop} (one : P 1)
    (mul : ∀ a b, P a → P b → P (a*b))
    (gen : ∀ t (c : allowed S), P (pointwise t c)) (z : system S) : P z.val := by
  have both {u} (hu : u ∈ system S) : P u ∧ P u⁻¹ := by
    induction hu using Subgroup.closure_induction with
    | mem f hf =>
      obtain ⟨t,c,rfl⟩ := hf
      refine ⟨gen t c,?_⟩
      have e : (pointwise t c)⁻¹ = pointwise t c⁻¹ := (map_inv (Mixed.diag (Perm E) t) c.val).symm
      rw [e]; exact gen t c⁻¹
    | one => exact ⟨one,by rw [inv_one]; exact one⟩
    | mul a b _ _ ia ib =>
      rw [mul_inv_rev]
      exact ⟨mul _ _ ia.1 ib.1,mul _ _ ib.2 ia.2⟩
    | inv a _ ia => exact ⟨ia.2,by rw [inv_inv]; exact ia.1⟩
  exact (both z.property).1

lemma fixed_step {t : ℕ} {c : allowed S}
    (off : ∀ a ∈ S, (g^t) a ≠ x) : pointwise t c g x=x := by
  apply not_mem_support.mp
  change x ∉ (g^t*c.val*(g^t)⁻¹).support
  rw [support_conj]
  intro hx
  obtain ⟨a,ha,e⟩ := mem_map.mp hx
  exact off a (c.property.2 ha) e

lemma fixed_outside (off : ∀ t : ℕ, ∀ a ∈ S, (g^t) a ≠ x) (z : system S) :
    z.val g x=x := by
  refine system_induction (P:=fun u => u g x=x) rfl ?_ (fun t _ => fixed_step (off t)) z
  intro a b ha hb
  rw [Pi.mul_apply,Perm.mul_apply,hb,ha]

lemma carry_one (eq : record S g=record S h) (l : Linked S g h x y)
    (t : ℕ) (c : allowed S) : Linked S g h (pointwise t c g x) (pointwise t c h y) := by
  by_cases hit : ∃ a ∈ S, (g^t) a=x
  · obtain ⟨a,ha,rfl⟩ := hit
    have e := l.unique eq (show Linked S g h _ ((h^t) a) from ⟨a,ha,t,rfl,rfl⟩)
    rw [e]
    have hz := (isInvariant_of_support_le c.property.2 a).mp ha
    refine ⟨c.val a,hz,t,?_,?_⟩
    · change _ = (g^t*c.val*(g^t)⁻¹) ((g^t) a)
      rw [Perm.mul_apply,Perm.inv_apply_self,Perm.mul_apply]
    change _ = (h^t*c.val*(h^t)⁻¹) ((h^t) a)
    rw [Perm.mul_apply,Perm.inv_apply_self,Perm.mul_apply]
  push_neg at hit
  have miss (a) (ha : a∈S) (e : (h^t) a=y) : False :=
    hit a ha (l.symm.unique eq.symm ⟨a,ha,t,e,rfl⟩).symm
  rw [fixed_step hit,fixed_step miss]
  exact l

theorem carry (eq : record S g=record S h) (z : system S) :
    ∀ x y, Linked S g h x y → Linked S g h (z.val g x) (z.val h y) := by
  apply system_induction (P:=fun u => ∀ x y, Linked S g h x y → Linked S g h (u g x) (u h y))
  · exact fun _ _ l => l
  · intro a b ha hb x y l
    exact ha _ _ (hb x y l)
  exact fun t c _ _ l => carry_one eq l t c

end
end DFA.Frame

/-! Each record requires just one permutation for encoding an element
of the system. With eight names, at most (k+1)^72 records occur. -/
namespace DFA.Frame
noncomputable section
open Classical Equiv Perm Finset
variable {E : Type} [Fintype E] [DecidableEq E] {S : Finset E} {g h : Perm E}

theorem determine (eq : record S g=record S h) (u v : system S) (agree : u.val h=v.val h) :
    u.val g=v.val g := by
  apply Equiv.ext
  intro x
  by_cases active : ∃ t : ℕ, ∃ a ∈ S, (g^t) a=x
  · obtain ⟨t,a,ha,rfl⟩ := active
    have l : Linked S g h ((g^t) a) ((h^t) a) := ⟨a,ha,t,rfl,rfl⟩
    have left := (carry eq u _ _ l).symm
    rw [agree] at left
    exact left.unique eq.symm (carry eq v _ _ l).symm
  push_neg at active
  rw [fixed_outside active u,fixed_outside active v]

def exampleOf (S : Finset E) (c : Code S) : Perm E :=
  if ok : ∃ g, record S g=c then ok.choose else 1

lemma example_record (S : Finset E) (g : Perm E) :
    record S (exampleOf S (record S g))=record S g := by
  have ok : ∃ h, record S h=record S g := ⟨g,rfl⟩
  rw [exampleOf,dif_pos ok]
  exact ok.choose_spec

theorem store_all (S : Finset E) :
    Fintype.card (system S) ≤ Fintype.card (Code S → Perm E) := by
  let save := fun u : system S => fun k : Code S => u.val (exampleOf S k)
  apply Fintype.card_le_of_injective save
  intro u v eq
  apply Subtype.ext
  funext g
  exact determine (example_record S g).symm u v (congrFun eq (record S g))

def logBound (k : ℕ) := k*k*(k+1)^72

lemma card_records (size : S.card=8) : Fintype.card (Code S) = (Fintype.card E+1)^72 := by
  simp only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,size]
  rw [← pow_mul,← pow_add]

lemma pack_bound {K X : Type} [Fintype K] [DecidableEq K] [Fintype X] {a r m : ℕ}
    (enc : a ≤ Fintype.card (K → X)) (card : Fintype.card K=m)
    (le : Fintype.card X ≤ 2^r) : a ≤ 2^(r*m) := by
  rw [Fintype.card_fun,card] at enc
  rw [pow_mul]
  exact enc.trans (Nat.pow_le_pow_left le m)

lemma one_cost : Fintype.card (Perm E) ≤ 2^(Fintype.card E*Fintype.card E) := by
  exact pack_bound (K:=E) (X:=E) (Fintype.card_le_of_injective (fun p : Perm E => (p : E → E))
    (fun _ _ h => Equiv.ext (congrFun h))) rfl Nat.lt_two_pow_self.le

theorem log_bound (size : S.card=8) :
    Fintype.card (system S) ≤ 2^logBound (Fintype.card E) :=
  pack_bound (store_all S) (card_records size) one_cost

end
end DFA.Frame
