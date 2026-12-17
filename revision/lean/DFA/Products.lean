import DFA.Mixing
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Signed words, simultaneous projections, and product diameter
-/

/-! Consecutive subgroups in a window. -/
namespace DFA.Sampling
noncomputable section
open Finset Classical Entropy
variable {G : Type} [Group G] [Fintype G]

def chunk (H : ℕ → Subgroup G) (s l : ℕ) : Set G :=
  {g | ∃ i < l, g ∈ H (s+i)}

end
end DFA.Sampling

/-! Signed short words. The alphabet is a set of possible values.
Only lengths and projections matter here. -/
namespace DFA.Sampling
noncomputable section
open Classical
variable {G H : Type} [Group G] [Group H] {S : Set G} {n m : ℕ} {x y : G}

def Cost (S : Set G) (n : ℕ) (x : G) : Prop :=
  ∃ w : List G, w.prod = x ∧ w.length ≤ n ∧ ∀ t ∈ w, t ∈ S ∨ t⁻¹ ∈ S

lemma Cost.weaken (h : Cost S n x) (le : n ≤ m) : Cost S m x := by
  obtain ⟨w,eq,len,hw⟩ := h
  exact ⟨w,eq,len.trans le,hw⟩

lemma Cost.one (S : Set G) (n : ℕ) : Cost S n 1 :=
  ⟨[],rfl,Nat.zero_le _,by simp⟩

lemma Cost.letter (h : x ∈ S) : Cost S 1 x :=
  ⟨[x],by simp,le_rfl,by simp [h]⟩

lemma Cost.mul (h : Cost S n x) (l : Cost S m y) : Cost S (n+m) (x*y) := by
  obtain ⟨u,rfl,lu,hu⟩ := h
  obtain ⟨v,rfl,lv,hv⟩ := l
  refine ⟨u++v,List.prod_append,by rw [List.length_append]; omega,?_⟩
  exact fun t ht => (List.mem_append.mp ht).elim (hu t) (hv t)

lemma Cost.inv (h : Cost S n x) : Cost S n x⁻¹ := by
  obtain ⟨u,rfl,lu,hu⟩ := h
  refine ⟨_,(List.prod_inv_reverse u).symm,by simpa using lu,?_⟩
  intro t ht
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
  simpa only [inv_inv] using (hu g hg).symm

lemma Cost.conjugate (h : Cost S n x) (k : Cost S m y) :
    Cost S (2*n+m) (x*y*x⁻¹) :=
  ((h.mul k).mul h.inv).weaken (by omega)

lemma Cost.project (h : Cost S n x) (π : G →* H) : Cost (π '' S) n (π x) := by
  obtain ⟨u,rfl,lu,hu⟩ := h
  refine ⟨u.map π,(π.map_list_prod u).symm,by simpa using lu,?_⟩
  intro t ht
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
  rcases hu g hg with h|h
  · exact .inl ⟨g,h,rfl⟩
  · exact .inr ⟨g⁻¹,h,map_inv _ _⟩

lemma short_iff (x : G) : x ∈ Subgroup.closure S ↔ ∃ n, Cost S n x := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem z hz => exact ⟨1,Cost.letter hz⟩
    | one => exact ⟨0,Cost.one _ _⟩
    | mul _ _ _ _ h k =>
      obtain ⟨i,hi⟩ := h
      obtain ⟨j,hj⟩ := k
      exact ⟨i+j,hi.mul hj⟩
    | inv _ _ h =>
      obtain ⟨i,hi⟩ := h
      exact ⟨i,hi.inv⟩
  · rintro ⟨_,w,rfl,len,hw⟩
    clear len
    induction w with
    | nil => exact (Subgroup.closure S).one_mem
    | cons z w ih =>
      rw [List.prod_cons]
      apply (Subgroup.closure S).mul_mem _ (ih fun t ht => hw t (List.mem_cons_of_mem _ ht))
      rcases hw z List.mem_cons_self with h|h
      · exact Subgroup.subset_closure h
      · simpa only [inv_inv] using (Subgroup.closure S).inv_mem (Subgroup.subset_closure h)

/-- A bounded lift from any set of generators which has bounded lifts. -/
lemma lift_cost {U : Set H} {d : ℕ} {z : H} (h : Cost U n z) (π : G →* H)
    (V : Subgroup G)
    (lift : ∀ t ∈ U, ∃ v ∈ V, Cost S d v ∧ π v = t) :
    ∃ v ∈ V, Cost S (n*d) v ∧ π v = z := by
  obtain ⟨u,rfl,len,hu⟩ := h
  suffices ∃ v ∈ V, Cost S (u.length*d) v ∧ π v = u.prod by
    obtain ⟨v,hv,cv,pv⟩ := this
    exact ⟨v,hv,cv.weaken (Nat.mul_le_mul_right _ len),pv⟩
  clear len
  induction u with
  | nil => exact ⟨1,V.one_mem,Cost.one _ _,map_one π⟩
  | cons g u ih =>
    have one : ∃ v ∈ V, Cost S d v ∧ π v = g := by
      rcases hu g List.mem_cons_self with h|h
      · exact lift g h
      obtain ⟨v,hv,cv,pv⟩ := lift _ h
      exact ⟨v⁻¹,V.inv_mem hv,cv.inv,by rw [map_inv,pv,inv_inv]⟩
    obtain ⟨v,hv,cv,pv⟩ := one
    obtain ⟨w,hw,cw,pw⟩ := ih fun z hz => hu z (List.mem_cons_of_mem _ hz)
    refine ⟨v*w,V.mul_mem hv hw,(cv.mul cw).weaken ?_,by rw [map_mul,pv,pw,List.prod_cons]⟩
    rw [List.length_cons,Nat.succ_mul,add_comm]

lemma lift_one (π : G →* H) {z : H} (h : Cost (π '' S) n z) :
    ∃ x, Cost S n x ∧ π x = z := by
  have l (t : H) (ht : t ∈ π '' S) : ∃ v ∈ (⊤ : Subgroup G), Cost S 1 v ∧ π v = t := by
    obtain ⟨v,hv,rfl⟩ := ht
    exact ⟨v,Subgroup.mem_top _,Cost.letter hv,rfl⟩
  obtain ⟨v,_,cv,pv⟩ := lift_cost h π _ l
  exact ⟨v,by simpa using cv,pv⟩

end
end DFA.Sampling

/-! Compress a separation of two factors. Conjugating one child of
a commutator then lets two separations be used at once. -/
namespace DFA.Sampling
noncomputable section
open Classical

variable {G H K : Type} [Group G] [Group H] [Group K]
variable {S : Set G} {d : ℕ}

lemma representatives (π : G →* H) (diam : Diameter (π '' S) d) :
    ∃ f : H → G, f 1 = 1 ∧ ∀ z, Cost S d (f z) ∧ π (f z) = z := by
  have aux (z : H) : ∃ x, (z=1 → x=1) ∧ Cost S d x ∧ π x=z := by
    by_cases h : z=1
    · exact ⟨1,fun _ => rfl,Cost.one _ _,(map_one _).trans h.symm⟩
    obtain ⟨x,hx,px⟩ := lift_one π (diam z)
    exact ⟨x,fun he => (h he).elim,hx,px⟩
  choose f hf cf pf using aux
  exact ⟨f,hf 1 rfl,fun z => ⟨cf z,pf z⟩⟩

theorem distinguish (π : G →* H) (φ : G →* K) (diam : Diameter (π '' S) d)
    (diff : ∃ x ∈ Subgroup.closure S, π x = 1 ∧ φ x ≠ 1) :
    ∃ x, Cost S (2*d+1) x ∧ π x = 1 ∧ φ x ≠ 1 := by
  obtain ⟨f,f1,hf⟩ := representatives π diam
  by_contra! short
  have compress (w : List G) (hw : ∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) :
      φ w.prod = φ (f (π w.prod)) := by
    induction w with
    | nil => simp [f1]
    | cons t w ih =>
      have ct : Cost S 1 t := by
        rcases hw t List.mem_cons_self with h|h
        · exact Cost.letter h
        · simpa only [inv_inv] using (Cost.letter h).inv
      obtain ⟨c₁,p₁⟩ := hf (π w.prod)
      obtain ⟨c₂,p₂⟩ := hf (π (t*w.prod))
      have q := short _ (((ct.mul c₁).mul c₂.inv).weaken (by omega)) (by
        rw [map_mul,map_inv,map_mul,p₁,p₂,map_mul π,mul_inv_cancel])
      rw [map_mul φ,map_inv,mul_inv_eq_one,map_mul φ] at q
      rw [List.prod_cons,map_mul φ,ih fun x hx => hw x (List.mem_cons_of_mem _ hx)]
      exact q
  obtain ⟨z,hz,pz,nz⟩ := diff
  obtain ⟨_,w,rfl,_,hw⟩ := (short_iff _).mp hz
  apply nz
  rw [compress w hw,pz,f1,map_one]

def conjugates (v : G) : Set G := {z | ∃ t, t*v*t⁻¹=z}
def ClassDiameter (G : Type) [Group G] (d : ℕ) : Prop :=
  ∀ v : G, v ≠ 1 → Diameter (conjugates v) d
def Nonabelian (G : Type) [Group G] : Prop := ∃ a b : G, ¬Commute a b

lemma centralizes {x : G} (diam : Diameter S d) (comm : ∀ v ∈ S, Commute x v) :
    ∀ y, Commute x y := by
  intro y
  obtain ⟨w,rfl,len,h⟩ := diam y
  clear len
  induction w with
  | nil => exact Commute.one_right _
  | cons v w ih =>
    have cv : Commute x v := by
      rcases h v List.mem_cons_self with l|l
      · exact comm v l
      · simpa only [inv_inv] using (comm _ l).inv_right
    exact cv.mul_right (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

def bracket (x y : G) := (y*x)⁻¹*(x*y)

lemma bracket_eq (x y : G) : bracket x y = 1 ↔ Commute x y := by
  rw [bracket,inv_mul_eq_one,eq_comm]
  rfl

lemma bracket_map (π : G →* H) (x y : G) :
    π (bracket x y) = bracket (π x) (π y) := by simp [bracket]

lemma cost_bracket {x y : G} {m n : ℕ} (h : Cost S m x) (k : Cost S n y) :
    Cost S (2*m+2*n) (bracket x y) :=
  ((k.mul h).inv.mul (h.mul k)).weaken (by omega)

lemma conjugate_noncommuting (cd : ClassDiameter G d) (nonab : Nonabelian G)
    {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ t : G, bracket x (t*y*t⁻¹) ≠ 1 := by
  by_contra! bad
  have all : ∀ z, Commute x z := by
    apply centralizes (cd y hy)
    rintro _ ⟨t,rfl⟩
    exact (bracket_eq _ _).mp (bad t)
  obtain ⟨a,b,ne⟩ := nonab
  apply ne
  apply centralizes (cd x hx)
  rintro _ ⟨t,rfl⟩
  rw [← (all t).eq,mul_assoc,mul_inv_cancel,mul_one]
  exact (all a).symm

end
end DFA.Sampling

/-! Isolating a nonidentity element at one coordinate by a balanced
commutator tree. The coordinate groups may all be different. -/
namespace DFA.Sampling
noncomputable section
open Classical Finset

lemma halve {I : Type} {n : ℕ} (s : Finset I) (hs : s.card ≤ 2^(n+1)) :
    ∃ t ⊆ s, t.card ≤ 2^n ∧ (s \ t).card ≤ 2^n := by
  obtain ⟨t,ts,ht⟩ := exists_subset_card_eq (min_le_right (2^n) s.card)
  have he := card_sdiff_add_card_eq_card ts
  rw [pow_succ] at hs
  exact ⟨t,ts,by omega,by omega⟩

variable {I G : Type} [Group G] {Q : I → Type} [∀ i, Group (Q i)]
variable {S : Set G} {π : ∀ i, G →* Q i} {d : ℕ}

/-- Distinct coordinates can be separated in either direction. -/
structure Marking (S : Set G) (π : ∀ i, G →* Q i) (d : ℕ) : Prop where
  diam : ∀ i, Diameter (π i '' S) d
  cls : ∀ i, ClassDiameter (Q i) d
  nonab : ∀ i, Nonabelian (Q i)
  separate : ∀ i j : I, i ≠ j → ∃ x ∈ Subgroup.closure S, π j x = 1 ∧ π i x ≠ 1

def Isolates (π : ∀ i, G →* Q i) (i : I) (s : Finset I) (x : G) : Prop :=
  π i x ≠ 1 ∧ ∀ j ∈ s, π j x = 1

lemma Marking.single (h : Marking S π d) (i : I) (s : Finset I)
    (hi : i ∉ s) (hs : s.card ≤ 1) :
    ∃ x, Cost S (2*d+1) x ∧ Isolates π i s x := by
  by_cases ne : s.Nonempty
  · obtain ⟨j,hj⟩ := ne
    have ij : i ≠ j := fun e => hi (e.symm ▸ hj)
    obtain ⟨x,cx,kj,ni⟩ := distinguish (π j) (π i) (h.diam j) (h.separate _ _ ij)
    exact ⟨x,cx,ni,fun z hz => by rw [card_le_one_iff.mp hs hz hj]; exact kj⟩
  obtain ⟨a,b,hb⟩ := h.nonab i
  have na : a ≠ 1 := fun e => hb (e.symm ▸ Commute.one_left b)
  obtain ⟨x,cx,px⟩ := lift_one (π i) (h.diam i a)
  exact ⟨x,cx.weaken (by omega),px ▸ na,fun z hz => (ne ⟨z,hz⟩).elim⟩

lemma Marking.combine (h : Marking S π d) (i : I) {x y : G} {m n : ℕ}
    {s t : Finset I} (cx : Cost S m x) (cy : Cost S n y)
    (hx : Isolates π i s x) (hy : Isolates π i t y) :
    ∃ z, Cost S (2*m+2*(2*d+n)) z ∧ Isolates π i (s ∪ t) z := by
  obtain ⟨a,ha⟩ := conjugate_noncommuting (h.cls i) (h.nonab i) hx.1 hy.1
  obtain ⟨g,cg,pg⟩ := lift_one (π i) (h.diam i a)
  refine ⟨_,cost_bracket cx (cg.conjugate cy),?_,?_⟩
  · rwa [bracket_map,map_mul,map_inv,map_mul,pg]
  · intro j hj
    rw [bracket_map,bracket_eq]
    rcases mem_union.mp hj with hj|hj
    · rw [hx.2 _ hj]
      exact Commute.one_left _
    · rw [map_mul,map_inv,map_mul,hy.2 _ hj,mul_one,mul_inv_cancel]
      exact Commute.one_right _

lemma Marking.isolate (h : Marking S π d) (i : I) (n : ℕ) (s : Finset I)
    (hi : i ∉ s) (hs : s.card ≤ 2^n) :
    ∃ m x, m+2*d ≤ 4^n*(4*d+1) ∧ Cost S m x ∧ Isolates π i s x := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero] at hs
    obtain ⟨x,cx,hx⟩ := h.single i s hi hs
    exact ⟨_,x,by rw [pow_zero,one_mul]; omega,cx,hx⟩
  | succ n ih =>
    obtain ⟨t,ts,l,r⟩ := halve s hs
    obtain ⟨a,x,sa,cx,hx⟩ := ih (s \ t) (fun z => hi (sdiff_subset z)) r
    obtain ⟨b,y,sb,cy,hy⟩ := ih t (fun z => hi (ts z)) l
    obtain ⟨z,cz,hz⟩ := h.combine i cx cy hx hy
    rw [sdiff_union_of_subset ts] at hz
    refine ⟨_,z,?_,cz,hz⟩
    rw [pow_succ',mul_assoc]
    omega

lemma power_bound (n : ℕ) : 4^Nat.clog 2 n ≤ 4*(n+1)^2 := by
  have h : 2^Nat.clog 2 n ≤ 2*(n+1) := by
    by_cases large : 1 < n
    · have p := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) large
      have e : Nat.clog 2 n ≤ (Nat.clog 2 n).pred+1 := by
        rw [Nat.pred_eq_sub_one]
        omega
      apply (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans
      rw [pow_succ]
      omega
    · rw [Nat.clog_of_right_le_one (by omega : n ≤ 1),pow_zero]
      omega
  calc
    _ = (2^Nat.clog 2 n)^2 := by
      rw [show 4=(2:ℕ)^2 by decide,← pow_mul,Nat.mul_comm, pow_mul]
    _ ≤ (2*(n+1))^2 := Nat.pow_le_pow_left h _
    _ = _ := by ring

end
end DFA.Sampling

/-! Polynomial signed diameter of a product with inequivalent markings.
Only explicit separation of the factors and two individual diameters
enter the estimates. -/
namespace DFA.Sampling
noncomputable section
open Classical Finset
variable {I G : Type} [Group G] {Q : I → Type} [∀ i, Group (Q i)]
variable {S : Set G} {π : ∀ i, G →* Q i} {d : ℕ}

def quietAt (π : ∀ i, G →* Q i) (s : Finset I) : Subgroup G where
  carrier := {x | ∀ i ∈ s, π i x = 1}
  one_mem' := fun _ _ => map_one _
  mul_mem' := by
    intro x y hx hy i hi
    rw [map_mul,hx _ hi,hy _ hi,one_mul]
  inv_mem' := by
    intro x hx i hi
    rw [map_inv,hx _ hi,inv_one]

def unitCost (r d : ℕ) := d * (2*d + 4*(r+1)^2*(4*d+1))
def productCost (r d : ℕ) := r * unitCost r d

lemma Marking.target (h : Marking S π d) (i : I) (t : Q i)
    (s : Finset I) (hi : i ∉ s) (r : ℕ) (hr : s.card ≤ r) :
    ∃ z ∈ quietAt π s, Cost S (unitCost r d) z ∧ π i z = t := by
  obtain ⟨m,x,small,cx,hx⟩ := h.isolate i (Nat.clog 2 r) s hi
    (hr.trans (Nat.le_pow_clog (by decide) _))
  have mc : m ≤ 4*(r+1)^2*(4*d+1) :=
    (Nat.le_add_right _ _).trans (small.trans (Nat.mul_le_mul_right _ (power_bound r)))
  apply lift_cost (d:=2*d + 4*(r+1)^2*(4*d+1)) (h.cls i (π i x) hx.1 t) (π i)
  rintro _ ⟨y,rfl⟩
  obtain ⟨g,cg,pg⟩ := lift_one (π i) (h.diam i y)
  refine ⟨g*x*g⁻¹,?_,cg.conjugate (cx.weaken mc),by rw [map_mul,map_inv,map_mul,pg]⟩
  intro j hj
  rw [map_mul,map_inv,map_mul,hx.2 _ hj,mul_one,mul_inv_cancel]

lemma Marking.prescribe (h : Marking S π d) (t : ∀ i, Q i) (s : Finset I)
    (r : ℕ) (hr : s.card ≤ r) :
    ∃ z, Cost S (s.card*unitCost r d) z ∧ ∀ i ∈ s, π i z = t i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,Cost.one _ _,by simp⟩
  | @insert i s hi ih =>
    rw [card_insert_of_not_mem hi] at hr
    obtain ⟨v,cv,hv⟩ := ih (by omega)
    obtain ⟨z,hz,cz,pz⟩ := h.target i ((π i v)⁻¹ * t i) s hi r (by omega)
    refine ⟨v*z,(cv.mul cz).weaken ?_,?_⟩
    · rw [card_insert_of_not_mem hi,Nat.succ_mul]
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [map_mul,pz,mul_inv_cancel_left]
      · rw [map_mul,hv j hj,hz j hj,mul_one]

theorem simultaneous [Fintype I] (h : Marking S π d) (t : ∀ i, Q i) :
    ∃ z, Cost S (productCost (Fintype.card I) d) z ∧ ∀ i, π i z = t i := by
  obtain ⟨z,cz,hz⟩ := h.prescribe t univ (Fintype.card I) (card_univ.le)
  rw [card_univ] at cz
  exact ⟨z,cz,fun i => hz i (mem_univ _)⟩

theorem product_diameter [Fintype I] (h : Marking S π d)
    (faithful : ∀ x y, (∀ i, π i x = π i y) → x = y) :
    Diameter S (productCost (Fintype.card I) d) := by
  intro x
  obtain ⟨z,cz,hz⟩ := simultaneous h (fun i => π i x)
  exact faithful z x hz ▸ cz

end
end DFA.Sampling

/-! A generating set has diameter at most the group order. In a finite
simple group this applies to each nontrivial conjugacy class. -/
namespace DFA.Sampling
noncomputable section
open Classical Finset
variable {G : Type} [Group G] {S : Set G} {n m : ℕ}

lemma Diameter.weaken (diam : Diameter S n) (le : n ≤ m) : Diameter S m :=
  fun y => Cost.weaken (diam y) le

lemma Diameter.generates (diam : Diameter S n) : Subgroup.closure S = ⊤ := by
  apply top_unique
  exact fun x _ => (short_iff x).mpr ⟨_,diam x⟩

lemma stable_ball (gen : Subgroup.closure S = ⊤) (n : ℕ)
    (stop : ∀ y, Cost S (n+1) y → Cost S n y) : Diameter S n := by
  intro y
  have hy : y ∈ Subgroup.closure S := by rw [gen]; exact Subgroup.mem_top _
  obtain ⟨_,w,rfl,len,hw⟩ := (short_iff _).mp hy
  clear len hy
  induction w with
  | nil => exact Cost.one _ _
  | cons t w ih =>
    have h : Cost S 1 t := by
      rcases hw t List.mem_cons_self with h|h
      · exact Cost.letter h
      · simpa only [inv_inv] using (Cost.letter h).inv
    have k : Cost S n w.prod := ih fun z hz => hw z (List.mem_cons_of_mem _ hz)
    apply stop
    rw [List.prod_cons]
    exact (h.mul k).weaken (by omega)

variable [Fintype G]

def ball (S : Set G) (n : ℕ) := univ.filter (Cost S n)

lemma ball_growth (gen : Subgroup.closure S = ⊤) (n : ℕ) :
    Diameter S n ∨ n < (ball S n).card := by
  induction n with
  | zero => exact .inr (card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,Cost.one S 0⟩⟩)
  | succ n ih =>
    rcases ih with done|large
    · exact .inl (done.weaken (by omega))
    by_cases stop : ∀ y, Cost S (n+1) y → Cost S n y
    · exact .inl ((stable_ball gen n stop).weaken (by omega))
    push_neg at stop
    obtain ⟨y,hy,miss⟩ := stop
    have strict : ball S n ⊂ ball S (n+1) := by
      refine ⟨?_,?_⟩
      · intro z h
        obtain ⟨hu,hz⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hu,Cost.weaken hz (by omega)⟩
      · intro h
        exact miss (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ y,hy⟩))).2
    have := card_lt_card strict
    omega

lemma finite_diameter (gen : Subgroup.closure S = ⊤) : Diameter S (Fintype.card G) := by
  rcases ball_growth gen (Fintype.card G) with done|bad
  · exact done
  exact (not_lt_of_ge (card_le_univ _) bad).elim

omit [Fintype G] in
lemma class_generates [IsSimpleGroup G] (v : G) (hv : v ≠ 1) :
    Subgroup.closure (conjugates v) = ⊤ := by
  have ident : conjugates v = Group.conjugatesOfSet {v} := by
    ext z
    simp only [conjugates,Group.conjugatesOfSet,Set.mem_iUnion,Set.mem_singleton_iff,
      exists_eq_left,Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨v,rfl,(isConj_iff (a:=v) (b:=z)).mpr h⟩
    · rintro ⟨_,rfl,h⟩
      exact isConj_iff.mp h
  rw [ident]
  change Subgroup.normalClosure {v} = ⊤
  rcases (Subgroup.normalClosure_normal (s:={v})).eq_bot_or_eq_top with h|h
  · have mem : v ∈ Subgroup.normalClosure {v} := Subgroup.subset_normalClosure (Set.mem_singleton v)
    rw [h,Subgroup.mem_bot] at mem
    exact (hv mem).elim
  · exact h

theorem simple_diameter [IsSimpleGroup G] : ClassDiameter G (Fintype.card G) :=
  fun v hv => finite_diameter (class_generates v hv)

end
end DFA.Sampling

/-! Marking a product of finite nonabelian simple groups.
A kernel containment between two epimorphisms would give a
marking-preserving isomorphism of their targets. -/
namespace DFA.Sampling
noncomputable section
open Classical
variable {G H K : Type} [Group G] [Group H] [Group K]

lemma simple_injective [IsSimpleGroup H] [Nontrivial K] (f : H →* K)
    (surj : Function.Surjective f) : Function.Injective f := by
  apply (MonoidHom.ker_eq_bot_iff f).mp
  rcases (show f.ker.Normal from inferInstance).eq_bot_or_eq_top with h|h
  · exact h
  obtain ⟨y,ne⟩ := exists_ne (1:K)
  obtain ⟨x,rfl⟩ := surj y
  apply (ne _).elim
  exact MonoidHom.mem_ker.mp (show x ∈ f.ker from h.symm ▸ Subgroup.mem_top _)

lemma factor_equiv [IsSimpleGroup H] [Nontrivial K] (π : G →* H) (φ : G →* K)
    (p : Function.Surjective π) (q : Function.Surjective φ) (incl : π.ker ≤ φ.ker) :
    ∃ e : H ≃* K, ∀ x, e (π x) = φ x := by
  let f := π.liftOfRightInverseAux (Function.surjInv p) (Function.rightInverse_surjInv p) φ incl
  have eq (x) : f (π x) = φ x := MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨z,rfl⟩ := q y
    exact ⟨π z,eq z⟩
  exact ⟨MulEquiv.ofBijective f ⟨simple_injective _ onto,onto⟩,eq⟩

lemma image_onto {d : ℕ} {S : Set G} (π : G →* H) (p : Diameter (π '' S) d) :
    Function.Surjective (π.restrict (Subgroup.closure S)) := by
  intro t
  obtain ⟨x,hx,px⟩ := lift_one π (p t)
  exact ⟨⟨x,(short_iff _).mpr ⟨_,hx⟩⟩,px⟩

lemma marked_separation [IsSimpleGroup H] [Nontrivial K]
    {d : ℕ} {S : Set G} (π : G →* H) (φ : G →* K)
    (p : Diameter (π '' S) d) (q : Diameter (φ '' S) d)
    (diff : ¬ ∃ e : H ≃* K, ∀ s ∈ S, e (π s) = φ s) :
    ∃ x ∈ Subgroup.closure S, π x=1 ∧ φ x≠1 := by
  by_contra! bad
  let L := Subgroup.closure S
  have incl : (π.restrict L).ker ≤ (φ.restrict L).ker :=
    fun z h => MonoidHom.mem_ker.mpr (bad z z.property (MonoidHom.mem_ker.mp h))
  obtain ⟨e,he⟩ := factor_equiv _ _ (image_onto _ p) (image_onto _ q) incl
  exact diff ⟨e,fun s hs => he ⟨s,Subgroup.subset_closure hs⟩⟩

variable {I : Type} {Q : I → Type} [∀ i, Group (Q i)]
  [∀ i, IsSimpleGroup (Q i)] {S : Set G} {π : ∀ i, G →* Q i} {d : ℕ}

theorem simple_marking
    (hg : ∀ i, Diameter (π i '' S) d) (hc : ∀ i, ClassDiameter (Q i) d)
    (ha : ∀ i, Nonabelian (Q i))
    (neq : ∀ i j : I, i ≠ j → ¬ ∃ e : Q j ≃* Q i, ∀ s ∈ S, e (π j s) = π i s) :
    Marking S π d :=
  ⟨hg,hc,ha,fun i j h => marked_separation _ _ (hg j) (hg i) (neq _ _ h)⟩

theorem bounded_marking [∀ i, Fintype (Q i)]
    (hg : ∀ i, Subgroup.closure (π i '' S) = ⊤)
    (hc : ∀ i, Fintype.card (Q i) ≤ d)
    (ha : ∀ i, Nonabelian (Q i))
    (neq : ∀ i j : I, i ≠ j → ¬ ∃ e : Q j ≃* Q i, ∀ s ∈ S, e (π j s) = π i s) :
    Marking S π d :=
  simple_marking (fun i => (finite_diameter (hg i)).weaken (hc i))
    (fun i v hv => (simple_diameter v hv).weaken (hc i)) ha neq

end
end DFA.Sampling
