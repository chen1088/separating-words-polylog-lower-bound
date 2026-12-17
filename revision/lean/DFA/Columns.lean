import DFA.Tests

/-!
# Local parameters, public coefficients, and reading a block
-/

/-! Public inputs for the avoiding branch. A slot contains one permitted
letter, its inverse, or identity. A function used in a probe may only see
one slot. Its output must be in the same small alphabet. -/
namespace DFA.Rows
noncomputable section
open Classical Sampling
variable {G Y : Type} [Group G] {S : Set G} {Z : Set (Y → G)} {d n : ℕ}

def enabled (S : Set G) : Set G := {z | z=1 ∨ z ∈ S ∨ z⁻¹ ∈ S}

lemma enabled_one (S : Set G) : (1 : G) ∈ enabled S := .inl rfl

lemma enabled_mem {x : G} (h : x ∈ S) : x ∈ enabled S := .inr (.inl h)

lemma ClosedTargets.enlarge (h : ClosedTargets S) : ClosedTargets (enabled S) := by
  rintro x (rfl|hp|hn)
  · exact ⟨1,enabled_one _,1,enabled_one _,by simp [bracket]⟩
  · obtain ⟨a,ha,b,hb,e⟩ := h x hp
    exact ⟨a,enabled_mem ha,b,enabled_mem hb,e⟩
  obtain ⟨a,ha,b,hb,e⟩ := h x⁻¹ hn
  refine ⟨b,enabled_mem hb,a,enabled_mem ha,?_⟩
  rw [← inv_inj,← e]
  simp only [bracket,mul_inv_rev,inv_inv,mul_assoc]

lemma power_enabled (sel : ∀ z ∈ S, z^n=z) (x : G) (h : x ∈ enabled S) : x^n=x := by
  rcases h with rfl|hp|hn
  · exact one_pow _
  · exact sel x hp
  apply inv_injective
  rw [← inv_pow,sel _ hn]

def Knobs (S : Set G) (Z : Set (Y → G)) : Set (Y → G) :=
  {f | (∀ y, f y ∈ enabled S) ∧
     ∃ t ∈ Z, ∀ u v, t u=t v → f u=f v}

lemma fixed_knob (hz : (1 : Y → G) ∈ Z) {x : G} (hx : x ∈ S) :
    (fun _ => x) ∈ Knobs S Z := ⟨fun _ => enabled_mem hx,1,hz,fun _ _ _ => rfl⟩

lemma knob_power (sel : ∀ z ∈ S, z^n=z) : ∀ f ∈ Knobs S Z, f^n=f := by
  intro f hf
  funext y
  rw [Pi.pow_apply]
  exact power_enabled sel _ (hf.1 y)

theorem knob_closed (h : ClosedTargets S) : ClosedTargets (Knobs S Z) := by
  have cl := h.enlarge
  let T := ↥(enabled S)
  choose a ha b hb e using (fun z : T => cl z.val z.property)
  rintro f ⟨hf,t,ht,eq⟩
  let z (y : Y) : T := ⟨f y,hf y⟩
  have same (u v) (w : t u=t v) : z u = z v := Subtype.ext (eq u v w)
  refine ⟨a ∘ z,⟨fun y => ha _,t,ht,fun u v w => congrArg a (same u v w)⟩,
    b ∘ z,⟨fun y => hb _,t,ht,fun u v w => congrArg b (same u v w)⟩,?_⟩
  exact funext fun y => e (z y)

def embedded (Y : Type) (G : Type) [Group G] : G →* (Y → G) where
  toFun z _ := z
  map_one' := rfl
  map_mul' _ _ := rfl

lemma constant_diameter (hz : (1 : Y → G) ∈ Z) (diam : Diameter S d) (x : G) :
    Cost (Knobs S Z) d (fun _ => x) := by
  apply (Cost.project (diam x) (embedded Y G)).mono
  rintro _ ⟨a,ha,rfl⟩
  exact fixed_knob hz ha

end
end DFA.Rows

/-! A known request as a list of public slots. A slot at a given
coordinate may be used anywhere, but each probe may see only one such
slot. No assumption is made on the number of possible requests. -/
namespace DFA.Rows
noncomputable section
open Classical Sampling Schedule
variable {G I Y : Type} [Group G] {S : Set G} {d : ℕ}

def Spells (S : Set G) (d : ℕ) (f : ℕ → G) (z : G) :=
  (∀ j<d, f j ∈ enabled S) ∧ product f d=z

lemma spells_of_cost {x : G} (h : Cost S d x) : ∃ f, Spells S d f x := by
  obtain ⟨w,rfl,le,hw⟩ := h
  let u := w ++ List.replicate (d-w.length) 1
  have len : u.length=d := by simp only [u,List.length_append,List.length_replicate]; omega
  let f (j : ℕ) := if hj : j < u.length then u[j] else 1
  have eq : (List.range d).map f = u := by
    apply List.ext_getElem
    · simp [len]
    intro i hi hu
    rw [List.getElem_map,List.getElem_range]
    simp only [f,dif_pos hu]
  refine ⟨f,?_,?_⟩
  · intro j hj
    have hm : f j ∈ u := eq ▸ List.mem_map_of_mem (List.mem_range.mpr hj)
    rcases List.mem_append.mp hm with a|b
    · exact Or.inr (hw _ a)
    · exact Or.inl (List.mem_replicate.mp b).2
  rw [product,eq]
  simp [u]

def public (d : ℕ) (f : I → ℕ → Y → G) : Set (Y → G) :=
  {t | t=1 ∨ ∃ i j, j < d ∧ t=f i j}

lemma one_public (d : ℕ) (f : I → ℕ → Y → G) : 1 ∈ public d f := .inl rfl

lemma public_read {f : I → ℕ → Y → G} {W : I → Y → G}
    (h : ∀ i y, Spells S d (fun j => f i j y) (W i y)) (i : I) :
    Cost (Knobs S (public d f)) d (W i) := by
  have eq : product (f i) d = W i := by
    funext y
    rw [product_at,(h i y).2]
  rw [← eq]
  have slot (j : ℕ) (hj : j<d) : Cost (Knobs S (public d f)) 1 (f i j) :=
    Cost.letter ⟨fun y => (h i y).1 j hj,f i j,.inr ⟨i,j,hj,rfl⟩,fun _ _ a => a⟩
  simpa only [Nat.mul_one] using cost_prod slot

lemma public_table (diam : Diameter S d) (W : I → Y → G) :
    ∃ f : I → ℕ → Y → G, (∀ i y, Spells S d (fun j => f i j y) (W i y)) ∧
        ∀ i j y t, W i y = W i t → f i j y=f i j t := by
  choose p hp using (fun x => spells_of_cost (diam x))
  exact ⟨fun i j y => p (W i y) j,fun i y => hp _,fun i j y t e => congrArg (fun x => p x j) e⟩

end
end DFA.Rows

/-! Compose single-coordinate gates over the group of functions on all
hidden responses. Gates on the index set are disjoint, so multiplying
them gives the desired function on the whole tuple. -/
namespace DFA.Rows
noncomputable section
open Classical Finset Sampling Control
variable {G I : Type} [Group G] {A : Set (I → G)} {S : Set G} {d m : ℕ}

def inclusion (G : Type) [Group G] (i : I) : G →* (I → G) where
  toFun := single i
  map_one' := by funext j; simp [single]
  map_mul' u v := by funext j; simp only [Pi.mul_apply,single]; split <;> simp

lemma one_slot (h : ∀ i, ∀ z ∈ S, Cost A m (single i z)) (i : I) {x : G}
    (hx : Cost S d x) : Cost A (d*m) (single i x) := by
  apply Cost.bind (hx.project (inclusion G i))
  rintro _ ⟨a,ha,rfl⟩
  exact h i a ha

lemma build_slots (U : I → G) (h : ∀ i, Cost A d (single i (U i)))
    (s : Finset I) : Cost A (s.card*d) (fun i => if i ∈ s then U i else 1) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [not_mem_empty,↓reduceIte]
    exact Cost.one _ _
  | @insert i s hi ih =>
    have e : (fun j => if j ∈ insert i s then U j else 1) =
        single i (U i) * (fun j => if j ∈ s then U j else 1) := by
      funext j
      by_cases ne : i=j
      · subst j; simp [at_self,hi]
      simp [at_other ne,Ne.symm ne]
    rw [e,card_insert_of_not_mem hi,Nat.succ_mul,add_comm]
    exact (h i).mul ih

theorem assemble [Fintype I] (U : I → G) (h : ∀ i, Cost A d (single i (U i))) :
    Cost A (Fintype.card I*d) U := by
  simpa only [card_univ,mem_univ,↓reduceIte] using build_slots U h univ

def direct (F : (I → G) → I → G) (S : Set G) (c : ℕ → G) (n : ℕ) :=
  (Pi.evalMonoidHom (fun _ : Unit => I → G) ()) '' tests (fun _ => F) S c n

def gatePrice (h n : ℕ) := 4*(h+1)^2*n

variable {Y : Type} {Z : Set (Y → G)} {n : ℕ} {c : ℕ → G}

theorem named_slot [Fintype I] {F : (I → Y → G) → I → Y → G}
    (hf : Local F) (valid : ∀ g, Mixed.evaluate g c n=1) (pos : 0<n)
    (sel : ∀ z ∈ S, z^n=z) (closed : ClosedTargets S) (v : I)
    {z : Y → G} (hz : z ∈ Knobs S Z) :
    Cost (direct F (Knobs S Z) (fun i => fixed Y (c i)) n)
      (gatePrice (Fintype.card I) n) (single v z) := by
  have law (g : Y → G) : Mixed.evaluate g (fun i => fixed Y (c i)) n=1 := by
    funext y
    rw [eval_coord,valid,Pi.one_apply]
  have h := deterministic_gate (F:=fun _ : Unit => F) (fun _ => hf) law pos
    (knob_power sel) (knob_closed closed) v hz
  exact h.project (Pi.evalMonoidHom (fun _ : Unit => I → Y → G) ())

end
end DFA.Rows

/-! A signed expression in lifted letters. Every primitive has degree
zero, including the conjugates by the all-neutral letter. -/
namespace DFA.Inverting
noncomputable section
open Classical Sampling NormalWords
variable {G X : Type} [Group G] {a : X → G} {i : X} {n : ℕ} {z : G}

def ratios (a : X → G) : Set G := {u | ∃ x y, a x*(a y)⁻¹=u}

def balancedPairs (a : X → G) (i : X) : Set G :=
  ratios a ∪ (MulAut.conj (a i)) '' ratios a

lemma Cost_more (h : Cost (ratios a) n z) (i : X) :
    Cost (balancedPairs a i) n z := h.mono Set.subset_union_left

lemma Cost_base (h : Cost (ratios a) n z) (i : X) :
    Cost (balancedPairs a i) n (a i*z*(a i)⁻¹) :=
  (h.project (MulAut.conj (a i)).toMonoidHom).mono Set.subset_union_right

lemma ratios_symm (h : z ∈ ratios a) : z⁻¹ ∈ ratios a := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨y,x,by rw [mul_inv_rev,inv_inv]⟩

lemma pairs_symm (h : z ∈ balancedPairs a i) : z⁻¹ ∈ balancedPairs a i := by
  rcases h with e|⟨u,hu,rfl⟩
  · exact .inl (ratios_symm e)
  · exact .inr ⟨u⁻¹,ratios_symm hu,map_inv _ _⟩

def spellsBalanced (a : X → G) (n : ℕ) (z : G) :=
  ∃ w : Signed X, w.length ≤ n ∧ Zeros w=Ones w ∧ val (signs a) w = z

lemma pair_balanced (h : z ∈ balancedPairs a i) : spellsBalanced a 4 z := by
  rcases h with ⟨x,y,rfl⟩|⟨_,⟨x,y,rfl⟩,rfl⟩
  · exact ⟨[(x,false),(y,true)],by change 2 ≤ 4; decide,rfl,
      by simp [val_cons,signs]⟩
  · exact ⟨[(i,false),(x,false),(y,true),(i,true)],le_rfl,rfl,
      by simp [val_cons,signs,MulAut.conj_apply,mul_assoc]⟩

theorem balanced_cost (h : Cost (balancedPairs a i) n z) :
    spellsBalanced a (n*4) z := by
  obtain ⟨u,rfl,le,ok⟩ := h
  suffices spellsBalanced a (u.length*4) u.prod by
    obtain ⟨w,l,b,e⟩ := this
    exact ⟨w,l.trans (Nat.mul_le_mul_right _ le),b,e⟩
  clear le
  induction u with
  | nil => exact ⟨[],le_rfl,rfl,rfl⟩
  | cons t u ih =>
    have ht : t ∈ balancedPairs a i := by
      rcases ok t List.mem_cons_self with ht|ht
      · exact ht
      · simpa only [inv_inv] using pairs_symm ht
    obtain ⟨w,lw,bw,ew⟩ := pair_balanced ht
    obtain ⟨v,lv,bv,ev⟩ := ih fun t ht => ok t (List.mem_cons_of_mem _ ht)
    refine ⟨w++v,?_,?_,by rw [val_append,ew,ev,List.prod_cons]⟩
    · rw [List.length_append,List.length_cons]
      omega
    · simp only [Zeros,Ones,List.countP_append] at bw bv ⊢
      rw [bw,bv]

end
end DFA.Inverting

/-! Two reads. The first has arbitrary outputs on the other coordinates.
The second has identity there. The only unknowns used to construct either
word are supplied through conjugation queries. -/
namespace DFA.Rows
noncomputable section
open Classical Mixed Sampling Control
variable {G I Y : Type} [Group G] {d e m : ℕ} {A : Set (I → Y → G)} {S : Set G}

def lookupAt (x : Y → G) : (G → G) →* (Y → G) where
  toFun f y := f (x y)
  map_one' := rfl
  map_mul' _ _ := rfl

def action (x : Y → G) := (MulAut.conj x).toMonoidHom.comp (embedded Y G)

lemma observe (x : Y → G) {t : G → G} (ht : t ∈ chunk (layers G) 0 2) :
    ∃ z, lookupAt x t = fixed Y z ∨ lookupAt x t = action x z := by
  obtain ⟨j,hj,hg⟩ := ht
  obtain ⟨z,rfl⟩ := MonoidHom.mem_range.mp hg
  refine ⟨z,?_⟩
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · left
    funext y
    change MulAut.conj ((x y)^(0+0)) z=z
    rw [Nat.zero_add,pow_zero,map_one,MulAut.one_apply]
  right
  funext y
  change MulAut.conj ((x y)^(0+1)) z = MulAut.conj (x y) z
  rw [Nat.zero_add,pow_one]

def Unmasked (A : Set (I → Y → G)) (m : ℕ) (i : I) (f : Y → G) :=
  ∃ w, Cost A m w ∧ w i=f

lemma read_unmasked (rc : ReadCost G e) (i : I) (x : Y → G)
    (k : ∀ z, Unmasked A m i (fixed Y z))
    (q : ∀ z, Unmasked A m i (action x z)) : Unmasked A (e*m) i x := by
  let π := Pi.evalMonoidHom (fun _ : I => Y → G) i
  let V := (⊤ : Subgroup (I → Y → G))
  have lift (t) (ht : t ∈ lookupAt x '' chunk (layers G) 0 2) :
      ∃ w ∈ V, Cost A m w ∧ π w=t := by
    obtain ⟨u,hu,rfl⟩ := ht
    obtain ⟨z,hz⟩ := observe x hu
    have yes : Unmasked A m i (lookupAt x u) := by
      rcases hz with h|h
      · rw [h]; exact k z
      rw [h]; exact q z
    obtain ⟨w,hw,eq⟩ := yes
    exact ⟨w,Subgroup.mem_top _,hw,eq⟩
  obtain ⟨w,_,hw,eq⟩ := lift_cost (Cost.project rc (lookupAt x)) π V lift
  exact ⟨w,hw,eq⟩

lemma read_masked (rc : ReadCost G e) (i : I) (x : Y → G)
    (k : ∀ z, Cost A m (single i (fixed Y z)))
    (q : ∀ z, Cost A m (single i (action x z))) :
    Cost A (e*m) (single i x) := by
  apply Cost.bind (Cost.project rc ((inclusion _ i).comp (lookupAt x)))
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨z,hz⟩ := observe x ht
  change Cost _ _ (single _ (lookupAt x t))
  rcases hz with h|h
  · rw [h]; exact k z
  rw [h]; exact q z

lemma act_single (v : I → Y → G) (i : I) (z : G) :
    v * single i (fixed Y z) * v⁻¹ = single i (action (v i) z) := by
  funext j
  by_cases h : i=j
  · subst j
    rw [Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,at_self,at_self]
    rfl
  rw [Pi.mul_apply,Pi.mul_apply,at_other h,at_other h,Pi.inv_apply,mul_one,mul_inv_cancel]

lemma unmasked_all (diam : Diameter S d) (i : I) (x : Y → G)
    (q : ∀ z ∈ S, Unmasked A 1 i (action x z)) (z : G) :
    Unmasked A d i (action x z) := by
  let π := Pi.evalMonoidHom (fun _ : I => Y → G) i
  let V := (⊤ : Subgroup (I → Y → G))
  have lift (t) (ht : t ∈ action x '' S) : ∃ w ∈ V, Cost A 1 w ∧ π w=t := by
    obtain ⟨u,hu,rfl⟩ := ht
    obtain ⟨w,hw,eq⟩ := q u hu
    exact ⟨w,Subgroup.mem_top _,hw,eq⟩
  obtain ⟨w,_,hw,eq⟩ := lift_cost (Cost.project (diam z) (action x)) π V lift
  exact ⟨w,by simpa only [Nat.mul_one] using hw,eq⟩

end
end DFA.Rows

/-! The all-neutral letter and a partial product of repeated neutral
rows can both be read using degree-zero expressions. -/
namespace DFA.Rows
noncomputable section
open Classical Inverting Sampling Control
variable {G X I Y : Type} [Group G] {d e m : ℕ} {A : Set (I → Y → G)} {S : Set G}
  {a : X → I → Y → G}

def Names (A : Set (I → Y → G)) (m : ℕ) :=
  ∀ i, ∀ z : G, Cost A m (single i (fixed Y z))

theorem read_neutral [Fintype I] (rc : ReadCost G e) (names : Names (ratios a) m) (j : X) :
    Cost (balancedPairs a j) (Fintype.card I*(e*m)) (a j) := by
  apply assemble
  intro i
  apply read_masked rc i
  · intro z
    exact Cost_more (names i z) _
  intro z
  rw [← act_single]
  exact Cost_base (names i z) _

def Examines (A : Set (I → Y → G)) (S : Set G) (D : I → Y → G) :=
  ∀ i, ∀ z ∈ S, Unmasked A 1 i (action (D i) z)

def twicePrice (e m d : ℕ) := e*(2*(e*(m+d))+m)

theorem read_block [Fintype I] (rc : ReadCost G e) (diam : Diameter S d)
    (names : Names A m) {D : I → Y → G} (test : Examines A S D) :
    Cost A (Fintype.card I * twicePrice e m d) D := by
  apply assemble
  intro i
  have k (z : G) : Unmasked A (m+d) i (fixed Y z) :=
    ⟨_,(names i z).weaken (Nat.le_add_right _ _),at_self _ _⟩
  have q (z : G) : Unmasked A (m+d) i (action (D i) z) := by
    obtain ⟨w,hw,eq⟩ := unmasked_all diam i (D i) (test i) z
    exact ⟨w,hw.weaken (Nat.le_add_left _ _),eq⟩
  obtain ⟨v,hv,eq⟩ := read_unmasked rc i (D i) k q
  apply read_masked rc i
  · exact fun z => (names i z).weaken (Nat.le_add_left _ _)
  intro z
  rw [← eq,← act_single]
  exact hv.conjugate (names i z)

end
end DFA.Rows
