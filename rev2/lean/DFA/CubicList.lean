import DFA.CubicDense
import DFA.ListAccounting
import DFA.CoordinateBound

/-!
# A list with varying target sizes

For each fixed list we sort its witnesses by image set and by the
ordered images of some extra points. The radius used in this count
does not increase when the set of extra points grows.
-/
namespace DFA.DiameterProof.Cubic
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)}
  {l m b d : ℕ} {A X : Finset E} {x : E}

def nextPoint (S : Set (Perm E)) (b l : ℕ) (A : Finset E) (x : E) : Prop :=
  x ∉ A ∧ Fintype.card E ≤ 2^b*(targets S l A x).card

inductive Chain (S : Set (Perm E)) (b l : ℕ) : Finset E → Prop
  | start : Chain S b l ∅
  | step {A : Finset E} {x : E} : Chain S b l A → nextPoint S b l A x → Chain S b l (insert x A)

lemma nextPoint.weaken (h : nextPoint S b l A x) (logle : b ≤ d) (le : l ≤ m) : nextPoint S d m A x := by
  refine ⟨h.1,h.2.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) logle) (card_le_card ?_))⟩
  intro y hy
  obtain ⟨g,c,fix,e⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨mem_univ _,g,c.weaken le,fix,e⟩

lemma Chain.weaken (h : Chain S b l A) (logle : b ≤ d) (le : l ≤ m) : Chain S d m A := by
  induction h with
  | start => exact .start
  | step _ add ih => exact .step ih (add.weaken logle le)

lemma Chain.restrictions (h : Chain S b l A) :
    ∃ V : Finset (Perm E), (∀ g ∈ V, Sampling.Cost S (A.card*l) g) ∧ Different V A ∧
      (Fintype.card E)^A.card ≤ (2^b)^A.card*V.card := by
  induction h with
  | start =>
    refine ⟨{1},?_,?_,by simp⟩
    · intro g hg
      rw [mem_singleton.mp hg]
      exact .one _ _
    simp [Different]
  | @step A x _ add ih =>
    obtain ⟨V,c,d,num⟩ := ih
    let T := targets S l A x
    have reach (y : ↥T) : ∃ g, Sampling.Cost S l g ∧ (∀ b ∈ A, g b=b) ∧ g x=y.val :=
      (mem_filter.mp y.property).2
    choose b price fixes hits using reach
    let f (z : ↥V × ↥T) := z.1.val * b z.2
    have sep (u v : ↥V × ↥T) (same : ∀ y ∈ insert x A, f u y=f v y) : u=v := by
      have e : u.1.val = v.1.val := by
        apply d _ u.1.property _ v.1.property
        intro y hy
        have eq := same y (mem_insert_of_mem hy)
        simpa only [f,Perm.mul_apply,fixes _ _ hy] using eq
      have q := same x (mem_insert_self _ _)
      simp only [f,Perm.mul_apply,hits,e] at q
      exact Prod.ext (Subtype.ext e) (Subtype.ext (v.1.val.injective q))
    have inj : Function.Injective f := fun u v eq => sep u v fun y _ => DFunLike.congr_fun eq y
    refine ⟨univ.image f,?_,?_,?_⟩
    · intro g hg
      obtain ⟨z,_,rfl⟩ := mem_image.mp hg
      rw [card_insert_of_not_mem add.1,Nat.succ_mul]
      exact (c _ z.1.property).mul (price z.2)
    · intro g hg e he eq
      obtain ⟨u,_,rfl⟩ := mem_image.mp hg
      obtain ⟨v,_,rfl⟩ := mem_image.mp he
      exact congrArg f (sep _ _ eq)
    rw [card_insert_of_not_mem add.1,card_image_of_injective _ inj,card_univ,
      Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,pow_succ,pow_succ]
    exact (Nat.mul_le_mul num add.2).trans_eq (by unfold T; ring)

/-- Short permutations constrained to fix the extra points. -/
def letters (S : Set (Perm E)) (l : ℕ) (X : Finset E) :=
  {g : Perm E | Sampling.Cost S l g ∧ Fixed X g}

omit [Fintype E] [DecidableEq E] in
lemma fixed_closure {R : Set (Perm E)} (fix : ∀ g ∈ R, Fixed X g) {g : Perm E}
    (mem : g ∈ Subgroup.closure R) : Fixed X g := by
  induction mem using Subgroup.closure_induction with
  | mem _ m => exact fix _ m
  | one => exact fun _ _ => rfl
  | mul a b _ _ i j => exact fun y hy => by rw [Perm.mul_apply,j _ hy,i _ hy]
  | inv a _ i => exact fun y hy => a.injective (by rw [Perm.apply_inv_self,i _ hy])

omit [Fintype E] [DecidableEq E] in
lemma letters_lift {g : Perm E} (c : Sampling.Cost (letters S l X) d g) :
    Sampling.Cost S (d*l) g ∧ Fixed X g := by
  exact ⟨c.bind (fun _ a => a.1),fixed_closure
    (R:=letters S l X) (fun _ a => a.2) ((short_iff g).mpr ⟨_,c⟩)⟩

lemma by_extra {V : Finset (Perm E)} (cost : ∀ g ∈ V, Sampling.Cost S l g)
    (d : Different V A) (X : Finset E) :
    V.card ≤ ((Fintype.card E).choose A.card * (Fintype.card E)^X.card) *
      Fintype.card (induced (letters S (2*l) X) 1 A) := by
  let Y := powersetCard A.card (univ : Finset E)
  let f (g : ↥V) : ↥Y × (↥X → E) := (⟨A.map g.val.toEmbedding,mem_powersetCard.mpr
    ⟨subset_univ _,card_map _⟩⟩,fun x => g.val x)
  have size : Fintype.card (↥Y × (↥X → E)) =
      (Fintype.card E).choose A.card * (Fintype.card E)^X.card := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,
      card_powersetCard,card_univ]
  rw [←size,←Fintype.card_coe V]
  apply fiber_count f
  intro y q
  let F := {g // f g=y}
  let a (p : F) := q.val.val⁻¹*p.val.val
  have same (p : F) := p.property.trans q.property.symm
  have eq (p : F) := same_image p.val.val q.val.val A
    (congrArg Subtype.val (congrArg Prod.fst (same p)))
  have c (p : F) : a p ∈ letters S (2*l) X := by
    refine ⟨?_,?_⟩
    · rw [two_mul]; exact (cost _ q.val.property).inv.mul (cost _ p.val.property)
    intro x hx
    have e : p.val.val x = q.val.val x :=
      congrFun (congrArg Prod.snd (same p)) (⟨x,hx⟩ : ↥X)
    unfold a
    rw [Perm.mul_apply,e,Perm.inv_apply_self]
  let z (p : F) : induced (letters S (2*l) X) 1 A :=
    ⟨(a p).subtypePerm (eq p),a p,Sampling.Cost.letter (c p),fun _ => rfl⟩
  apply le_trans (b:=Fintype.card F)
  · exact le_of_eq (congrArg (@Fintype.card F) (Subsingleton.elim _ _))
  apply Fintype.card_le_of_injective z
  intro p r t
  apply Subtype.ext
  apply Subtype.ext
  apply d _ p.val.property _ r.val.property
  intro x hx
  apply (q.val.val⁻¹).injective
  exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Subtype.val t) (⟨x,hx⟩ : ↥A))

lemma ratio_count {n m b v p s : ℕ} (hn : 0 < n)
    (lo : n^m ≤ (2^b)^m*v) (hi : v ≤ (n.choose m*n^s)*p)
    (limit : s*bits n ≤ m) : m.factorial ≤ (2^(b+1))^m * p := by
  have k : m.factorial * n.choose m ≤ n^m := by
    rw [←Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have top : n^s ≤ 2^m := by
    apply (Nat.pow_le_pow_left (bits_up n).le s).trans
    rw [←pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) limit
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn : 0 < n^m)
  calc
    _ ≤ ((2^b)^m * ((n.choose m*n^s)*p))*m.factorial :=
      Nat.mul_le_mul_right _ (lo.trans (Nat.mul_le_mul_left _ hi))
    _ = m.factorial*n.choose m*((2^b)^m*n^s*p) := by ring
    _ ≤ n^m * ((2^b)^m*2^m*p) :=
      Nat.mul_le_mul k (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ top))
    _ = _ := by rw [pow_succ,mul_pow]

lemma Chain.count (h : Chain S b l A) (pos : 0 < Fintype.card E)
    (limit : X.card*bits (Fintype.card E) ≤ A.card) :
    (Fintype.card (↥A)).factorial ≤ (2^(b+1))^Fintype.card (↥A) *
      Fintype.card (induced (letters S (2*(A.card*l)) X) 1 A) := by
  obtain ⟨V,c,d,n⟩ := h.restrictions
  rw [Fintype.card_coe]
  exact ratio_count pos n (by_extra c d X) limit


/-- Short representatives in an alternating quotient of a subgroup. -/
structure Chart {F : Type} [Fintype F] [DecidableEq F]
    (S : Set (Perm E)) (k : ℕ) (H : Subgroup (Perm E))
    (Y : Set H) (π : H →* alternatingGroup F) : Prop where
  gen : Subgroup.closure Y = ⊤
  short : ∀ g ∈ Y, Sampling.Cost S k g.val
  lift : ∀ a, ∃ g ∈ Y, π g = a

variable {R : Set (Perm E)} {D : Finset (↥A)}

omit [Fintype E] in
lemma unique_action {g : Perm E} {u v : alternatingGroup (↥D)}
    (a : actsOn A g (ofSubtype u.val)) (c : actsOn A g (ofSubtype v.val)) : u = v := by
  apply Subtype.ext
  apply ofSubtype_injective (p:=(· ∈ D))
  apply Perm.ext
  intro z
  exact Subtype.ext ((a z).symm.trans (c z))

omit [Fintype E] in
lemma chart_of_actions (short : ∀ g ∈ R, Sampling.Cost S l g)
    (act : ∀ g∈R, ∃ v : alternatingGroup (↥D), actsOn A g (ofSubtype v.val))
    (lift : ∀ v : alternatingGroup (↥D), ∃ g ∈ R, actsOn A g (ofSubtype v.val))
    (fix : ∀ g ∈ R, Fixed X g) :
    ∃ (H : Subgroup (Perm E)) (Y : Set H) (π : H →* alternatingGroup (↥D)),
      Chart S l H Y π ∧ ∀ g ∈ π.ker, Fixed (A ∪ X) g.val := by
  let H := Subgroup.closure R
  let Y := H.subtype ⁻¹' R
  have im : H.subtype '' Y=R := by
    apply Set.Subset.antisymm (Set.image_preimage_subset _ _)
    intro g hg
    exact ⟨⟨g,Subgroup.subset_closure hg⟩,hg,rfl⟩
  have gen : Subgroup.closure Y=⊤ := by
    apply Subgroup.map_injective H.subtype_injective
    rw [MonoidHom.map_closure,im,←MonoidHom.range_eq_map,Subgroup.range_subtype]
  choose a ha using (fun g : H => actions_closed act g.property)
  let π : H →* alternatingGroup (↥D) :=
    { toFun := a
      map_one' := unique_action (ha 1) (by simp [actsOn])
      map_mul' := by
        intro g h
        apply unique_action (ha (g*h))
        intro z
        rw [Subgroup.coe_mul,Perm.mul_apply,ha h,ha g,Subgroup.coe_mul,map_mul]
        rfl }
  refine ⟨H,Y,π,⟨gen,fun g hg => short _ hg,?_⟩,?_⟩
  · intro v
    obtain ⟨g,hg,eq⟩ := lift v
    let h : H := ⟨g,Subgroup.subset_closure hg⟩
    exact ⟨h,hg,unique_action (ha h) eq⟩
  intro g hg z hz
  rcases mem_union.mp hz with hx | hx
  · have eq : a g=1 := hg
    have val := ha g ⟨z,hx⟩
    simpa only [eq,Subgroup.coe_one,map_one,Perm.one_apply] using val
  exact fixed_closure fix g.property _ hx

lemma phase_index (p : 1 ≤ b) : 32*(2^(b+1))^3 ≤ 2^(12*b) := by
  rw [show 32=2^5 by decide,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The same radius works for every admissible set of extra points. -/
theorem Chain.chart (h : Chain S b l A) {M : ℕ} (pos : 5 ≤ M)
    (p : 1 ≤ b) (large : 2^(12*b)*M < A.card)
    (limit : X.card*bits (Fintype.card E) ≤ A.card) :
    ∃ (D : Finset (↥A)) (H : Subgroup (Perm E)) (Y : Set H)
      (π : H →* alternatingGroup (↥D)), M < D.card ∧
      Chart S (layerCost (Fintype.card E) l) H Y π ∧ ∀ g ∈ π.ker, Fixed (A ∪ X) g.val := by
  have up := card_le_univ A
  have ma := (Nat.le_mul_of_pos_left M (Nat.two_pow_pos _)).trans large.le
  have width : 32*(2^(b+1))^3*M < Fintype.card (↥A) := by
    rw [Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (phase_index p)) large
  obtain ⟨D,num,c⟩ := short_section pos width (h.count (by omega) limit)
  let R := {g : Perm E | Sampling.Cost S (layerCost (Fintype.card E) l) g ∧
    Fixed X g ∧ ∃ v : alternatingGroup (↥D), actsOn A g (ofSubtype v.val)}
  have lift (v : alternatingGroup (↥D)) : ∃ g ∈ R, actsOn A g (ofSubtype v.val) := by
    have w := c v
    rw [Fintype.card_coe] at w
    obtain ⟨g,cost,e⟩ := lift_induced w
    rw [mul_one] at cost
    obtain ⟨q,r⟩ := letters_lift cost
    have d := (card_le_univ D).trans_eq (Fintype.card_coe A)
    exact ⟨g,⟨q.weaken (layer_price (by omega) up d l),r,v,e⟩,e⟩
  obtain ⟨H,Y,π,a,t⟩ := chart_of_actions (S:=S) (l:=layerCost (Fintype.card E) l)
    (R:=R) (X:=X) (fun _ w => w.1) (fun _ w => w.2.2) lift (fun _ w => w.2.1)
  exact ⟨D,H,Y,π,num,a,t⟩

end
end DFA.DiameterProof.Cubic
