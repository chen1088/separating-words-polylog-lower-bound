import DFA.SupportSplit
import DFA.TripleComponents
import DFA.SmallSupport

/-!
# A short alternating action on most points of a list
-/

/-! Growing a list by successive stabilizers. The set of points
records its length, while the induction remembers the order. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)}
  {l m : ℕ} {A : Finset E} {x : E}

def nextPoint (S : Set (Perm E)) (l : ℕ) (A : Finset E) (x : E) : Prop :=
  x ∉ A ∧ 9*Fintype.card E ≤ 10*(targets S l A x).card

inductive Chain (S : Set (Perm E)) (l : ℕ) : Finset E → Prop
  | start : Chain S l ∅
  | step {A : Finset E} {x : E} : Chain S l A → nextPoint S l A x → Chain S l (insert x A)

def Admissible (S : Set (Perm E)) (l : ℕ) (A : Finset E) :=
  Chain S l A ∧ ∃ x, nextPoint S l A x

lemma nextPoint.weaken (h : nextPoint S l A x) (le : l ≤ m) : nextPoint S m A x := by
  refine ⟨h.1,h.2.trans (Nat.mul_le_mul_left 10 (card_le_card ?_))⟩
  intro y hy
  obtain ⟨g,c,fix,e⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨mem_univ _,g,c.weaken le,fix,e⟩

lemma Chain.weaken (h : Chain S l A) (le : l ≤ m) : Chain S m A := by
  induction h with
  | start => exact .start
  | step _ add ih => exact .step ih (add.weaken le)

lemma Admissible.weaken (h : Admissible S l A) (le : l ≤ m) : Admissible S m A := by
  obtain ⟨t,x,a⟩ := h
  exact ⟨t.weaken le,x,a.weaken le⟩

def Different (V : Finset (Perm E)) (A : Finset E) :=
  ∀ g ∈ V, ∀ h ∈ V, (∀ x ∈ A, g x = h x) → g=h

lemma Chain.restrictions (h : Chain S l A) :
    ∃ V : Finset (Perm E), (∀ g ∈ V, Sampling.Cost S (A.card*l) g) ∧ Different V A ∧
      (9*Fintype.card E)^A.card ≤ 10^A.card*V.card := by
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

end
end DFA.DiameterProof

/-! Lifting words on a subset of the points. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E F : Type} {i : F ↪ E} {g h : Perm E} {u v : Perm F}

def Tracks (i : F ↪ E) (g : Perm E) (u : Perm F) := ∀ x, g (i x)=i (u x)

lemma Tracks.mul (a : Tracks i g u) (b : Tracks i h v) : Tracks i (g*h) (u*v) := by
  intro x
  rw [Perm.mul_apply,Perm.mul_apply,b,a]

lemma Tracks.inv (a : Tracks i g u) : Tracks i g⁻¹ u⁻¹ := by
  intro x
  apply g.injective
  rw [Perm.apply_inv_self,a,Perm.apply_inv_self]

def induced (S : Set (Perm E)) (l : ℕ) (A : Finset E) : Set (Perm (↥A)) :=
  {u | ∃ g, Sampling.Cost S l g ∧ Tracks (Function.Embedding.subtype (· ∈ A)) g u}

variable {S : Set (Perm E)} {l d : ℕ} {A : Finset E} {w : Perm (↥A)}

lemma lift_induced (h : Sampling.Cost (induced S l A) d w) :
    w ∈ induced S (d*l) A := by
  obtain ⟨t,rfl,len,p⟩ := h
  suffices e : t.prod ∈ induced S (t.length*l) A by
    obtain ⟨g,c,a⟩ := e
    exact ⟨g,c.weaken (Nat.mul_le_mul_right _ len),a⟩
  clear len
  induction t with
  | nil => exact ⟨1,.one _ _,by simp [Tracks]⟩
  | cons b t ih =>
    have hb : b ∈ induced S l A := by
      rcases p _ List.mem_cons_self with h|h
      · exact h
      obtain ⟨a,c,r⟩ := h
      exact ⟨a⁻¹,c.inv,by simpa only [inv_inv] using r.inv⟩
    obtain ⟨a,c,r⟩ := hb
    obtain ⟨g,k,f⟩ := ih fun v hv => p _ (List.mem_cons_of_mem _ hv)
    rw [List.prod_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact ⟨a*g,c.mul k,r.mul f⟩

lemma same_image (p q : Perm E) (A : Finset E)
    (e : A.map p.toEmbedding = A.map q.toEmbedding) :
    ∀ x, x∈A ↔ (q⁻¹*p) x∈A := by
  have m (g : Perm E) (x : E) : x ∈ A ↔ g x ∈ A.map g.toEmbedding := by
    rw [mem_map]
    exact ⟨fun h => ⟨x,h,rfl⟩,by rintro ⟨y,h,f⟩; exact g.injective f ▸ h⟩
  intro x
  rw [m p x,e,m q ((q⁻¹*p) x),Perm.mul_apply,Perm.apply_inv_self]

end
end DFA.DiameterProof

/-! Pigeonhole the restrictions by the image of the list as a set. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {S : Set (Perm E)}
  {V : Finset (Perm E)} {A : Finset E} {l : ℕ}

lemma by_image (cost : ∀ g ∈ V, Sampling.Cost S l g) (d : Different V A) :
    V.card ≤ (Fintype.card E).choose A.card * Fintype.card (induced S (2*l) A) := by
  let Y := powersetCard A.card (univ : Finset E)
  let f (g : ↥V) : ↥Y := ⟨A.map g.val.toEmbedding,mem_powersetCard.mpr
    ⟨subset_univ _,card_map _⟩⟩
  have size : Fintype.card (↥Y) = (Fintype.card E).choose A.card := by
    rw [Fintype.card_coe,card_powersetCard,card_univ]
  rw [←size,←Fintype.card_coe V]
  apply fiber_count f
  intro y q
  let X := {g // f g=y}
  let a (p : X) := q.val.val⁻¹*p.val.val
  have eq (p : X) := same_image p.val.val q.val.val A
    (congrArg Subtype.val (p.property.trans q.property.symm))
  have c (p : X) : Sampling.Cost S (2*l) (a p) := by
    rw [two_mul]; exact (cost _ q.val.property).inv.mul (cost _ p.val.property)
  let z (p : X) : induced S (2*l) A :=
    ⟨(a p).subtypePerm (eq p),a p,c p,fun _ => rfl⟩
  apply le_trans (b:=Fintype.card X)
  · exact le_of_eq (congrArg (@Fintype.card X) (Subsingleton.elim _ _))
  apply Fintype.card_le_of_injective z
  intro p r t
  apply Subtype.ext
  apply Subtype.ext
  apply d _ p.val.property _ r.val.property
  intro x hx
  apply (q.val.val⁻¹).injective
  exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Subtype.val t) (⟨x,hx⟩ : ↥A))

lemma density_estimate {n m v p : ℕ} (hn : 0 < n)
    (lo : (9*n)^m ≤ 10^m*v) (hi : v ≤ n.choose m*p) : 9^m*m.factorial ≤ 10^m*p := by
  have k : m.factorial * n.choose m ≤ n^m := by
    rw [←Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn : 0 < n^m)
  calc
    _ = (9*n)^m * m.factorial := by rw [mul_pow]; ring
    _ ≤ 10^m*(n.choose m*p)*m.factorial :=
      Nat.mul_le_mul_right _ (lo.trans (Nat.mul_le_mul_left _ hi))
    _ = m.factorial*n.choose m*(10^m*p) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ k

lemma Chain.dense (h : Chain S l A) (pos : 0 < Fintype.card E) :
    Dense (induced S (2*(A.card*l)) A) := by
  obtain ⟨V,c,d,n⟩ := h.restrictions
  unfold Dense
  rw [Fintype.card_coe]
  exact density_estimate pos n (by_image c d)

end
end DFA.DiameterProof

/-! Turning the component of triples into a supply of short permutations
with no motion on the complement. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {P : Set (Perm E)} {D : Finset E}

omit [Fintype E] in
lemma inside_component (all : ∀ x ∈ D, ∀ y ∈ D, Linked (Subgroup.closure P) x y) :
    alternatingGroup (↥D) ≤ (Subgroup.closure P).comap ofSubtype := by
  rw [← closure_three_cycles_eq_alternating]
  apply (Subgroup.closure_le _).mpr
  intro u hu
  obtain ⟨x,y,z,xy,xz,yz,_,rfl⟩ := triple_form hu
  change ofSubtype (swap x z * swap x y) ∈ Subgroup.closure P
  rw [map_mul,ofSubtype_swap_eq,ofSubtype_swap_eq]
  exact (all _ x.property _ z.property).triple (all _ x.property _ y.property)
    (Subtype.val_injective.ne xz) (Subtype.val_injective.ne xy) (Subtype.val_injective.ne yz.symm)

lemma restrict_inside {t : Perm E} (sub : t.support ⊆ D) :
    ∃ u : Perm (↥D), ofSubtype u = t := by
  have ok (x : E) : x∈D ↔ t x ∈ D := by
    by_cases h : x ∈ t.support
    · exact iff_of_true (sub h) (sub (apply_mem_support.mpr h))
    rw [not_mem_support.mp h]
  exact ⟨t.subtypePerm ok,ofSubtype_subtypePerm ok (fun _ ne => sub (mem_support.mpr ne))⟩

lemma component_cycle (all : ∀ x ∈ D, ∀ y ∈ D, Linked (Subgroup.closure P) x y)
    (h5 : 5 ≤ D.card) {t : Perm E} (ct : Sampling.Cost P 8 t) (ht : t.IsThreeCycle)
    (sub : t.support ⊆ D) {v : Perm (↥D)} (hv : v.IsThreeCycle) :
    Sampling.Cost P (2*Fintype.card E^3+8) (ofSubtype v) := by
  obtain ⟨u,rfl⟩ := restrict_inside sub
  have hu : u.IsThreeCycle := by
    have e := ht.card_support
    rw [support_ofSubtype,card_map] at e
    rw [Subsingleton.elim (Subtype.fintype (fun x => x ∈ D)) (Finset.Subtype.fintype D)] at e
    exact card_support_eq_three_iff.mp e
  have pair := alternatingGroup.isThreeCycle_isConj
    (α:=↥D) (by rwa [Fintype.card_coe])
    (σ:=⟨u,hu.mem_alternatingGroup⟩) (τ:=⟨v,hv.mem_alternatingGroup⟩) hu hv
  obtain ⟨a,e⟩ := isConj_iff.mp pair
  let g := ofSubtype a.val
  have mem : g ∈ Subgroup.closure P := inside_component all a.property
  have eq : g*ofSubtype u*g⁻¹ = ofSubtype v := by
    have f : a.val*u*a.val⁻¹=v := congrArg Subtype.val e
    rw [←f,map_mul,map_mul,map_inv]
  let s := (ofSubtype u).support
  obtain ⟨p,c,ag⟩ := short_tuple (MonoidHom.id (Perm E)) (fun i : ↥s => i.val) mem
  rw [Fintype.card_coe,show s.card=3 from ht.card_support] at c
  rw [←eq,← Alt.conjugate_agree _ p g (fun x hx => ag ⟨x,hx⟩)]
  exact c.conjugate ct

theorem component_short (big : 2000 ≤ Fintype.card E) (dense : Dense P)
    (large : 9*Fintype.card E ≤ 10*D.card)
    (all : ∀ x ∈ D, ∀ y ∈ D, Linked (Subgroup.closure P) x y)
    (v : alternatingGroup (↥D)) :
    Sampling.Cost P (D.card*(2*Fintype.card E^3+8)) (ofSubtype v.val) := by
  obtain ⟨t,ct,ht,s⟩ := triple_in (U:=D) big dense (by omega)
  have w := Alt.cycle_spelling D.card v.val (mem_alternatingGroup.mp v.property)
    ((card_le_univ _).trans_eq (Fintype.card_coe D))
  apply (w.project ofSubtype).bind
  rintro _ ⟨u,hu,rfl⟩
  exact component_cycle all (by omega) ct ht s hu

end
end DFA.DiameterProof

/-! Construct the short set which realizes the full alternating group
on the large part of the list. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E : Type} [Fintype E] [DecidableEq E] {S R : Set (Perm E)}
  {l : ℕ} {A : Finset E} {D : Finset (↥A)}

def layerCost (n l : ℕ) := n^8*l

def actsOn (A : Finset E) (g : Perm E) (u : Perm (↥A)) :=
  ∀ x : ↥A, g x=(u x).val

def Fixed (A : Finset E) (g : Perm E) := ∀ x ∈ A, g x=x

structure Layer (S : Set (Perm E)) (l : ℕ) (A : Finset E) (D : Finset (↥A))
    (R : Set (Perm E)) : Prop where
  large : 9*A.card ≤ 10*D.card
  short : ∀ g ∈ R, Sampling.Cost S (layerCost (Fintype.card E) l) g
  includeFixed : ∀ g, Sampling.Cost S l g → Fixed A g → g∈R
  preserves : ∀ g ∈ Subgroup.closure R, ∀ x, x∈A ↔ g x∈A
  represents : ∀ g ∈ Subgroup.closure R, ∃ a ∈ R, ∀ x ∈ A, g x=a x
  lift : ∀ v : alternatingGroup (↥D), ∃ g ∈ R, actsOn A g (ofSubtype v.val)

lemma layer_price {n m d : ℕ} (p : 4 ≤ n) (mn : m ≤ n) (dm : d ≤ m) (l : ℕ) :
    d*(2*m^3+8)*(2*(m*l)) ≤ layerCost n l := by
  have a : 8 ≤ n^3 := (by decide : 8≤4^3).trans (Nat.pow_le_pow_left p 3)
  have b : 2*m^3+8 ≤ 3*n^3 := by have := Nat.pow_le_pow_left mn 3; omega
  calc
    _ ≤ n*(3*n^3)*(2*(n*l)) := Nat.mul_le_mul (Nat.mul_le_mul (dm.trans mn) b)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ mn))
    _ = 6*n^5*l := by ring
    _ ≤ n^3*n^5*l := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by unfold layerCost; rw [←pow_add]

omit [Fintype E] in
lemma actions_closed (h : ∀ g∈R, ∃ v : alternatingGroup (↥D), actsOn A g (ofSubtype v.val))
    {g : Perm E} (hg : g ∈ Subgroup.closure R) :
    ∃ v : alternatingGroup (↥D), actsOn A g (ofSubtype v.val) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h _ hg
  | one => exact ⟨1,by simp [actsOn]⟩
  | mul a b _ _ i j =>
    obtain ⟨u,e⟩ := i
    obtain ⟨v,f⟩ := j
    refine ⟨u*v,?_⟩
    intro x
    rw [Perm.mul_apply,f,e,Subgroup.coe_mul,map_mul]
    rfl
  | inv a _ i =>
    obtain ⟨u,e⟩ := i
    refine ⟨u⁻¹,?_⟩
    intro x
    apply a.injective
    rw [Perm.apply_inv_self,e,Subgroup.coe_inv,map_inv,Perm.apply_inv_self]

theorem layer (h : Chain S l A) (big : 2000 ≤ A.card) :
    ∃ D R, Layer S l A D R := by
  have up := card_le_univ A
  let P := induced S (2*(A.card*l)) A
  have dp : Dense P := h.dense (by omega)
  have size : 2000 ≤ Fintype.card (↥A) := by rwa [Fintype.card_coe]
  obtain ⟨D,num,c⟩ := giant size dp
  let R := {g : Perm E | Sampling.Cost S (layerCost (Fintype.card E) l) g ∧
    ∃ v : alternatingGroup (↥D), actsOn A g (ofSubtype v.val)}
  have both (g : Perm E) (hg : g ∈ R) := hg.2
  have lift (v : alternatingGroup (↥D)) : ∃ g ∈ R, actsOn A g (ofSubtype v.val) := by
    have w := component_short size dp num c v
    rw [Fintype.card_coe] at w
    obtain ⟨g,b,e⟩ := lift_induced w
    have d := (card_le_univ D).trans_eq (Fintype.card_coe A)
    exact ⟨g,⟨b.weaken (layer_price (by omega) up d l),v,e⟩,e⟩
  rw [Fintype.card_coe] at num
  refine ⟨D,R,num,fun _ hg => hg.1,?_,?_,?_,lift⟩
  · intro g cost fixed
    exact ⟨cost.weaken (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))),
      1,by simpa [actsOn] using (show ∀ x : ↥A, g x = x.val from fun x => fixed _ x.property)⟩
  · intro g hg x
    constructor
    · intro hx
      obtain ⟨v,e⟩ := actions_closed both hg
      exact (e ⟨x,hx⟩).symm ▸ (ofSubtype v.val ⟨x,hx⟩).property
    intro hx
    obtain ⟨v,e⟩ := actions_closed both ((Subgroup.closure R).inv_mem hg)
    have atx : g⁻¹ (g x) ∈ A := (e ⟨g x,hx⟩).symm ▸ (ofSubtype v.val ⟨g x,hx⟩).property
    simpa using atx
  intro g hg
  obtain ⟨v,e⟩ := actions_closed both hg
  obtain ⟨a,ha,f⟩ := lift v
  exact ⟨a,ha,fun x hx => (e ⟨x,hx⟩).trans (f ⟨x,hx⟩).symm⟩

end
end DFA.DiameterProof
