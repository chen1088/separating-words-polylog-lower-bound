import DFA.LocalStabilizer

/-!
# Reconstructing the product action on tuples of subsets
-/

/-! A nonconstant equivariant map from a primitive set is injective.
For a product of subset layers, independent coordinate actions give
surjectivity and the whole alternating base group. -/
namespace DFA.Verification.Primitive
noncomputable section
open Classical Equiv Function Reference MulAction Finset
open scoped Pointwise
variable {n m j s : ℕ} {U : Subgroup (Perm (Fin n))}

lemma primitive_injective {Y : Type} [Nontrivial Y] (prim : IsPreprimitive U (Fin n))
    {f : Fin n → Y} (onto : Surjective f)
    (stable : ∀ g : U, ∀ x y, f x=f y → f (g.val x)=f (g.val y)) : Injective f := by
  haveI : IsPreprimitive U (Fin n) := prim
  intro x y eq
  let B := {z | f z=f x}
  have block : IsBlock U B := by
    apply isBlock_iff_smul_eq_of_mem.mpr
    intro g a ha ga
    change f a=f x at ha
    change f (g.val a)=f x at ga
    apply Set.Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact (stable g z a (Eq.trans hz ha.symm)).trans ga
    intro z hz
    refine ⟨g⁻¹ • z,?_,smul_inv_smul g z⟩
    have h := stable g⁻¹ z (g.val a) (Eq.trans hz ga.symm)
    change f (g.val⁻¹ z)=f (g.val⁻¹ (g.val a)) at h
    rw [Perm.inv_apply_self] at h
    exact h.trans ha
  rcases block.subsingleton_or_eq_univ with sub|all
  · exact sub (show x∈B from rfl) (show y∈B from eq.symm)
  obtain ⟨a,b,ne⟩ := exists_pair_ne Y
  obtain ⟨z,rfl⟩ := onto a
  obtain ⟨w,rfl⟩ := onto b
  have h (t : Fin n) : f t=f x := show t∈B from all.ge (Set.mem_univ _)
  exact (ne ((h z).trans (h w).symm)).elim

def AllCoordinates (U : Subgroup (Perm (Fin n))) (E : Fin n → Grid m j s) :=
  ∀ t : Fin s → alternatingGroup (Fin m), ∃ u : U,
    ∀ x i, E (u.val x) i = move (t i).val (E x i)

lemma independent_coordinates (E : Fin n → Grid m j s)
    (localAct : ∀ i : Fin s, ∀ p : alternatingGroup (Fin m), ∃ u : U,
      (∀ x, E (u.val x) i = move p.val (E x i)) ∧
      ∀ k, k≠i → ∀ x, E (u.val x) k = E x k) : AllCoordinates U E := by
  intro t
  have partialAct (D : Finset (Fin s)) : ∃ u : U,
      ∀ x k, E (u.val x) k = if k∈D then move (t k).val (E x k) else E x k := by
    induction D using Finset.induction_on with
    | empty =>
      refine ⟨1,?_⟩
      intro x i
      simp
    | @insert i D fresh ih =>
      obtain ⟨v,hv⟩ := ih
      obtain ⟨u,yes,no⟩ := localAct i (t i)
      refine ⟨u*v,?_⟩
      intro x k
      change E (u.val (v.val x)) k = _
      by_cases h : k=i
      · subst k
        rw [yes,hv,if_neg fresh,if_pos (mem_insert_self _ _)]
      rw [no k h,hv]
      simp only [mem_insert,or_iff_right h]
  obtain ⟨u,h⟩ := partialAct univ
  exact ⟨u,fun x i => (h x i).trans (if_pos (mem_univ _))⟩

theorem product_of_coordinates (prim : IsPreprimitive U (Fin n)) (x : Fin n)
    (lo : 9≤m) (start : 0<j) (half : 2*j ≤ m) (pos : 0<s)
    (E : Fin n → Grid m j s)
    (action : ∀ u : U, ∃ (p : Perm (Fin s)) (a : Fin s → Perm (Fin m)),
      ∀ y i, E (u.val y) (p i) = move (a i) (E y i))
    (base : AllCoordinates U E) : ∃ e : Fin n ≃ Grid m j s, SubsetProduct U e := by
  have onto : Surjective E := by
    intro target
    choose t ht using fun i => layer_transitive lo half (E x i) (target i)
    obtain ⟨u,hu⟩ := base t
    exact ⟨u.val x,funext fun i => (hu x i).trans (ht i)⟩
  haveI : Nonempty (Fin s) := ⟨⟨0,pos⟩⟩
  haveI : Nontrivial (Layer m j) := rich start (by omega)
  have inj : Injective E := by
    apply primitive_injective prim onto
    intro g z y eq
    obtain ⟨p,a,h⟩ := action g
    funext k
    obtain ⟨i,rfl⟩ := p.surjective k
    rw [h,h,eq]
  refine ⟨Equiv.ofBijective E ⟨inj,onto⟩,action,?_⟩
  intro t
  obtain ⟨u,h⟩ := base t
  exact ⟨u,h⟩

end
end DFA.Verification.Primitive

/-! A coordinate of the product. The normalizer of the chosen
component contains the socle, so an invariant layer point for
the point stabilizer defines a label on the whole primitive set. -/
namespace DFA.Verification.Primitive
noncomputable section
open Classical Function Equiv Subgroup MulAction Socle
open Reference (Layer Grid)
variable {n m j s : ℕ} {U : Subgroup (Perm (Fin n))} {a : Pieces U}
    {f : MulAut a.val →* Perm (Fin m)}

lemma normalizer_label (tr : transitive (generated (Finset.univ : Finset (Pieces U))))
    (x : Fin n) (S : Layer m j) (fixed : ∀ p ∈ localImage x f, Reference.move p S=S) :
    ∃ L : Fin n → Layer m j, ∀ g : a.val.normalizer, ∀ y,
      L (g.val.val y) = Reference.move (f (a.val.normalizerMonoidHom g)) (L y) := by
  have reach (y : Fin n) : ∃ g : a.val.normalizer, g.val.val x=y := by
    obtain ⟨g,hg,e⟩ := tr x y
    exact ⟨⟨g,generates_normalizes a hg⟩,e⟩
  choose r hr using reach
  let q := f.comp a.val.normalizerMonoidHom
  refine ⟨fun y => Reference.move (q (r y)) S,?_⟩
  intro g y
  let z := g.val.val y
  have stay : (r z)⁻¹ * (g*r y) ∈ stabilizer a.val.normalizer x := by
    apply mem_stabilizer_iff.mpr
    change (r z).val.val⁻¹ (g.val.val ((r y).val.val x)) = x
    rw [hr,show g.val.val y=(r z).val.val x from (hr z).symm,Perm.inv_apply_self]
  have eq := fixed _ (show q ((r z)⁻¹ * (g*r y)) ∈ localImage x f from ⟨_,stay,rfl⟩)
  change Reference.move (q (r z)) S = Reference.move (q g) (Reference.move (q (r y)) S)
  have e := congrArg (Reference.move (q (r z))) eq
  rw [←Reference.move_mul,←map_mul,mul_inv_cancel_left,map_mul,Reference.move_mul] at e
  exact e.symm

lemma inside_label (L : Fin n → Layer m j)
    (act : ∀ g : a.val.normalizer, ∀ y, L (g.val.val y) =
      Reference.move (f (a.val.normalizerMonoidHom g)) (L y))
    (t : a.val) (y : Fin n) :
    L (t.val.val y)=Reference.move (f (MulAut.conj t)) (L y) := by
  let g : a.val.normalizer := ⟨t.val,le_normalizer t.property⟩
  have eq : a.val.normalizerMonoidHom g = MulAut.conj t :=
    MulEquiv.ext fun _ => Subtype.ext rfl
  exact (act g y).trans (by rw [eq])

lemma outside_label (L : Fin n → Layer m j)
    (act : ∀ g : a.val.normalizer, ∀ y, L (g.val.val y) =
      Reference.move (f (a.val.normalizerMonoidHom g)) (L y))
    {t : U} (ht : t ∈ centralizer (a.val : Set U)) (y : Fin n) : L (t.val y)=L y := by
  let g : a.val.normalizer := ⟨t,central_normalizes le_rfl le_rfl ht⟩
  have eq : a.val.normalizerMonoidHom g=1 := by
    rw [←MonoidHom.mem_ker,normalizerMonoidHom_ker]
    exact ht
  exact (act g y).trans (by rw [eq,map_one,Reference.move_one])

end
end DFA.Verification.Primitive

/-! Transport the label to every component. Conjugating by a
representative defines its coordinate. An element of a single
component acts only on that coordinate. -/
namespace DFA.Verification.Primitive
noncomputable section
open Classical Function Equiv Subgroup Socle
open Reference (Layer Grid)
variable {n m j s : ℕ} {U : Subgroup (Perm (Fin n))} {a : Pieces U}
    {f : MulAut a.val →* Perm (Fin m)}
    {iso : a.val ≃* alternatingGroup (Fin m)}

def tuple (r : Fin s → U) (L : Fin n → Layer m j) (y : Fin n) : Grid m j s :=
  fun i => L ((r i).val⁻¹ y)

lemma tuple_action (e : Fin s ≃ Pieces U) (r : Fin s → U)
    (hr : ∀ i, move (r i) a.val=(e i).val)
    (L : Fin n → Layer m j)
    (act : ∀ g : a.val.normalizer, ∀ y, L (g.val.val y) =
      Reference.move (f (a.val.normalizerMonoidHom g)) (L y))
    (u : U) : ∃ (p : Perm (Fin s)) (b : Fin s → Perm (Fin m)),
      ∀ y i, tuple r L (u.val y) (p i) = Reference.move (b i) (tuple r L y i) := by
  let p := e.symm.permCongr (permute U u)
  have shift_eq (i) : move u (e i).val = (e (p i)).val := by
    unfold p
    rw [permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
    rfl
  have norm (i) : (r (p i))⁻¹*(u*r i) ∈ a.val.normalizer := by
    apply (move_eq _ _).mp
    rw [←move_mul,←move_mul,hr,shift_eq,←hr,move_mul,inv_mul_cancel,Socle.move_one]
  let g (i) : a.val.normalizer := ⟨_,norm i⟩
  refine ⟨p,fun i => f (a.val.normalizerMonoidHom (g i)),?_⟩
  intro y i
  unfold tuple
  rw [←act]
  change L ((r (p i)).val⁻¹ (u.val y)) =
    L ((r (p i)).val⁻¹ (u.val ((r i).val ((r i).val⁻¹ y))))
  rw [Perm.apply_inv_self]

lemma tuple_base (e : Fin s ≃ Pieces U) (r : Fin s → U)
    (hr : ∀ i, move (r i) a.val=(e i).val)
    (L : Fin n → Layer m j)
    (act : ∀ g : a.val.normalizer, ∀ y, L (g.val.val y) =
      Reference.move (f (a.val.normalizerMonoidHom g)) (L y))
    (ext : ∀ t : a.val, f (MulAut.conj t)=(iso t).val) :
    AllCoordinates U (tuple r L) := by
  apply independent_coordinates
  intro i p
  obtain ⟨t,rfl⟩ := iso.surjective p
  let u := r i*t.val*(r i)⁻¹
  have hu : u ∈ (e i).val := (hr i) ▸ in_move (r i) t.property
  refine ⟨u,?_,?_⟩
  · intro y
    change L ((r i).val⁻¹ ((r i).val (t.val.val ((r i).val⁻¹ y)))) = _
    rw [Perm.inv_apply_self,inside_label L act,ext]
    rfl
  intro k ne y
  have c := (e i).property.comm (e k).property
    (fun h => ne (e.injective (Subtype.ext h.symm)))
  have z : (r k)⁻¹*u*r k ∈ centralizer (a.val : Set U) := by
    have z := move_comm (r k)⁻¹ c (in_move (r k)⁻¹ hu)
    rw [←hr k,move_mul,inv_mul_cancel,Socle.move_one,inv_inv] at z
    exact z
  have h := outside_label L act z ((r k).val⁻¹ y)
  change L ((r k).val⁻¹ (u.val ((r k).val ((r k).val⁻¹ y)))) = _ at h
  rw [Perm.apply_inv_self] at h
  exact h

end
end DFA.Verification.Primitive
