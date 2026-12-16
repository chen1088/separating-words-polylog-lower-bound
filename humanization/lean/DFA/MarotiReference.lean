import DFA.PrimitiveInput
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.GroupAction.Primitive

/-!
# From the product action on subsets to the primitive input
-/

/-! The product action on tuples of j-subsets. At each element of the
acting group we assume the usual coordinate description. Uniqueness
and the homomorphisms used in the descent will be proved. -/
namespace DFA.Reference
noncomputable section
open Classical Function Equiv

abbrev Layer (m j : ℕ) := {S : Finset (Fin m) // S.card=j}
abbrev Grid (m j s : ℕ) := Fin s → Layer m j

variable {m j s n : ℕ} {U : Subgroup (Perm (Fin n))}

def move (p : Perm (Fin m)) (X : Layer m j) : Layer m j :=
  ⟨X.val.map p.toEmbedding, by rw [Finset.card_map,X.property]⟩

lemma move_one (X : Layer m j) : move 1 X=X := by
  apply Subtype.ext
  ext a
  simp only [move,Finset.mem_map_equiv]
  rfl

lemma move_mul (p q : Perm (Fin m)) (X : Layer m j) :
    move (p*q) X=move p (move q X) := by
  apply Subtype.ext
  ext a
  simp only [move,Finset.mem_map_equiv]
  rfl

lemma move_inj (p : Perm (Fin m)) : Injective (move (j:=j) p) := by
  intro X Y e
  have h := congrArg (move p⁻¹) e
  rwa [← move_mul,← move_mul,inv_mul_cancel,move_one,move_one] at h

lemma separates (pos : 0<j) (lt : j<m) {a b : Fin m} (ne : a≠b) :
    ∃ X : Layer m j, a ∈ X.val ∧ b ∉ X.val := by
  have sub : ({a} : Finset (Fin m)) ⊆ Finset.univ.erase b := by simp [ne]
  obtain ⟨X,ha,hb,eq⟩ := Finset.exists_subsuperset_card_eq sub
    (by simpa using pos : ({a} : Finset (Fin m)).card ≤ j) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b),Finset.card_univ,Fintype.card_fin]
      omega)
  exact ⟨⟨X,eq⟩,ha (by simp),fun h => (Finset.mem_erase.mp (hb h)).1 rfl⟩

lemma rich (pos : 0<j) (lt : j<m) : Nontrivial (Layer m j) := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have ne : a≠b := fun h => (by decide : (0:ℕ)≠1) (congrArg Fin.val h)
  obtain ⟨X,hx,_⟩ := separates pos lt ne
  obtain ⟨Y,_,hy⟩ := separates pos lt ne.symm
  exact ⟨X,Y,fun h => hy (h ▸ hx)⟩

lemma faithful (pos : 0<j) (lt : j<m) {p q : Perm (Fin m)}
    (e : ∀ X : Layer m j, move p X = move q X) : p=q := by
  apply Perm.ext
  intro a
  by_contra ne
  have diff : a ≠ q.symm (p a) := fun h => ne (by
    have := congrArg q h
    rwa [Equiv.apply_symm_apply,eq_comm] at this)
  obtain ⟨X,ha,hb⟩ := separates pos lt diff
  have t : p a ∈ (move p X).val := Finset.mem_map_of_mem _ ha
  rw [e X] at t
  exact hb (Finset.mem_map_equiv.mp t)

def Acts (e : Fin n ≃ Grid m j s) (u : Perm (Fin n)) (p : Perm (Fin s))
    (a : Fin s → Perm (Fin m)) :=
  ∀ x i, e (u x) (p i) = move (a i) (e x i)

def SubsetProduct (U : Subgroup (Perm (Fin n))) (e : Fin n ≃ Grid m j s) :=
  (∀ u : U, ∃ p a, Acts e u.val p a) ∧
    (∀ a : Fin s → alternatingGroup (Fin m), ∃ u : U, Acts e u.val 1 (fun i => (a i).val))

end
end DFA.Reference

/-! The top projection of the product action and the faithful
coordinate representation of its kernel. -/
namespace DFA.Reference
noncomputable section
open Classical Function Equiv
variable {m j s n : ℕ} {U : Subgroup (Perm (Fin n))}
    {e : Fin n ≃ Grid m j s} {u v : Perm (Fin n)} {p q : Perm (Fin s)}
    {a b : Fin s → Perm (Fin m)}

lemma Acts.one (e : Fin n ≃ Grid m j s) : Acts e 1 1 1 :=
  fun x i => (move_one (e x i)).symm

lemma Acts.mul (f : Acts e u p a) (g : Acts e v q b) :
    Acts e (u*v) (p*q) (fun i => (a (q i)) * b i) := by
  intro x i
  rw [Perm.mul_apply,Perm.mul_apply,f,g,move_mul]

lemma Acts.unique (pos : 0<j) (lt : j<m) (f : Acts e u p a) (g : Acts e u q b) :
    p=q ∧ a=b := by
  have same (i k : Fin s) (h : p i=q k) (z : Grid m j s) :
      move (a i) (z i)=move (b k) (z k) := by
    obtain ⟨x,rfl⟩ := e.surjective z
    rw [← f,← g,h]
  have top : p=q := by
    apply Perm.ext
    intro i
    obtain ⟨k,hk⟩ := q.surjective (p i)
    suffices hi : i=k by exact hk.symm.trans (congrArg q hi.symm)
    by_contra ne
    obtain ⟨X,Y,d⟩ := (rich pos lt).exists_pair_ne
    have h₁ := same i k hk.symm (fun _ => X)
    have h₂ := same i k hk.symm (fun l => if l=i then Y else X)
    rw [if_pos rfl,if_neg (Ne.symm ne)] at h₂
    exact d (move_inj _ (h₁.trans h₂.symm))
  refine ⟨top,?_⟩
  funext i
  exact faithful pos lt (fun X => same i i (congrArg (fun r => r i) top) (fun _ => X))

theorem SubsetProduct.in_base (H : SubsetProduct U e) (pos : 0<j) (lt : j<m) :
    Descent.InBase U s m := by
  choose p a act using H.1
  have one := Acts.unique pos lt (act 1) (Acts.one e)
  have mul (x y : U) := Acts.unique pos lt (act (x*y)) ((act x).mul (act y))
  let π : U →* Perm (Fin s) := {
    toFun := p
    map_one' := one.1
    map_mul' := fun x y => (mul x y).1 }
  have fixed (x : π.ker) : p x.val = 1 := x.property
  let base : π.ker →* (Fin s → Perm (Fin m)) := {
    toFun := fun x => a x.val
    map_one' := one.2
    map_mul' := by
      intro x y
      change a (x.val * y.val)=a x.val * a y.val
      rw [(mul x.val y.val).2,fixed y]
      rfl }
  refine ⟨π,base,?_⟩
  intro x y eq
  change a x.val=a y.val at eq
  have f := act x.val
  have g := act y.val
  rw [fixed x,eq] at f
  rw [fixed y] at g
  apply Subtype.ext
  apply Subtype.ext
  apply Perm.ext
  intro z
  apply e.injective
  funext i
  exact (f z i).trans (g z i).symm

end
end DFA.Reference

/-! Complementation of the subset action, and the natural
alternating action when there is only one singleton. -/
namespace DFA.Reference
noncomputable section
open Classical Function Equiv Perm
variable {m j s n : ℕ} {U : Subgroup (Perm (Fin n))}

def flipLayer (h : j≤m) : Layer m j ≃ Layer m (m-j) where
  toFun := fun z => ⟨z.valᶜ, by rw [Finset.card_compl,Fintype.card_fin,z.property]⟩
  invFun := fun z => ⟨z.valᶜ, by rw [Finset.card_compl,Fintype.card_fin,z.property]; omega⟩
  left_inv := fun z => Subtype.ext (compl_compl _)
  right_inv := fun z => Subtype.ext (compl_compl _)

def flipGrid (s : ℕ) (h : j≤m) : Grid m j s ≃ Grid m (m-j) s where
  toFun := fun z i => flipLayer h (z i)
  invFun := fun z i => (flipLayer h).symm (z i)
  left_inv := fun z => funext fun i => (flipLayer h).left_inv (z i)
  right_inv := fun z => funext fun i => (flipLayer h).right_inv (z i)

lemma flip_move (h : j≤m) (p : Perm (Fin m)) (z : Layer m j) :
    flipLayer h (move p z) = move p (flipLayer h z) := by
  apply Subtype.ext
  ext i
  simp only [flipLayer,Equiv.coe_fn_mk,move,Finset.mem_compl,Finset.mem_map_equiv]

lemma Acts.flip {e : Fin n ≃ Grid m j s} {u : Perm (Fin n)} {p : Perm (Fin s)}
    {a : Fin s → Perm (Fin m)} (f : Acts e u p a) (h : j≤m) :
    Acts (e.trans (flipGrid s h)) u p a := by
  intro x i
  change flipLayer h (e (u x) (p i)) = move _ (flipLayer h (e x i))
  rw [f,flip_move]

lemma SubsetProduct.flip {e : Fin n ≃ Grid m j s} (f : SubsetProduct U e) (h : j≤m) :
    SubsetProduct U (e.trans (flipGrid s h)) := by
  constructor
  · intro u
    obtain ⟨p,a,w⟩ := f.1 u
    exact ⟨p,a,w.flip h⟩
  · intro a
    obtain ⟨u,w⟩ := f.2 a
    exact ⟨u,w.flip h⟩

def singletons (m : ℕ) : Fin m ≃ Grid m 1 1 := by
  let f : Fin m → Grid m 1 1 := fun a _ => ⟨{a},by simp⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    simpa [f] using congrArg (fun z : Grid m 1 1 => (z 0).val) h
  · intro z
    obtain ⟨a,h⟩ := Finset.card_eq_one.mp (z 0).property
    refine ⟨a,?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    exact Subtype.ext h.symm

lemma singletons_move (p : Perm (Fin m)) (a : Fin m) (i : Fin 1) :
    singletons m (p a) i = move p (singletons m a i) := by
  apply Subtype.ext
  change ({p a} : Finset _) = ({a} : Finset _).map p.toEmbedding
  simp

theorem SubsetProduct.natural {e : Fin n ≃ Grid m 1 1} (H : SubsetProduct U e) :
    alternatingGroup (Fin n) ≤ U := by
  intro g hg
  let r := e.trans (singletons m).symm
  have rdef (x : Fin n) : singletons m (r x) = e x := (singletons m).apply_symm_apply _
  let a : alternatingGroup (Fin m) :=
    ⟨r.permCongr g, by rw [mem_alternatingGroup,sign_permCongr]; exact mem_alternatingGroup.mp hg⟩
  obtain ⟨u,h⟩ := H.2 (fun _ => a)
  suffices u.val=g by rw [←this]; exact u.property
  apply Perm.ext
  intro x
  apply e.injective
  funext i
  have q := singletons_move a.val (r x) i
  change singletons m (r.permCongr g (r x)) i = _ at q
  rw [permCongr_apply,symm_apply_apply,rdef,rdef] at q
  exact (h x i).trans q.symm

end
end DFA.Reference

/-! From the quotient-action definition of primitivity used in the
descent to the ordinary definition by disjoint translates. -/
namespace DFA.Reference
noncomputable section
open Equiv Function Classical MulAction
open scoped Pointwise
variable {n : ℕ} {U : Subgroup (Perm (Fin n))}

theorem standard_primitive (h : Descent.Primitive U.subtype) :
    IsPreprimitive U (Fin n) := by
  letI : IsPretransitive U (Fin n) := ⟨h.1⟩
  refine ⟨?_⟩
  intro B hb
  by_cases no : B.Subsingleton
  · exact Or.inl no
  right
  have two : ∃ a ∈ B, ∃ b ∈ B, a ≠ b := by
    by_contra! all
    exact no (fun a ha b h => all a ha b h)
  obtain ⟨a,ha,b,hb',distinct⟩ := two
  let R := orbit U B
  have cover (x : Fin n) : ∃ D : ↥R, x ∈ D.val := by
    obtain ⟨g,rfl⟩ := exists_smul_eq U a x
    exact ⟨⟨g • B,g,rfl⟩,a,ha,rfl⟩
  choose f mem using cover
  have unique (x : Fin n) (D : ↥R) (hx : x ∈ D.val) : f x=D := by
    apply Subtype.ext
    have w := mem x
    obtain ⟨g,hg⟩ := (f x).property
    obtain ⟨k,hk⟩ := D.property
    rw [←hg] at w ⊢
    rw [←hk] at hx ⊢
    exact hb.smul_eq_smul_of_nonempty ⟨x,w,hx⟩
  have surj : Surjective f := by
    intro D
    obtain ⟨g,hg⟩ := D.property
    exact ⟨g • a,unique _ _ (by rw [←hg]; exact ⟨a,ha,rfl⟩)⟩
  have act (g : U) (x : Fin n) : f (g • x) = g • f x :=
    unique _ _ ⟨x,mem x,rfl⟩
  let B₀ : ↥R := ⟨B,mem_orbit_self _⟩
  have bad : ¬ Injective f :=
    fun inj => distinct (inj ((unique a B₀ ha).trans (unique b B₀ hb').symm))
  letI : Fintype ↥R := Fintype.ofFinite _
  have lt := Fintype.card_lt_of_surjective_not_injective f surj bad
  rw [Fintype.card_fin] at lt
  by_contra ne
  have nt : Nontrivial ↥R := by
    by_contra! sub
    apply ne
    exact Set.eq_univ_of_forall fun x => by
      have w := mem x
      have eq : f x=B₀ := not_ne_iff.mp (fun diff => sub ⟨f x,B₀,diff⟩)
      rw [eq] at w
      exact w
  let e := Fintype.equivFin ↥R
  let p : U →* Perm (Fin (Fintype.card ↥R)) :=
    { toFun := fun g => e.permCongr (toPermHom U ↥R g)
      map_one' := by ext x; simp [permCongr_apply]
      map_mul' := by intros; ext x; simp [permCongr_apply,mul_smul] }
  apply h.2
  refine ⟨_,Fintype.one_lt_card,lt,p,e ∘ f,e.surjective.comp surj,?_⟩
  intro g x
  change e (f (g • x)) = (e.permCongr (toPermHom U ↥R g)) (e (f x))
  rw [act,permCongr_apply,symm_apply_apply]
  rfl

end
end DFA.Reference

/-! The part of Maróti's Theorem 1.1 needed here. The small Mathieu
degrees are excluded. The product alternative uses the action on
tuples of subsets, without assuming a projection or a kernel bound. -/
namespace DFA.Reference
noncomputable section
open Classical Function Equiv MulAction
variable {n m s j : ℕ} {U : Subgroup (Perm (Fin n))}

def Maroti : Prop :=
  ∀ n, 64<n → ∀ U : Subgroup (Perm (Fin n)), IsPreprimitive U (Fin n) →
    Fintype.card U < n^(1+Nat.log 2 n) ∨
    ∃ m s j, 0<s ∧ 0<j ∧ j<m ∧ ∃ e : Fin n ≃ Grid m j s, SubsetProduct U e

theorem SubsetProduct.descend {e : Fin n ≃ Grid m j s}
    (H : SubsetProduct U e) (pos : 0<s) (start : 0<j) (half : 2*j≤m) :
    Descent.ProductAction U := by
  have eq := Fintype.card_congr e
  simp only [Grid,Layer,Fintype.card_fun,Fintype.card_finset_len,Fintype.card_fin] at eq
  refine ⟨m,s,j,pos,start,half,eq,H.in_base start (by omega),?_⟩
  intro a b
  subst s
  subst j
  exact H.natural

theorem primitive_of_maroti (h : Maroti) : Descent.Maroti := by
  intro n big U prim
  rcases h n big U (standard_primitive prim) with small|⟨m,s,j,pos,lo,hi,e,t⟩
  · exact Or.inl (by rw [Nat.add_comm]; exact small.le)
  right
  by_cases half : 2*j≤m
  · exact t.descend pos lo half
  exact (t.flip hi.le).descend pos (by omega) (by omega)

end
end DFA.Reference
