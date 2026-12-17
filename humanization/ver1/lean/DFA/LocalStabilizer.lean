import DFA.OrbitMixing
import DFA.MarotiReference
import DFA.ComponentOrders

/-!
# Point stabilizers in the normalizer of a large alternating component
-/

/-! Intransitivity supplies an invariant layer point. Every small
subset of the same size can be obtained by an even permutation. -/
namespace DFA.Verification.Primitive
noncomputable section
open Classical Function Equiv Reference Descent Finset
variable {m j : ℕ} {B : Subgroup (Perm (Fin m))}

lemma invariant_layer (lo : 9≤m) (no : ¬ Transitive B.subtype) :
    ∃ j, 0<j ∧ 2*j ≤ m ∧ ∃ S : Layer m j, ∀ p ∈ B, move p S=S := by
  let x : Fin m := ⟨0,by omega⟩
  obtain ⟨y,hy⟩ := not_reached no x
  let T := univ.filter (reached B.subtype x)
  have self : x ∈ T := mem_filter.mpr ⟨mem_univ _,1,rfl⟩
  have pos := card_pos.mpr (show T.Nonempty from ⟨x,self⟩)
  have lt : T.card < m := by
    have sub : T ⊂ univ :=
      ⟨subset_univ T,fun l => hy (mem_filter.mp (l (mem_univ y))).2⟩
    simpa using card_lt_card sub
  let S : Layer m T.card := ⟨T,rfl⟩
  have fix (p) (hp : p∈B) : move p S=S := by
    apply Subtype.ext
    apply eq_of_subset_of_card_le _ ((move p S).property.ge)
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
    exact mem_filter.mpr ⟨mem_univ _,
      (reached_stable B.subtype x ⟨p,hp⟩ t).mp (mem_filter.mp ht).2⟩
  by_cases half : 2*T.card ≤ m
  · exact ⟨_,pos,half,S,fix⟩
  refine ⟨m-T.card,by omega,by omega,flipLayer lt.le S,?_⟩
  intro p hp
  rw [←flip_move,fix p hp]

lemma layer_transitive (lo : 9≤m) (half : 2*j ≤ m) (S T : Layer m j) :
    ∃ p : alternatingGroup (Fin m), move p.val S=T := by
  let e : ↥S.val ≃ ↥T.val := Fintype.equivOfCardEq
    (by rw [Fintype.card_coe,Fintype.card_coe,S.property,T.property])
  let u : ↥S.val ↪ Fin m := ⟨Subtype.val,Subtype.val_injective⟩
  let v : ↥S.val ↪ Fin m := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨p,hp,h⟩ := DiameterProof.even_extension u v (by
    rw [Fintype.card_coe,S.property,Fintype.card_fin]; omega)
  refine ⟨⟨p,hp⟩,Subtype.ext ?_⟩
  apply eq_of_subset_of_card_le _ (by rw [(move p S).property,T.property])
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
  change p t ∈ T.val
  rw [show p t=(e ⟨t,ht⟩).val from h ⟨t,ht⟩]
  exact (e ⟨t,ht⟩).property

end
end DFA.Verification.Primitive

/-! A large alternating component T. The image B of the point
stabilizer in the normalizer acts on the natural letters of T. It
contains the image of every return subgroup but cannot contain Alt. -/
namespace DFA.Verification.Primitive
noncomputable section
open Classical Function Equiv Subgroup MulAction Socle
variable {n m : ℕ} {U : Subgroup (Perm (Fin n))} {a : Pieces U}
  {s : Finset (Pieces U)} {x : Fin n}
  {iso : a.val ≃* alternatingGroup (Fin m)}
  {f : MulAut a.val →* Perm (Fin m)}

def localImage (x : Fin n) (f : MulAut a.val →* Perm (Fin m)) :=
  (stabilizer a.val.normalizer x).map (f.comp a.val.normalizerMonoidHom)

lemma contains_return (fresh : a∉s) (x : Fin n)
    (ext : ∀ g : a.val, f (MulAut.conj g) = (iso g).val) :
    Nat.card (returning (factors_commute fresh) x) ≤ Nat.card (localImage x f) := by
  let K := returning (factors_commute fresh) x
  have incl (t : K) : (iso t.val).val ∈ localImage x f := by
    obtain ⟨d,hd⟩ := mem_orbit_iff.mp
      (show t.val.val.val x ∈ orbit (generated s) x from t.property)
    change d.val.val x=t.val.val.val x at hd
    have c : generated s ≤ centralizer (a.val : Set U) :=
      le_centralizer_iff.mp (factors_commute fresh)
    let b : a.val.normalizer := ⟨d.val,central_normalizes c le_rfl d.property⟩
    let u : a.val.normalizer := ⟨t.val.val,le_normalizer t.val.property⟩
    refine mem_map.mpr ⟨b⁻¹*u,mem_stabilizer_iff.mpr ?_,?_⟩
    · change d.val.val⁻¹ (t.val.val.val x)=x
      rw [←hd,Perm.inv_apply_self]
    have gone : a.val.normalizerMonoidHom b = 1 := by
      rw [←MonoidHom.mem_ker,normalizerMonoidHom_ker]
      exact c d.property
    have act : a.val.normalizerMonoidHom u = MulAut.conj t.val :=
      MulEquiv.ext fun _ => Subtype.ext rfl
    rw [MonoidHom.comp_apply,map_mul,map_inv,gone,inv_one,one_mul,act,ext]
  let g : K → localImage x f := fun t => ⟨(iso t.val).val,incl t⟩
  exact Nat.card_le_card_of_injective g (fun _ _ h =>
    Subtype.ext (iso.injective (Subtype.ext (congrArg (fun u : localImage x f => u.val) h))))

lemma local_proper (tr : transitive (generated (Finset.univ : Finset (Pieces U))))
    (x : Fin n) (huge : n<Nat.card a.val) (inj : Injective f)
    (ext : ∀ g : a.val, f (MulAut.conj g) = (iso g).val) :
    ¬ alternatingGroup (Fin m) ≤ localImage x f := by
  intro incl
  apply not_le.mpr huge
  apply small_of_normal tr x
  constructor
  intro t ht g
  obtain ⟨u,hu,act⟩ := mem_map.mp (incl (iso g).property)
  have eq := inj (act.trans (ext g).symm)
  change u.val.val x=x at hu
  change t.val.val x=x at ht
  have same : g*t*g⁻¹ = a.val.normalizerMonoidHom u t := DFunLike.congr_fun eq.symm t
  rw [same]
  change u.val.val (t.val.val (u.val.val⁻¹ x)) = x
  have back : u.val.val⁻¹ x=x := u.val.val.injective (by rw [Perm.apply_inv_self,hu])
  rw [back,ht,hu]

lemma local_price (tr : transitive (generated (Finset.univ : Finset (Pieces U))))
    (fresh : a∉s) (x : Fin n) (huge : n<Nat.card a.val) (lo : 9≤m) (inj : Injective f)
    (ext : ∀ g : a.val, f (MulAut.conj g) = (iso g).val)
    (full : Descent.Transitive (localImage x f).subtype) :
    Within (Nat.card (MulAut a.val)) (returning (factors_commute fresh) x).index := by
  have lim := transitive_index lo full (local_proper tr x huge inj ext)
  let K := returning (factors_commute fresh) x
  have large : 2^m ≤ K.index^2 := by
    have pos : 0<Nat.card K := Nat.card_pos
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<4*(Nat.card K)^2)
    calc
      2^m * (4*(Nat.card K)^2) = 4*2^m*(Nat.card K)^2 := by ring
      _ ≤ 4*2^m*(Nat.card (localImage x f))^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (contains_return fresh x ext) 2)
      _ ≤ m.factorial^2 := lim
      _ = (2*(K.index*Nat.card K))^2 := by
        rw [K.index_mul_card,Nat.card_congr iso.toEquiv,alternating_size lo]
      _ = K.index^2 * (4*(Nat.card K)^2) := by ring
  apply (alternating_price lo large).weaken
  have h := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_perm,Nat.card_eq_fintype_card (α:=Fin m),Fintype.card_fin] at h

end
end DFA.Verification.Primitive
