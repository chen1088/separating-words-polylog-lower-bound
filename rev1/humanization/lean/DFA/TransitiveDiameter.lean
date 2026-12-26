import DFA.CoordinateBound
import DFA.PrimitiveInput
import DFA.PrimitivePrice
import DFA.DiameterReduction

/-!
# Reduction along a system of blocks and transitive diameter
-/

/-! For a transitive action on blocks, transport all the block
restrictions to a fixed block. The kernel is detected by these maps,
and their images are subnormal in the same transitive group. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Equiv Function Descent
variable {n d : ℕ} {G : Type} [Group G] {u : G →* Sym n} {p : G →* Sym d}
  {b : Fin n → Fin d} {i : Fin d}

def pointGroup (p : G →* Sym d) (i : Fin d) :=
  (MulAction.stabilizer (Sym d) i).comap p

lemma mem_point {g : G} : g∈pointGroup p i ↔ p g i=i := Iff.rfl

lemma preserves_piece (eq : Commutes u p b) (i : Fin d) :
    Descent.Stable (u.comp (pointGroup p i).subtype) (fun x => b x=i) := by
  apply stable_of_forward
  intro g x h
  change b (u g.val x)=i
  rw [eq,h]
  exact mem_point.mp g.property

def onBlock (eq : Commutes u p b) (i : Fin d) : pointGroup p i →* Sym (piece b i) :=
  number (onPart _ _ (preserves_piece eq i))

lemma transitive_image {A : Type} [Fintype A] {r : G →* Perm A}
    (tr : ∀ x y, ∃ g, r g x=y) : Transitive (number r) := by
  intro x y
  let e := Fintype.equivFin A
  obtain ⟨g,ok⟩ := tr (e.symm x) (e.symm y)
  exact ⟨g,(congrArg e ok).trans (e.apply_symm_apply y)⟩

lemma range_transitive {v : G →* Sym n} (tr : Transitive v) : Transitive v.range.subtype := by
  intro x y
  obtain ⟨g,e⟩ := tr x y
  exact ⟨⟨_,g,rfl⟩,e⟩

lemma onBlock_transitive (eq : Commutes u p b) (tr : Transitive u) (i : Fin d) :
    Transitive (onBlock eq i).range.subtype := by
  apply range_transitive
  apply transitive_image
  intro x y
  obtain ⟨g,e⟩ := tr x.val y.val
  have m : g∈pointGroup p i :=
    mem_point.mpr (by rw [← x.property,←eq,e,y.property,x.property])
  exact ⟨⟨g,m⟩,Subtype.ext e⟩

lemma onBlock_one (eq : Commutes u p b) {g : pointGroup p i}
    (h : onBlock eq i g=1) {x : Fin n} (hx : b x=i) :
    u g.val x=x := by
  have e := (number_one (onPart _ _ (preserves_piece eq i)) g).mp h
  exact congrArg Subtype.val (Equiv.congr_fun e ⟨x,hx⟩)

lemma quotient_transitive (eq : Commutes u p b) (onto : Surjective b)
    (tr : Transitive u) : Transitive p := by
  intro z w
  obtain ⟨x,rfl⟩ := onto z
  obtain ⟨y,rfl⟩ := onto w
  obtain ⟨g,rfl⟩ := tr x y
  exact ⟨g,(eq _ _).symm⟩

end
end DFA.DiameterProof

/-! All coordinate maps out of the common block kernel land in a single
transitive range, via independent conjugations. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Function Equiv Descent
variable {n d : ℕ} {G : Type} [Group G] {u : G →* Sym n} {p : G →* Sym d}
  {b : Fin n → Fin d} {i : Fin d}

def reflected (p : G →* Sym d) (a : G) : p.ker →* G :=
  (MulAut.conj a).toMonoidHom.comp p.ker.subtype

lemma reflected_mem (p : G →* Sym d) (a : G) (x : p.ker) :
    reflected p a x ∈ pointGroup p i := by
  apply mem_point.mpr
  change p (a*x.val*a⁻¹) i=i
  rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp x.property,mul_one,mul_inv_cancel]
  rfl

def toBlock (eq : Commutes u p b) (i : Fin d) (a : G) :
    p.ker →* (onBlock eq i).range :=
  (onBlock eq i).rangeRestrict.comp
    ((reflected p a).codRestrict (pointGroup p i) (reflected_mem p a))

lemma toBlock_subnormal (eq : Commutes u p b) (i : Fin d) (a : G) :
    Below ⊤ (toBlock eq i a).range := by
  have sub : Below ⊤ (reflected p a).range :=
    sub_restrict (f:=(MulAut.conj a).toMonoidHom) (by
      rw [MonoidHom.range_eq_top.mpr (MulAut.conj a).surjective]; exact .same) p.ker
  exact (sub.inside (reflected_mem (i:=i) p a)).project _
    (onBlock eq i).rangeRestrict_surjective

lemma detects_block (eq : Commutes u p b) (a : G) {x : p.ker}
    (h : toBlock eq i a x=1) {z : Fin n} (hit : p a (b z)=i) :
    u x.val z=z := by
  let y : pointGroup p i := ⟨_,reflected_mem p a x⟩
  have e : onBlock eq i y=1 := congrArg (fun t : (onBlock eq i).range => t.val) h
  have r := onBlock_one eq e ((eq a z).trans hit)
  change u (a*x.val*a⁻¹) (u a z)=u a z at r
  rw [map_mul,map_inv,map_mul,Perm.mul_apply,Perm.inv_apply_self,Perm.mul_apply] at r
  exact (u a).injective r

lemma all_blocks (eq : Commutes u p b) (tr : Transitive u) (inj : Injective u)
    (onto : Surjective b) (i : Fin d) {r m : ℕ}
    (h : CoordinateBound (onBlock eq i).range (r*d) m) :
    CoordinateBound p.ker r m := by
  choose a send using (fun j : Fin d => quotient_transitive eq onto tr j i)
  apply h.transport (fun j => toBlock eq i (a j)) (fun j => toBlock_subnormal _ _ _) _
    (by rw [Fintype.card_fin])
  intro x hx
  apply Subtype.ext
  apply inj
  change u x.val = u 1
  rw [map_one]
  apply Perm.ext
  intro z
  exact detects_block eq (a (b z)) (hx (b z)) (send (b z))

end
end DFA.DiameterProof

/-! On a system of blocks the lists concatenate, while a single
recursive call accounts for the common kernel on all blocks. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Function Equiv Descent Verification
variable {N n d r : ℕ} {G : Type} [Group G] {u : G →* Sym n} {p : G →* Sym d}
  {b : Fin n → Fin d}

lemma price_blocks (eq : Commutes u p b) (tr : Transitive u) (inj : Injective u)
    (onto : Surjective b) (i : Fin d) (hd : 0<d) (hm : 0<piece b i)
    (up : Priced N d p.range r)
    (inside : Priced N (piece b i) (onBlock eq i).range (r*d)) :
    Priced N (d*piece b i) G r := by
  obtain ⟨L,a,s,h⟩ := up
  obtain ⟨M,c,t,k⟩ := inside
  refine ⟨L++M,?_,?_,?_⟩
  · intro j hj
    exact (List.mem_append.mp hj).elim (a j) (c j)
  · rw [List.prod_append]
    exact Nat.mul_le_mul s t
  · have sub : Below ⊤ p.rangeRestrict.range := by
      rw [MonoidHom.range_eq_top.mpr p.rangeRestrict_surjective]; exact .same
    have v := all_blocks eq tr inj onto i k
    rw [← p.ker_rangeRestrict] at v
    apply (CoordinateBound.extension _ sub h v).weaken
    rw [List.map_append,List.prod_append,mul_mul_mul_comm,←pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (combine_allowance hd hm N))

theorem price_transitive (k : Reference.Kohl) (data : DegreeBound 16) (lo : 1≤n)
    (le : n≤N) (cap : r*n≤N) {U : Subgroup (Perm (Fin n))} (tr : Transitive U.subtype)
    (ok : 20*n≤19*N ∨ ¬alternatingGroup (Fin n) ≤ U) : Priced N n U r := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    by_cases two : 2≤n
    · by_cases blk : HasBlocks U.subtype
      · obtain ⟨d,hd,lt,p,b,onto,eq⟩ := blk
        let i : Fin d := ⟨0,by omega⟩
        have size := pieces tr onto eq i
        have hm : 1<piece b i := by
          by_contra! a
          have h := Nat.mul_le_mul_left d a
          omega
        have dm : 2*d≤n := by nlinarith
        have md : 2*piece b i≤n := by nlinarith
        have f := ih d lt (r:=r) (by omega) (by omega)
          ((Nat.mul_le_mul_left r lt.le).trans cap)
          (range_transitive (quotient_transitive eq onto tr)) (.inl (by omega))
        have g := ih (piece b i) (by omega) (r:=r*d) (by omega) (by omega)
          (by rw [mul_assoc,size]; exact cap)
          (onBlock_transitive eq tr i) (.inl (by omega))
        have w := price_blocks eq tr U.subtype_injective onto i (by omega) (by omega) f g
        rwa [size] at w
      · exact price_primitive k data two le cap ⟨tr,blk⟩ ok
    · apply priced_small ((Nat.le_mul_of_pos_right r lo).trans cap) lo
      have h := Nat.card_le_card_of_injective _ U.subtype_injective
      rw [Nat.card_perm,Nat.card_eq_fintype_card (α:=Fin n),Fintype.card_fin] at h
      apply h.trans
      rw [show n=1 from by omega,Nat.factorial_one]
      exact Nat.two_pow_pos _

end
end DFA.DiameterProof

/-! Return to a single transitive permutation group. The total cost is
quasipolynomial of log-exponent three times the product over the list
of alternating degrees. -/
namespace DFA.DiameterProof
noncomputable section
open Classical Function Equiv Perm Descent Verification Sampling
variable {N n r : ℕ}

lemma CoordinateBound.single {G : Type} [Group G] [Finite G] {P : Set G}
    (h : CoordinateBound (Subgroup.closure P) 1 n) : Within P n := by
  let T := Subgroup.closure P
  let S := T.subtype ⁻¹' P
  have im : T.subtype '' S=P := by
    apply Set.Subset.antisymm (Set.image_preimage_subset _ _)
    intro g hg
    exact ⟨⟨g,Subgroup.subset_closure hg⟩,hg,rfl⟩
  have gen : Subgroup.closure S=⊤ := by
    apply Subgroup.map_injective T.subtype_injective
    rw [MonoidHom.map_closure,im,←MonoidHom.range_eq_map,Subgroup.range_subtype]
  have sub : Below ⊤ (MonoidHom.id T).range := by
    rw [MonoidHom.range_eq_top.mpr (fun x => ⟨x,rfl⟩)]; exact .same
  obtain ⟨l,le,words⟩ := h T S gen Unit (by simp) (fun _ => MonoidHom.id T) (fun _ => sub)
  intro g hg
  obtain ⟨a,c,e⟩ := words ⟨g,hg⟩
  have eq : a = (⟨g,hg⟩ : T) := inv_mul_eq_one.mp (ker_coords.mp e ())
  have w := (c.weaken (show l≤n by omega)).project T.subtype
  rw [im,eq] at w
  exact w

lemma list_positive {L : List ℕ} (a : ∀ d∈L, 5≤d ∧ 20*d≤19*N) :
    1 ≤ (L.map worst).prod := by
  induction L with
  | nil => exact le_rfl
  | cons d L ih =>
    rw [List.map_cons,List.prod_cons]
    exact Nat.mul_pos (worst_pos (a d List.mem_cons_self).1)
      (ih fun j hj => a j (List.mem_cons_of_mem d hj))

lemma max_allowance (le : n≤N) : allowance N n ≤ 200000*(bits N)^3 := by
  unfold allowance
  rw [pow_succ' (bits N) 2,←mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    ((Nat.log_mono_right le).trans (Nat.le_succ _)) 2)

theorem transitive_estimate (k : Reference.Kohl) (data : DegreeBound 16) :
    TransitiveEstimate := by
  refine ⟨200000,1,?_⟩
  intro N big F _ _ P le tr ok
  by_cases z : Fintype.card F=0
  · refine ⟨[],⟨by simp,big,le_rfl⟩,?_⟩
    intro g _
    have eq : g=1 := Perm.ext (fun _ => Fintype.card_le_one_iff.mp (by omega) _ _)
    rw [eq]
    exact Sampling.Cost.one _ _
  let T := Subgroup.closure P
  let q := rename (Fintype.equivFin F)
  let f := number T.subtype
  have inj : Injective f.rangeRestrict := by
    intro x y e
    apply T.subtype_injective
    apply q.injective
    exact congrArg (fun t : f.range => t.val) e
  have trans : Transitive f.range.subtype := by
    apply range_transitive
    apply transitive_image
    intro x y
    obtain ⟨g,h,e⟩ := tr x y
    exact ⟨⟨_,h⟩,e⟩
  have alt : 20*Fintype.card F≤19*N ∨ ¬alternatingGroup (Fin (Fintype.card F)) ≤ f.range := by
    rcases ok with a|a
    · exact .inl a
    right
    intro m
    apply a
    intro g hg
    have e : q g ∈ alternatingGroup (Fin (Fintype.card F)) :=
      mem_alternatingGroup.mpr ((sign_permCongr _ g).trans (mem_alternatingGroup.mp hg))
    obtain ⟨x,eq⟩ := m e
    exact (show x.val=g from q.injective eq) ▸ x.property
  obtain ⟨L,d,s,h⟩ := price_transitive k data (by omega : 1≤Fintype.card F) le
    (by simpa using le : 1*Fintype.card F≤N) trans alt
  refine ⟨L,⟨d,s.trans le,list_positive d⟩,?_⟩
  have sub : Below ⊤ f.rangeRestrict.range := by
    rw [MonoidHom.range_eq_top.mpr f.rangeRestrict_surjective]; exact .same
  apply CoordinateBound.single
  exact (h.pull _ inj sub).weaken (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (max_allowance le)))

end
end DFA.DiameterProof
