import DFA.Automorphisms
import DFA.Socle

/-!
# The common kernel of all proper quotients

For every group F write N for the intersection of its nontrivial
normal subgroups. This includes N = 1 for the case of distinct
minimal normal subgroups. The two cases in the construction are
distinguished solely by whether N is abelian.
-/
namespace DFA.Deep
noncomputable section
open Classical Function Sampling Subgroup

def monolith (G : Type) [Group G] : Subgroup G :=
  sInf {K : Subgroup G | K.Normal ∧ K≠⊥}
abbrev Active (G : Type) [Group G] := Nonabelian (monolith G)

variable {G H T : Type} [Group G] [Group H] [Group T]

lemma contained {K : Subgroup G} (n : K.Normal) (ne : K≠⊥) :
    monolith G ≤ K := sInf_le (s:={L : Subgroup G | L.Normal ∧ L≠⊥}) ⟨n,ne⟩

instance normal : (monolith G).Normal := by
  constructor
  intro x h g
  apply mem_sInf.mpr
  rintro K ⟨n,ne⟩
  exact n.conj_mem x (contained n ne h) g

lemma mem_copy (e : G ≃* H) {x : G} (h : x∈monolith G) : e x ∈ monolith H := by
  apply mem_sInf.mpr
  rintro K ⟨n,ne⟩
  apply (show monolith G ≤ K.comap e.toMonoidHom from contained (n.comap _) ?_) h
  intro eq
  apply ne
  apply comap_injective (f:=e.toMonoidHom) e.surjective
  rw [eq]
  ext g
  rw [mem_bot,mem_comap,mem_bot,MulEquiv.coe_toMonoidHom,e.map_eq_one_iff]

def transport (e : G ≃* H) : monolith G ≃* monolith H where
  toFun x := ⟨e x.val,mem_copy e x.property⟩
  invFun x := ⟨e.symm x.val,mem_copy e.symm x.property⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

lemma active_noncentral (a : Active G) : ¬ monolith G ≤ centralizer (monolith G : Set G) := by
  intro le
  obtain ⟨x,y,ne⟩ := a
  exact ne (Subtype.ext (mem_centralizer_iff.mp (le y.property) _ x.property))

lemma active_nontrivial (a : Active G) : (monolith G)≠⊥ := by
  intro eq
  exact active_noncentral a (eq.le.trans bot_le)

lemma perfect (a : Active G) : commutator (monolith G)=⊤ := by
  let N := monolith G
  have ne : ⁅N,N⁆≠⊥ := fun e => active_noncentral a (commutator_eq_bot_iff_le_centralizer.mp e)
  have eq : ⁅N,N⁆=N := le_antisymm (commutator_le_left _ _) (contained inferInstance ne)
  apply Subgroup.map_injective (monolith G).subtype_injective
  rw [map_subtype_commutator,← MonoidHom.range_eq_map,range_subtype]
  exact eq

lemma faithful (a : Active G) : Injective (MulAut.conjNormal (H:=monolith G)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  by_contra ne
  apply active_noncentral a
  intro x hx
  have h : MulAut.conjNormal (H:=monolith G) x=1 :=
    MonoidHom.mem_ker.mp (contained (MonoidHom.normal_ker _) ne hx)
  apply mem_centralizer_iff.mpr
  intro y hy
  have e := congrArg (fun v : MulAut (monolith G) => (v ⟨y,hy⟩).val) h
  exact (mul_inv_eq_iff_eq_mul.mp (show x*y*x⁻¹=y from e)).symm

lemma determined (a : Active G) (e : MulAut G)
    (fixed : ∀ x : monolith G, e x.val=x.val) : e=1 := by
  apply MulEquiv.ext
  intro g
  apply faithful a
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  have t := fixed (MulAut.conjNormal (H:=monolith G) g x)
  change e (g*x.val*g⁻¹) = g*x.val*g⁻¹ at t
  rw [map_mul,map_mul,map_inv,fixed] at t
  exact t

lemma inside_image (π : H →* G) (onto : Surjective π)
    {K : Subgroup H} (n : K.Normal) (ne : ¬K≤π.ker) :
    monolith G ≤ K.map π := by
  apply contained (n.map π onto)
  intro eq
  apply ne
  intro g hg
  exact MonoidHom.mem_ker.mpr (mem_bot.mp (eq.le (mem_map_of_mem π hg)))

lemma meet (a : Active G) (π : H →* G) (onto : Surjective π)
    {K L : Subgroup H} (nk : K.Normal) (nl : L.Normal) (x : ¬K≤π.ker) (y : ¬L≤π.ker) :
    ¬K⊓L≤π.ker := by
  intro le
  obtain ⟨u,v,ne⟩ := a
  obtain ⟨g,hg,eg⟩ := inside_image π onto nk x u.property
  obtain ⟨h,hh,eh⟩ := inside_image π onto nl y v.property
  have c := commutator_mem_commutator hg hh
  have e := MonoidHom.mem_ker.mp (le ⟨commutator_le_left K L c,commutator_le_right K L c⟩)
  rw [map_commutatorElement,eg,eh] at e
  exact ne (Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp e))


lemma factor {π : H →* G} {φ : H →* T} (p : Surjective π) (q : Surjective φ)
    (le : π.ker ≤ φ.ker) :
    ∃ v : G →* T, Surjective v ∧ ∀ x, v (π x) = φ x := by
  let v := π.liftOfRightInverseAux (surjInv p) (rightInverse_surjInv p) φ le
  have e (x) : v (π x) = φ x := MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _
  refine ⟨v,?_,e⟩
  intro t
  obtain ⟨x,rfl⟩ := q t
  exact ⟨π x,e x⟩

lemma match_epi [Finite G] {π φ : H →* G} (p : Surjective π) (q : Surjective φ)
    (le : π.ker ≤ φ.ker) :
    ∃ e : MulAut G, ∀ x, e (π x) = φ x := by
  obtain ⟨v,s,h⟩ := factor p q le
  exact ⟨MulEquiv.ofBijective v ⟨Finite.injective_iff_surjective.mpr s,s⟩,h⟩

open Finset Phases

theorem kernel_count [Fintype G] [Fintype H] {I : Type} [Fintype I] {R : ℕ}
    (card : Fintype.card H ≤ 2^R) (a : Active G)
    (π : I → H →* G) (p : ∀ i, Surjective (π i))
    (dif : Injective (fun i => (π i).ker)) : Fintype.card I ≤ R := by
  have sep {i j} (ne : i≠j) : ¬ (π i).ker ≤ (π j).ker := by
    intro le
    obtain ⟨e,h⟩ := match_epi (p i) (p j) le
    apply ne
    apply dif
    ext g
    change g ∈ (π i).ker ↔ g ∈ (π j).ker
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← h,e.map_eq_one_iff]
  have all (s : Finset I) : ∃ N : Subgroup H, N.Normal ∧
      2^s.card * Nat.card N ≤ Nat.card H ∧ ∀ i∉s, ¬ N ≤ (π i).ker := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⊤,inferInstance,by rw [card_empty,pow_zero,one_mul,Subgroup.card_top],?_⟩
      intro i _ le
      obtain ⟨x,y,ne⟩ := a
      obtain ⟨g,hg⟩ := p i x.val
      have e : x=1 := Subtype.ext (hg.symm.trans (MonoidHom.mem_ker.mp (le (mem_top g))))
      exact ne (e ▸ Commute.one_left _)
    | @insert i s hi ih =>
      obtain ⟨N,n,l,k⟩ := ih
      refine ⟨N ⊓ (π i).ker,inferInstance,?_,?_⟩
      · have t := Socle.twice (inf_le_left (a:=N) (b:=(π i).ker))
          (fun e => k i hi (e.trans inf_le_right))
        rw [card_insert_of_not_mem hi,pow_succ,mul_assoc]
        exact (Nat.mul_le_mul_left _ t).trans l
      intro j hj
      rw [mem_insert,not_or] at hj
      exact meet a _ (p j) n inferInstance (k j hj.2) (sep (Ne.symm hj.1))
  obtain ⟨N,_,h,_⟩ := all univ
  rw [card_univ,Nat.card_eq_fintype_card (α:=H)] at h
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  exact (Nat.le_mul_of_pos_right _ Nat.card_pos).trans (h.trans card)

theorem kernel_period [Fintype H] [Fintype G] {R n : ℕ} (a : Active G)
    (α : MulAut H) (π : H →* G) (p : Surjective π)
    (card : Fintype.card H ≤ 2^R) (pos : 0<n) (e : α^n=1) :
    let h := period α π
    0 < h ∧ h ≤ R ∧ ∃ β : MulAut G, (∀ x, β (π x) = π ((α^h) x)) ∧ h * orderOf β ∣ n := by
  let f (i : Fin (period α π)) := atTime α π i.val
  have dif : Injective (fun i => (f i).ker) := by
    intro i j hij
    apply Fin.ext
    apply (iterate_eq_iterate_iff_of_lt_minimalPeriod (f:=act α) (x:=π.ker) i.isLt j.isLt).mp
    rwa [act_iter,act_iter]
  have surj (i) : Surjective (f i) := p.comp (α^i.val).surjective
  have cap := kernel_count card a f surj dif
  rw [Fintype.card_fin] at cap
  have div := period_of_pow π e
  have fix := (return_iff α π _).mpr (dvd_refl (period α π))
  obtain ⟨β,hβ⟩ := match_epi (φ:=atTime α π (period α π)) p (p.comp (α^period α π).surjective)
    (show π.ker ≤ (atTime α π (period α π)).ker from fix.ge)
  exact ⟨Nat.pos_of_dvd_of_pos div pos,cap,β,hβ,return_order p (α:=α) hβ div e⟩

end
end DFA.Deep
