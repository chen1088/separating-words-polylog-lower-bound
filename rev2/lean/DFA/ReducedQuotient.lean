import DFA.FactorKernel
import DFA.AffineAtom
import DFA.OrderCodes

/-!
# Alternating quotients of primitive groups with trivial solvable radical
-/
namespace DFA.DiameterProof.Cubic.Factors
noncomputable section
open Classical Function Equiv Subgroup Socle Verification Sampling
variable {n : ℕ} {U : Subgroup (Perm (Fin n))}
  {F : Type} [Fintype F] [DecidableEq F] {p : U →* alternatingGroup F}

lemma alt_card (lo : 2 ≤ Fintype.card F) :
    2 * Nat.card (alternatingGroup F) = (Fintype.card F).factorial := by
  haveI := Fintype.one_lt_card_iff_nontrivial.mp (show 1<Fintype.card F from lo)
  rw [Nat.card_eq_fintype_card,two_mul_card_alternatingGroup,Fintype.card_perm]

lemma alt_large (big : 16*bits n < Fintype.card F) :
    2*(n*bits n) < Nat.card (alternatingGroup F) := by
  have pos := bits_pos n
  have u : n*bits n ≤ 2^(bits n+bits n) := by
    rw [pow_add]
    exact Nat.mul_le_mul (bits_up n).le Nat.lt_two_pow_self.le
  have v : 8*(n*bits n) < 2^Fintype.card F := by
    apply (Nat.mul_le_mul_left 8 u).trans_lt
    rw [show (8:ℕ)=2^3 by decide,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have l := Serial.factorial (Fintype.card F)
  rw [← alt_card (F:=F) (by omega)] at l
  omega

lemma alt_many {d : ℕ} (big : 16*bits n < Fintype.card F) (sm : d ≤ 2*Nat.log 2 n) :
    d.factorial < Nat.card (alternatingGroup F) := by
  have b := bits_pos n
  have lt : d+1 < Fintype.card F := by unfold bits at *; omega
  have h := Nat.factorial_lt_of_lt (by omega) lt
  rw [← alt_card (F:=F) (by omega),Nat.factorial_succ] at h
  by_cases dp : d=0
  · subst d
    have z := (Nat.factorial_le (m:=3) (n:=Fintype.card F) (by omega))
    rw [← alt_card (F:=F) (by omega)] at z
    norm_num [Nat.factorial] at z ⊢
    omega
  have m := Nat.mul_le_mul_right d.factorial (show 2≤d+1 by omega)
  omega

lemma atom_killed (s : Surjective p) (tr : transitive p.ker) (x : Fin n)
    (big : 16*bits n < Fintype.card F) {N : Subgroup U} (m : Atom ⊤ N) :
    N ≤ p.ker := by
  have b := bits_pos n
  letI := Alt.alt_simple (E:=F) (by omega)
  haveI := m.normal
  refine (either s N).resolve_right ?_
  intro onto
  have dis : N⊓p.ker=⊥ := by
    by_contra ne
    have eq := m.least _ inf_le_left (common_normalizer m.norm le_normalizer_of_normal) ne
    have le : N≤p.ker := eq.ge.trans inf_le_right
    obtain ⟨z,nz⟩ := exists_ne (1 : alternatingGroup F)
    obtain ⟨g,hg⟩ := onto z
    exact nz (hg.symm.trans (MonoidHom.mem_ker.mp (le g.property)))
  have cent : N ≤ centralizer (p.ker : Set U) := by
    apply commutator_eq_bot_iff_le_centralizer.mp
    apply bot_unique
    exact (le_inf (commutator_le_left _ _) (commutator_le_right _ _)).trans dis.le
  have k := (Nat.card_le_card_of_surjective _ onto).trans (centralizer_bound tr x cent)
  have nn : n ≤ n * bits n := Nat.le_mul_of_pos_right _ b
  have r := alt_large big
  omega

lemma component_size (u : Pieces U) : Fintype.card u.val ≤ 2^(n*bits n) := by
  have m := (Fintype.card_le_of_injective _ u.val.subtype_injective).trans
    (Fintype.card_le_of_injective _ U.subtype_injective)
  apply (m.trans (Descent.perm_size n)).trans
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (bits_up _).le _

theorem reduced_bound (koh : Reference.Kohl) (prim : MulAction.IsPreprimitive U (Fin n))
    (red : Reduced U) (s : Surjective p) (tr : transitive p.ker)
    (x : Fin n) (other : ∃ y, x ≠ y) : Fintype.card F ≤ 16*bits n := by
  by_contra! big
  have b := bits_pos n
  letI := Alt.alt_simple (E:=F) (by omega)
  have na := Alt.alt_nonab (E:=F) (by omega)
  have cnt := component_count red (full_socle prim x other) x
  let K := (arrange U).ker
  let v := p.comp K.subtype
  have onto : Surjective v := by
    refine (either s (arrange U).ker).resolve_left ?_
    intro le
    have h := size s le
    rw [Nat.card_perm,Nat.card_eq_fintype_card (α:=Fin _),Fintype.card_fin] at h
    exact (not_le_of_gt (alt_many big cnt)) h
  obtain ⟨a,le⟩ := one_factor onto na (fun a : Pieces U => (onPiece a).ker)
    (fun _ => inferInstance) (fun g hg => jointly_faithful red g hg)
  have killed : a.val ≤ p.ker := by
    obtain ⟨N,m,w⟩ := a.property
    exact w.sub.trans (atom_killed s tr x big m)
  haveI : IsSimpleGroup a.val := a.property.simple
  obtain ⟨O,gr,ft,cap,f,l⟩ := Reference.outer_of_kohl koh a.val
    (a.property.nonabelian red) _ (component_size a)
  have inc : (f.comp (onPiece a)).ker ≤ v.ker := by
    intro g hg
    obtain ⟨z,eq⟩ := l (show onPiece a g ∈ f.ker from hg)
    let k : K := ⟨z.val,pieces_fixed a z.property⟩
    have act : onPiece a k = MulAut.conj z := MulEquiv.ext fun _ => Subtype.ext rfl
    have u : v (g*k⁻¹)=1 := by
      apply le
      rw [MonoidHom.mem_ker,map_mul,map_inv,act,eq,mul_inv_cancel]
    have kz : v k=1 := killed z.property
    rw [map_mul,map_inv,kz,inv_one,mul_one] at u
    exact u
  have e := size onto inc
  rw [Nat.card_eq_fintype_card (α:=O)] at e
  exact (not_le_of_gt (alt_large big)) (e.trans cap)

end
end DFA.DiameterProof.Cubic.Factors
