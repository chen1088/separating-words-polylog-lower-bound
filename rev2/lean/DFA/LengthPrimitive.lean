import DFA.LengthLinear
import DFA.AffineAction

/-!
# Composition length of a primitive permutation group

Use the conjugation action on a minimal abelian normal subgroup
in the affine case. The kernel centralizes a transitive subgroup
and has order at most the degree.
-/
namespace DFA.Revision.Composition
noncomputable section
open Classical Function Socle Subgroup Equiv Verification Module Solvable DiameterProof.Cubic.Affine
variable {n : ℕ} {U : Subgroup (Perm (Fin n))}

theorem affine_cost (k : Reference.Kohl) (ih : Smaller n)
    (prim : Descent.Primitive U.subtype) (bad : ¬Reduced U) (x : Fin n) :
    len U≤128*Nat.log 2 n := by
  obtain ⟨M,a,tr,ab⟩ := affine_atom (Reference.standard_primitive prim) bad
  obtain ⟨q,hq,ex⟩ := prime_exponent a ab
  letI := a.normal
  letI : Fact q.Prime := ⟨hq⟩
  letI : CommGroup M := { (inferInstance : Group M) with
    mul_comm := fun u v => Subtype.ext (mem_centralizer_iff.mp (ab v.property) _ u.property) }
  letI : Module (ZMod q) (Additive M) :=
    AddCommGroup.zmodModule (n:=q) (fun y => show y.toMul^q=1 from ex y.toMul)
  haveI : Nontrivial M := (nontrivial_iff_ne_bot _).mpr a.ne
  let r : U →* End (ZMod q) (Additive M) := {
    toFun := fun g => (linear (q:=q) (action M g)).toLinearMap
    map_one' := LinearMap.ext fun v => by
      change Additive.ofMul ((action M 1) v.toMul)=v
      rw [map_one]
      rfl
    map_mul' := fun g h => LinearMap.ext fun v => by
      change Additive.ofMul ((action M (g*h)) v.toMul)=_
      rw [map_mul]
      rfl }
  have faithful : r.toHomUnits.ker ≤ centralizer (M : Set U) := by
    intro g hg
    have e : r g=1 := congrArg Units.val (MonoidHom.mem_ker.mp hg)
    apply (action_one M).mp
    apply MulEquiv.ext
    intro y
    exact congrArg (fun z : End (ZMod q) (Additive M) => (z (Additive.ofMul y)).toMul) e
  have small := centralizer_bound tr x faithful
  have ir : Irred r := by
    intro W st
    let L : Subgroup M := {
      carrier := {y | Additive.ofMul y∈W}
      one_mem' := W.zero_mem
      mul_mem' := fun ha hb => W.add_mem ha hb
      inv_mem' := fun ha => W.neg_mem ha }
    let D := L.map M.subtype
    have norm : D.Normal := by
      constructor
      rintro _ ⟨y,hy,rfl⟩ g
      exact ⟨action M g y,st g _ hy,rfl⟩
    by_cases zero : D=⊥
    · left
      apply bot_unique
      intro v hv
      have e : v.toMul.val∈D := ⟨v.toMul,hv,rfl⟩
      rw [Submodule.mem_bot]
      exact congrArg Additive.ofMul (show v.toMul=1 from Subtype.ext (mem_bot.mp (zero.le e)))
    right
    have eq := a.least D (map_subtype_le _) (normalizer_eq_top_iff.mpr norm).ge zero
    apply top_unique
    intro v _
    have hv : v.toMul.val ∈ D := eq.ge v.toMul.property
    obtain ⟨y,hy,e⟩ := hv
    have t : y=v.toMul := Subtype.ext e
    exact show v.toMul∈L from t ▸ hy
  have cap : Nat.card (Additive M) ≤ n := by
    rw [Nat.card_congr Additive.ofMul.symm]
    exact centralizer_bound tr x ab
  have u := by_image (linear_length (ZMod q) k ih _) cap ir
  have le := Nat.log_mono_right (b:=2) cap
  have b := (by_order _).trans (Nat.log_mono_right (b:=2) small)
  have h := split r.toHomUnits
  omega

theorem primitive_length (k : Reference.Kohl) (n : ℕ) : ForPrimitive n := by
  apply by_degree _ n
  intro d ih U lo prim
  by_cases s : d<8
  · exact tiny U s
  by_cases red : Reduced U
  · exact (reduced_cost k ih red (by omega) prim).trans (by omega)
  exact affine_cost k ih prim red ⟨0,by omega⟩

/-- The coarser composition series estimate needed in the proof. -/
theorem primitive_series (k : Reference.Kohl) (n : ℕ) (U : Subgroup (Descent.Sym n))
    (lo : 2≤n) (prim : Descent.Primitive U.subtype) :
    ∃ c≤128*Nat.log 2 n, Descent.Factors U c :=
  ⟨len U,primitive_length k n U lo prim,series U⟩

end
end DFA.Revision.Composition
