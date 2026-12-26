import SWP.S06FactorActions.Models.RootBinaryForm

/-! # Anticommuting isometries on hyperbolic planes -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec)
variable {R : Type} [Field R] {a b d e h l m n t q p r u : Nat}
variable {T : FinGroup m}
variable {K : Subgroup (LinearGroup R r)} {σ : R ≃+* R}

section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
open SWP.LinearSeries (pair front back front_pair back_pair pair_parts)
variable {U : Polar R (128+(h+h+b))}

abbrev Plane (R : Type) (d : Nat) := Vec R d × Vec R d

def productForm (p : Plane R d) := dot p.1 p.2

def Anti {M : Type} [AddCommGroup M] [Module R M] (f : M → R) :=
  ∃ s t : M ≃ₗ[R] M, (∀ x, f (s x) = f x) ∧ (∀ x, f (t x) = f x) ∧
    ∀ x, s (t x) = -t (s x)

theorem minus_root [Finite R] (dv : 4 ∣ Nat.card R-1) :
    ∃ c : Rˣ, c.val ^ 2 = -1 := by
  obtain ⟨n,h⟩ := dv
  have size : Nat.card Rˣ = 2*(2*n) := by rw [Nat.card_units,h]; omega
  obtain ⟨c,eq⟩ := cyclic_power size (z:=-1) (by rw [pow_mul,neg_one_sq,one_pow])
  exact ⟨c,by simpa using congrArg Units.val eq⟩

theorem dot_scale (s t : R) (x y : Vec R d) :
    dot (s • x) (t • y) = s*t*dot x y := by
  rw [dot_smul,show dot x (t • y) = t * dot x y from pairing_right id t x y,mul_assoc]

theorem dot_swap (x y : Vec R d) : dot x y = dot y x :=
  Pairing.total_congr fun _ => mul_comm _ _

theorem hyperbolic_sqrt [Finite R] (dv : 4 ∣ Nat.card R-1) :
    Anti (productForm (R:=R) (d:=d)) := by
  obtain ⟨c,h⟩ := minus_root (R:=R) dv
  refine ⟨LinearEquiv.prodComm _ _ _,(dilate _ c).prodCongr (dilate _ (-c)),?_,?_,?_⟩
  · intro x
    exact dot_swap _ _
  · intro x
    change dot (c.val • x.1) ((-c).val • x.2) = dot x.1 x.2
    rw [dot_scale,Units.val_neg,mul_neg,← sq,h,neg_neg,one_mul]
  intro x
  change ((-c).val • x.2,c.val • x.1) = -(c.val • x.2,(-c).val • x.1)
  apply Prod.ext <;> simp [neg_smul]

end

section

/-! ## Anticommuting maps on two equal orthogonal summands -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
open SWP.LinearSeries (pair front back front_pair back_pair pair_parts)
variable {U : Polar R (128+(h+h+b))}

section

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] {f : M → R}
  {g : N → R}

theorem Anti.transport (a : Anti f) (u : M ≃ₗ[R] N) (eq : ∀ x, g (u x) = f x) :
    Anti g := by
  obtain ⟨s,t,h,k,p⟩ := a
  refine ⟨(u.symm.trans s).trans u,(u.symm.trans t).trans u,?_,?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := u.surjective x
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,u.symm_apply_apply,eq,h,eq]
  · intro x
    obtain ⟨x,rfl⟩ := u.surjective x
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,u.symm_apply_apply,eq,k,eq]
  intro x
  simp only [LinearEquiv.trans_apply,u.symm_apply_apply,p,map_neg]

theorem Anti.add (a : Anti f) (b : Anti g) : Anti (fun p : M × N => f p.1 + g p.2) := by
  obtain ⟨s,t,h,k,p⟩ := a
  obtain ⟨u,v,i,j,q⟩ := b
  refine ⟨s.prodCongr u,t.prodCongr v,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · simp only [LinearEquiv.prodCongr_apply,h,i]
  · simp only [LinearEquiv.prodCongr_apply,k,j]
  simp only [LinearEquiv.prodCongr_apply,p,q]
  rfl

theorem Anti.double (even : ∀ x, f (-x) = f x) : Anti (fun p : M × M => f p.1 + f p.2) := by
  refine ⟨LinearEquiv.prodComm _ _ _,(LinearEquiv.refl R M).prodCongr (LinearEquiv.neg R),
    fun x => add_comm _ _,fun x => ?_,fun x => ?_⟩
  · exact congrArg (f x.1 + ·) (even _)
  change (-x.2,x.1) = -(x.2,-x.1)
  exact Prod.ext rfl (neg_neg _).symm

end

def doublePlane (R : Type) [Field R] (d : Nat) :
    (Plane R d × Plane R d) ≃ₗ[R] Plane R (d+d) where
  toFun x := (pair x.1.1 x.2.1,pair x.1.2 x.2.2)
  invFun y := ((front y.1,front y.2),(back y.1,back y.2))
  left_inv _ := by simp only [front_pair,back_pair]
  right_inv _ := by simp only [pair_parts]
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,pair_add]; rfl
  map_smul' s x := by simp only [Prod.smul_fst,Prod.smul_snd,pair_smul,RingHom.id_apply]; rfl

theorem hyperbolic_double (even : Even d) : Anti (productForm (R:=R) (d:=d)) := by
  obtain ⟨n,rfl⟩ := even
  have h (x : Plane R n) : productForm (-x) = productForm x := by
    change dot (-x.1) (-x.2) = dot x.1 x.2
    simpa only [neg_one_smul,neg_mul_neg,one_mul] using dot_scale (-1) (-1) x.1 x.2
  refine (Anti.double h).transport (doublePlane R n) ?_
  intro x
  change dot (pair x.1.1 x.2.1) (pair x.1.2 x.2.2) = _
  rw [dot_parts (a:=n) (b:=n),front_pair,front_pair,back_pair,back_pair]
  rfl

end

section

/-! ## Realizing minus the identity as a commutator -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
open SWP.LinearSeries (pair front back front_pair back_pair pair_parts)
variable {U : Polar R (128+(h+h+b))}

theorem Anti.empty {M : Type} [AddCommGroup M] [Module R M] [Subsingleton M] (f : M → R) :
    Anti f :=
  ⟨LinearEquiv.refl _ _,LinearEquiv.refl _ _,fun _ => rfl,fun _ => rfl,
    fun _ => Subsingleton.elim _ _⟩

theorem tail_vacuous (small : b = 0) :
    Anti (fun x : Vec R b => U.Q (tail h x)) := by
  subst b
  exact Anti.empty _

attribute [local irreducible] blocks pack in
theorem join_anti (D : WittBasis U) (q : U.quad = true)
    (a : Anti (productForm (R:=R) (d:=64+h)))
    (w : Anti (fun z : Vec R b => U.Q (tail h z))) : Anti U.Q := by
  refine (a.add w).transport
    ((LinearEquiv.prodAssoc R _ _ _).trans (blocks h b)) ?_
  rintro ⟨⟨x,y⟩,z⟩
  change U.Q (blocks h b (x,y,z)) = _
  rw [blocks_apply,D.qFormula q]
  rfl

theorem Anti.commutator (q : P.quad = true) (a : Anti P.Q) :
    dilate r (-1) ∈ ⁅P.isometries,P.isometries⁆ := by
  obtain ⟨s,t,h,k,p⟩ := a
  have inJ (u : LinearGroup R r) (g : ∀ v, P.Q (u v) = P.Q v) : u ∈ P.isometries := by
    rw [P.preserves_iff]
    simp only [Polar.measure,q,ite_true,g,implies_true]
  have eq : s*t = dilate r (-1) * (t*s) := by
    apply LinearEquiv.ext
    intro v
    rw [mul_apply_eq_comp,mul_apply_eq_comp,dilate_apply,mul_apply_eq_comp,Units.val_neg,
      Units.val_one,neg_one_smul,p]
  have step := Subgroup.commutator_mem_commutator (inJ _ h) (inJ _ k)
  rw [commutatorElement_def,eq,mul_assoc _ (t*s),mul_assoc t s, mul_inv_cancel,
    mul_one,mul_assoc,mul_inv_cancel,mul_one] at step
  exact step

end

section

/-! ## A quarter-turn of norm one in the nonsplit plane -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
open SWP.LinearSeries (pair front back front_pair back_pair pair_parts)
variable {U : Polar R (128+(h+h+b))}
variable {E : Type} [Field E] [Algebra R E] [Finite E] [Fintype R]

theorem extension_size (dim : Module.finrank R E = 2) :
    Nat.card E = (Fintype.card R)^2 := by
  let _ : Fintype E := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=R),dim]

theorem quadratic_norm (dim : Module.finrank R E = 2) (x : E) :
    algebraMap R E (Algebra.norm R x) = x ^ (Fintype.card R+1) := by
  have big : 2 ≤ Fintype.card R := Fintype.one_lt_card
  rw [FiniteField.algebraMap_norm_eq_pow,extension_size dim,Nat.card_eq_fintype_card,
    square_sub_one big,Nat.mul_div_cancel _ (by omega)]

theorem norm_rotation (dim : Module.finrank R E = 2) (q : 4 ∣ Fintype.card R + 1) :
    ∃ c : Eˣ, Algebra.norm R c.val = 1 ∧ c.val^(Fintype.card R) = -c.val := by
  have dvd : 4 ∣ Nat.card E - 1 := by
    rw [extension_size dim,square_sub_one Fintype.one_lt_card]
    exact dvd_mul_of_dvd_left q _
  obtain ⟨c,h⟩ := minus_root (R:=E) dvd
  have e : c.val^4 = 1 := by rw [show 4 = 2*2 by rfl,pow_mul,h,neg_one_sq]
  have v : c.val^(Fintype.card R+1) = 1 := by
    obtain ⟨n,eq⟩ := q
    rw [eq,pow_mul,e,one_pow]
  refine ⟨c,(algebraMap R E).injective ?_,?_⟩
  · rw [quadratic_norm dim,v,map_one]
  apply mul_right_cancel₀ c.ne_zero
  rw [← pow_succ,v,neg_mul,← sq,h,neg_neg]

theorem norm_anti (dim : Module.finrank R E = 2) (q : 4 ∣ Fintype.card R + 1) (a : Rˣ) :
    Anti (fun x : E => a.val * Algebra.norm R x) := by
  obtain ⟨c,one,rev⟩ := norm_rotation dim q
  let s := FiniteField.frobeniusAlgEquivOfAlgebraic R E
  refine ⟨s.toLinearEquiv,(LinearEquiv.smulOfUnit (M:=E) c).restrictScalars R,?_,?_,?_⟩
  · intro x
    apply congrArg (a.val * ·)
    exact norm_twist (RingEquiv.refl R) s.toRingEquiv s.commutes x
  · intro x
    change a.val * Algebra.norm R (c.val * x) = _
    rw [map_mul,one,one_mul]
  intro x
  change (c.val * x)^Fintype.card R = -(c.val * x^Fintype.card R)
  rw [mul_pow,rev,neg_mul]

end

section

/-! ## Residues determining the central signs in even dimension -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
open SWP.LinearSeries (pair front back front_pair back_pair pair_parts)
variable {U : Polar R (128+(h+h+b))}

theorem residue_odd {x : Nat} (odd : x % 2 = 1) (n : Nat) :
    x^n % 4 = if n%2 = 0 then 1 else x%4 := by
  have a : x^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    rcases (show x%4 = 1 ∨ x%4 = 3 by omega) with h|h <;> rw [h]
  have b : x^(2*(n/2)) % 4 = 1 := by
    rw [pow_mul,Nat.pow_mod,a,one_pow]; rfl
  split
  · have h : n = 2*(n/2) := by omega
    exact (congrArg (fun i => x^i % 4) h).trans b
  have h : n = 2*(n/2)+1 := by omega
  refine (congrArg (fun i => x^i % 4) h).trans ?_
  rw [pow_succ,Nat.mul_mod,b,one_mul,Nat.mod_mod]

def signedOrder (q r b : Nat) := if b = 0 then q^r-1 else q^r+1

theorem signed_parity (big : 2 ≤ q) (pos : 0 < r) :
    signedOrder q r b % 2 = (q-1)%2 := by
  have high : 0 < q^r := Nat.pow_pos (by omega)
  have p : q^r % 2 = q % 2 := by
    rw [Nat.pow_mod]
    rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with a|a
    · rw [a,zero_pow pos.ne']; rfl
    rw [a,one_pow]; rfl
  unfold signedOrder
  split <;> omega

theorem fourth_cases (big : 2 ≤ q) (pos : 0 < r)
    (dv : 4 ∣ signedOrder q r b) :
    (b = 0 ∧ (Even r ∨ 4 ∣ q-1)) ∨ (b ≠ 0 ∧ Odd r ∧ 4 ∣ q+1) := by
  have h := signed_parity (b:=b) big pos
  have odd : q%2 = 1 := by omega
  have a := residue_odd odd r
  have high : 0 < q^r := Nat.pow_pos (by omega)
  rw [Nat.even_iff,Nat.odd_iff]
  unfold signedOrder at dv
  split at dv <;> split at a <;> omega

theorem signed_gcd (big : 2 ≤ q) (pos : 0 < r) (nonzero : 0 < n)
    (extra : 4 ∣ signedOrder q r b → Nat.gcd 2 (q-1) ≤ n) :
    Nat.gcd 4 (signedOrder q r b) ≤ Nat.gcd 2 (q-1) * n := by
  have p := signed_parity (b:=b) big pos
  let t := signedOrder q r b
  change t%2 = _ at p
  change 4 ∣ t → _ at extra
  change Nat.gcd 4 t ≤ _
  rw [Nat.gcd_rec 4 t,Nat.gcd_rec 2 (q-1)]
  rcases (show t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 by omega) with a|a|a|a
  · have d : 2 ≤ n := by
      have e := extra (by omega)
      rwa [Nat.gcd_eq_left (show 2 ∣ q-1 by omega)] at e
    rw [a,show (q-1)%2=0 by omega]
    norm_num
    omega
  · rw [a,show (q-1)%2=1 by omega]
    norm_num
    exact nonzero
  · rw [a,show (q-1)%2=0 by omega]
    norm_num
    omega
  rw [a,show (q-1)%2=1 by omega]
  norm_num
  exact nonzero

end

section

/-! ## The required central signs belong to the derived subgroup -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
open SWP.LinearSeries (pair front back front_pair back_pair pair_parts)
variable {U : Polar R (128+(h+h+b))}

theorem binary_anti [Fintype R] {W : Polar R (128+(h+h+2))}
    (q : W.quad = true) (anis : ∀ z : Vec R 2, W.Q (tail h z) = 0 → z = 0)
    (dvd : 4 ∣ Fintype.card R + 1) : Anti (fun z : Vec R 2 => W.Q (tail h z)) := by
  cases binary_field q anis with
  | model dim g a eq => exact (norm_anti dim dvd a).transport g eq

theorem central_sign [Fintype R] (D : WittBasis U) (q : U.quad = true)
    (anis : ∀ z : Vec R b, U.Q (tail h z) = 0 → z = 0) (even : b ≠ 1)
    (dv : 4 ∣ signedOrder (Fintype.card R) (64+h+b/2) b) :
    dilate (128+(h+h+b)) (-1) ∈ ⁅U.isometries,U.isometries⁆ := by
  apply Anti.commutator q
  rcases fourth_cases Fintype.one_lt_card (by omega) dv with ⟨z,a⟩|⟨pos,o,q₄⟩
  · refine join_anti D q ?_ (tail_vacuous z)
    rcases a with a|a
    · apply hyperbolic_double
      rw [z,Nat.zero_div,add_zero] at a
      exact a
    apply hyperbolic_sqrt
    rwa [Nat.card_eq_fintype_card]
  have hb := D.tail
  have e : b = 2 := by omega
  subst b
  apply join_anti D q _ (binary_anti q anis q₄)
  apply hyperbolic_double
  rw [Nat.odd_iff] at o
  rw [Nat.even_iff]
  omega

theorem even_kernel [Fintype R] (D : WittBasis U) (q : U.quad = true)
    (anis : ∀ z : Vec R b, U.Q (tail h z) = 0 → z = 0) (even : b ≠ 1)
    (p : ImageMap ⁅U.isometries,U.isometries⁆ T) :
    Nat.gcd 4 (signedOrder (Fintype.card R) (64+h+b/2) b) ≤
      Nat.gcd 2 (Fintype.card R-1) * Nat.card p.hom.ker := by
  have : Finite (LinearGroup R (128+(h+h+b))) := finiteGL
  apply signed_gcd Fintype.one_lt_card (by omega) Nat.card_pos
  intro dv
  apply p.lower 2
  intro c hc
  have eq := congrArg Units.val hc
  rw [Units.val_pow_eq_pow_val,Units.val_one,sq_eq_one_iff] at eq
  rcases eq with eq|eq
  · have a : dilate (128+(h+h+b)) c = 1 := by
      apply LinearEquiv.ext
      intro x
      rw [dilate_apply,eq,one_smul]
      rfl
    rw [a]
    exact Subgroup.one_mem _
  have a : c = -1 := Units.ext (by rw [Units.val_neg,Units.val_one,eq])
  rw [a]
  exact central_sign D q anis even dv

end

section

/-! ## Comparison for both types in even orthogonal dimension -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
open SWP.LinearSeries (pair front back front_pair back_pair pair_parts)
variable {U : Polar R (128+(h+h+b))}

theorem even_comparison [Fintype R] (D : WittBasis U) (onQ : U.quad = true)
    (anis : ∀ z : Vec R b, U.Q (tail h z) = 0 → z = 0) (even : b ≠ 1)
    (p : ImageMap ⁅U.isometries,U.isometries⁆ T)
    (simple : SimpleQuotients.NonabelianSimple T) (planes : U.PlaneExtension)
    (idx : Subgroup.relIndex ⁅U.isometries,U.isometries⁆ U.isometries =
      2*Nat.gcd 2 (Fintype.card R-1))
    (upper : OrderBound R T (64+h+b/2) (Fintype.card R) b .orthogonal)
    (u : LinearGroup R (128+(h+h+b)) ≃ Fin l) :
    Offered.Comparison (spaceAction u) (inside u ⁅U.isometries,U.isometries⁆)
      T (quotientMap u p) := by
  have ex : Multipliers U (fun _ a => a) := by
    have a := D.tail
    rcases (show b = 0 ∨ b = 2 by omega) with z|z
    · exact split_multipliers D onQ z
    subst b
    exact binary_multipliers D onQ anis
  apply all_multipliers (k:=.orthogonal) (q:=Fintype.card R) p simple D.first planes
    (.inr (.inr rfl)) idx upper ex
  rw [outerFactor,ite_eq_right even,indexSize,mul_assoc]
  exact Nat.mul_le_mul_left 2 (even_kernel D onQ anis even p)

end

end SWP.ClassicalGeometry
