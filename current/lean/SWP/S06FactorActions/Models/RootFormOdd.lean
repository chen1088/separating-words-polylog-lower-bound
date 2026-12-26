import SWP.S06FactorActions.Models.RootFormPack

/-! # Surjectivity of the norm on the fixed field -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec)
variable {R : Type} [Field R] {a b d e h l m n q p r u : Nat}
open SWP.Pairing (unit)
variable {T : FinGroup m}
variable {σ : R ≃+* R}

section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
variable {U : Polar R (128+(h+h+b))}

theorem cyclic_power {G : Type} [CommGroup G] [Finite G] [IsCyclic G]
    (size : Nat.card G = a*b) {z : G} (fix : z^b = 1) : ∃ x : G, x^a = z := by
  have le : (powMonoidHom a : G →* G).range ≤ (powMonoidHom b : G →* G).ker := by
    rintro _ ⟨x,rfl⟩
    rw [MonoidHom.mem_ker,powMonoidHom_apply,powMonoidHom_apply,← pow_mul,← size]
    exact pow_card_eq_one'
  have pos : 0 < a := Nat.pos_of_ne_zero (fun e => by
    have h := Nat.card_pos (α:=G)
    rw [size,e,zero_mul] at h
    exact Nat.lt_irrefl _ h)
  have eq := Subgroup.eq_of_le_of_card_ge le (by
    rw [IsCyclic.card_powMonoidHom_ker,IsCyclic.card_powMonoidHom_range,size,
      Nat.gcd_eq_right (dvd_mul_left b a),Nat.gcd_eq_right (dvd_mul_right a b),
      Nat.mul_div_cancel_left _ pos])
  exact MonoidHom.mem_range.mp (show z ∈ (powMonoidHom a : G →* G).range from eq.symm ▸
    (show z ∈ (powMonoidHom b : G →* G).ker from fix))

theorem square_sub_one (big : 2 ≤ q) : q^2-1 = (q+1)*(q-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le big
  rw [show 2+n-1 = 1+n by omega]
  have a : (2+n)^2 = (2+n+1)*(1+n)+1 := by ring
  rw [a, Nat.add_sub_cancel]

theorem norm_exists [Fintype R] (big : 2 ≤ q) (size : Fintype.card R = q^2)
    {z : R} (nz : z ≠ 0) (eq : z^q = z) : ∃ c : Rˣ, c.val^q * c.val = z := by
  have card : Nat.card Rˣ = (q+1)*(q-1) := by
    rw [Nat.card_units,Nat.card_eq_fintype_card,size,square_sub_one big]
  have fix : (Units.mk0 z nz)^(q-1) = 1 := by
    apply Units.ext
    simp only [Units.val_one,Units.val_mk0,Units.val_pow_eq_pow_val]
    apply mul_right_cancel₀ nz
    rw [← pow_succ,show q-1+1 = q by omega,eq,one_mul]
  obtain ⟨x,h⟩ := cyclic_power card fix
  refine ⟨x,?_⟩
  have a := congrArg Units.val h
  simpa [pow_succ] using a

end

section

/-! ## Field twists of a Hermitian line -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
variable {U : Polar R (128+(h+h+b))}

theorem one_coordinate (small : b ≤ 1) (i : Fin b) (z : Vec R b) :
    z = z i • unit i := by
  funext j
  have e : j = i := Fin.ext (by omega)
  rw [e,Pi.smul_apply,Pairing.unit_eq,smul_eq_mul,mul_one]

theorem adjust_norm [Fintype R] (big : 2 ≤ q) (size : Fintype.card R = q^2)
    (σ : R ≃+* R) {a : R} (eq : a^q = a) : ∃ c : Rˣ, (c.val^q * c.val) * a = σ a := by
  by_cases z : a = 0
  · exact ⟨1,by rw [z,map_zero,mul_zero]⟩
  have nz : σ a / a ≠ 0 := div_ne_zero ((map_ne_zero _).mpr z) z
  have fix : (σ a / a)^q = σ a / a := by rw [div_pow,← map_pow,eq]
  obtain ⟨c,h⟩ := norm_exists big size nz fix
  exact ⟨c,by rw [h,div_mul_cancel₀ _ z]⟩

theorem line_pair (small : b ≤ 1) (i : Fin b) (z w : Vec R b) :
    U.B (tail h z) (tail h w) = (U.σ (z i) * w i) *
      U.B (tail h (unit i)) (tail h (unit i)) := by
  calc
    _ = U.B (tail h (z i • unit i)) (tail h (w i • unit i)) :=
      congrArg₂ U.B (congrArg (tail h) (one_coordinate small i z))
        (congrArg (tail h) (one_coordinate small i w))
    _ = _ := by rw [tail_scale,tail_scale,U.smul_left,U.smul_right,mul_assoc]

theorem unitary_tail [Fintype R] (big : 2 ≤ q) (size : Fintype.card R = q^2)
    (power : ∀ x, U.σ x = x^q) (sgn : U.eps = 1) (small : b ≤ 1)
    (σ : R ≃+* R) :
    ∃ w : Semi σ b, ∀ z z', U.B (tail h (w z)) (tail h (w z')) =
      σ (U.B (tail h z) (tail h z')) := by
  by_cases a : b = 0
  · exact ⟨Semi.twist σ b,fun z z' => by simp only [no_tail a,U.zero,map_zero]⟩
  let i : Fin b := ⟨0,by omega⟩
  let v := tail (R:=R) h (unit i)
  have fixed : U.B v v ^ q = U.B v v := by
    have z := U.reverse v v
    rwa [sgn,one_mul,power,eq_comm] at z
  obtain ⟨c,norm⟩ := adjust_norm big size σ fixed
  refine ⟨(Semi.twist σ _).trans (dilate _ c),fun z z' => ?_⟩
  rw [line_pair small i,line_pair small i z z',power,power,map_mul,map_mul,map_pow]
  change (c.val * σ (z i))^q * (c.val * σ (z' i)) * U.B v v = σ (z i)^q * σ (z' i) * σ (U.B v v)
  rw [mul_pow,← norm]
  ring

end

section

/-! ## Counting twisted unitary actions -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
variable {U : Polar R (128+(h+h+b))}

variable [Fintype R]

theorem unitary_twist (D : WittBasis U) (ft : FormType U .unitary) (big : 2 ≤ q)
    (size : Fintype.card R = q^2) (power : ∀ x, U.σ x = x^q) (small : b ≤ 1)
    (σ : R ≃+* R) : ∃ f : Semi σ (128+(h+h+b)), U.Similar f 1 := by
  cases ft with
  | hermitian off sgn =>
    obtain ⟨w,e⟩ := unitary_tail big size power sgn small σ
    refine ⟨_,extend_pair D off 1 w (fun x => by rw [power,power,map_pow])
      (by rw [Units.val_one,map_one]) (by rw [sgn,map_one]) ?_⟩
    intro z z'
    rw [e,Units.val_one,one_mul]

omit [Fintype R] in
theorem norm_iff (power : ∀ x, P.σ x = x^q) (c : Rˣ) :
    P.σ c.val * c.val = 1 ↔ c^(q+1) = 1 := by
  rw [power,← pow_succ,Units.ext_iff,Units.val_pow_eq_pow_val,Units.val_one]

theorem unitary_kernel (p : ImageMap (special U.isometries) T) (ft : FormType U .unitary)
    (big : 2 ≤ q) (size : Fintype.card R = q^2) (power : ∀ x, U.σ x = x^q) :
    Nat.gcd (128+(h+h+b)) (q+1) ≤ Nat.card p.hom.ker := by
  let n := Nat.gcd (128+(h+h+b)) (q+1)
  have dvd : n ∣ Fintype.card R-1 := by
    rw [size,square_sub_one big]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have a := p.lower n
  rw [Nat.gcd_eq_left dvd] at a
  apply a
  intro c eq
  cases ft with
  | hermitian off =>
    refine ⟨Polar.scalar_mem off ((norm_iff power _).mpr ?_),MonoidHom.mem_ker.mpr ?_⟩
    · exact orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_iff_pow_eq_one.mpr eq) (Nat.gcd_dvd_right _ _))
    rw [dilate_det]
    exact orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_iff_pow_eq_one.mpr eq) (Nat.gcd_dvd_left _ _))

theorem unitary_comparison (D : WittBasis U) (ft : FormType U .unitary)
    (big : 2 ≤ q) (size : Fintype.card R = q^2) (power : ∀ x, U.σ x = x^q)
    (small : b ≤ 1) (p : ImageMap (special U.isometries) T)
    (simple : SimpleQuotients.NonabelianSimple T) (planes : U.PlaneExtension)
    (idx : (special U.isometries).relIndex U.isometries = q+1)
    (upper : OrderBound R T (127+(h+h+b)) q b .unitary)
    (u : LinearGroup R (128+(h+h+b)) ≃ Fin l) :
    Offered.Comparison (spaceAction u) (inside u (special U.isometries)) T (quotientMap u p) := by
  apply single_multiplier (k:=.unitary) (q:=q) p simple D.first planes (.inr (.inl rfl))
    idx upper (fun _ => 1) (fun c => c^(q+1) = 1) (one_pow _)
    (unitary_twist D ft big size power small) (fun d => (norm_iff power d).mp)
  rw [outerFactor,scalars_card,indexSize,show 127+(h+h+b)+1 = 128+(h+h+b) by omega,
    Nat.gcd_eq_left (show q+1 ∣ Fintype.card R-1 by
      rw [size,square_sub_one big]; exact dvd_mul_right _ _),mul_comm]
  exact Nat.mul_le_mul_left _ (unitary_kernel p ft big size power)

end

section

/-! ## Orthogonal similarities on a remaining line -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
variable {U : Polar R (128+(h+h+b))}

theorem Polar.qscale (P : Polar R r) (q : P.quad = true) (s : R) (v) :
    P.Q (s • v) = s*s * P.Q v := by
  have a := (P.quadratic q).2.2 s v 0
  rwa [add_zero,P.qzero q,P.zero_right,mul_zero,zero_add,add_zero] at a

theorem q_line (q : U.quad = true) (small : b = 1) (i : Fin b) (z : Vec R b) :
    U.Q (tail h z) = z i * z i * U.Q (tail h (unit i)) := by
  calc
    _ = U.Q (tail h (z i • unit i)) :=
      congrArg U.Q (congrArg (tail h) (one_coordinate small.le i z))
    _ = _ := by rw [tail_scale,U.qscale q]

theorem odd_multiplier (D : WittBasis U) (q : U.quad = true) (small : b = 1)
    (σ : R ≃+* R) : ∃ a : Rˣ, ∃ f : Semi σ (128+(h+h+b)), U.Similar f a := by
  let i : Fin b := ⟨0,by omega⟩
  let z := U.Q (tail h (unit i))
  obtain ⟨a,eq⟩ : ∃ a : Rˣ, z = a.val * σ z := by
    by_cases e : z = 0
    · exact ⟨1,by rw [e,map_zero,mul_zero]⟩
    have nz := (map_ne_zero σ).mpr e
    exact ⟨Units.mk0 (z/σ z) (div_ne_zero e nz),(div_mul_cancel₀ _ nz).symm⟩
  refine ⟨a,_,extend_quadratic D q a (Semi.twist σ b) ?_⟩
  intro v
  rw [q_line q small i v,q_line q small i,map_mul,map_mul]
  change σ (v i) * σ (v i) * z = a.val * (σ (v i) * σ (v i) * σ z)
  exact (congrArg (σ (v i) * σ (v i) * ·) eq).trans (mul_left_comm _ _ _)

theorem odd_comparison [Fintype R] (D : WittBasis U) (onQ : U.quad = true)
    (small : b = 1) (p : ImageMap ⁅U.isometries,U.isometries⁆ T)
    (simple : SimpleQuotients.NonabelianSimple T) (planes : U.PlaneExtension)
    (idx : Subgroup.relIndex ⁅U.isometries,U.isometries⁆ U.isometries =
      2*Nat.gcd 2 (Fintype.card R-1))
    (upper : OrderBound R T (64+h+b/2) (Fintype.card R) b .orthogonal)
    (u : LinearGroup R (128+(h+h+b)) ≃ Fin l) :
    Offered.Comparison (spaceAction u) (inside u ⁅U.isometries,U.isometries⁆)
      T (quotientMap u p) := by
  choose a ex using odd_multiplier D onQ small
  apply single_multiplier (k:=.orthogonal) (q:=Fintype.card R) p simple D.first planes
    (.inr (.inr rfl)) idx upper a (fun c => c^2 = 1) (one_pow _) ex
  · intro d eq
    rw [(U.quadratic onQ).1] at eq
    rwa [Units.ext_iff,Units.val_pow_eq_pow_val,sq,Units.val_one]
  have : Finite (LinearGroup R (128+(h+h+b))) := finiteGL
  rw [outerFactor,ite_eq_left small,scalars_card,indexSize]
  exact Nat.le_mul_of_pos_right _ Nat.card_pos

end

end SWP.ClassicalGeometry
