import SWP.S06FactorActions.Models.RootCountCover

/-! # Semilinear similarities normalize the classical groups -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Kind)
variable {R : Type} [Field R] {a b d e h l m n t q p r u : Nat}
open SWP.Pairing (unit)
open SWP.LinearSeries (Linear)
variable {T : FinGroup m}
variable {K : Subgroup (LinearGroup R r)} {σ τ : R ≃+* R}

section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (pairing dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}

namespace Polar

def Similar (P : Polar R r) (f : Semi σ r) (c : Rˣ) :=
  ∀ x y, P.measure (f x) (f y) = c.val * σ (P.measure x y)

theorem Similar.pair (a : P.Similar f c) (x y) :
    P.B (f x) (f y) = c.val * σ (P.B x y) := by
  cases h : P.quad with
  | false =>
    have e := a x y
    simpa only [measure,h,Bool.false_eq_true,ite_false] using e
  | true =>
    have eq (z) : P.Q (f z) = c.val * σ (P.Q z) := by
      simpa only [measure,h,ite_true] using a z z
    have g := eq (x+y)
    rw [map_add,P.add_value h,P.add_value h,eq,eq,map_add,map_add,mul_add,mul_add] at g
    exact add_left_cancel (add_left_cancel g)

theorem Similar.pre (a : P.Similar f c) (g : P.isometries) : P.Similar (g.val.trans f) c := by
  intro x y
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,a,(P.preserves_iff _).mp g.property]

theorem Similar.normalize (a : P.Similar f c) :
    P.isometries.map (Semi.action f) ≤ P.isometries := by
  rintro _ ⟨g,hg,rfl⟩
  apply (P.preserves_iff _).mpr
  intro x y
  obtain ⟨x,rfl⟩ := f.surjective x
  obtain ⟨y,rfl⟩ := f.surjective y
  rw [Semi.intertwine,Semi.intertwine,a,a,(P.preserves_iff _).mp hg]

theorem Similar.derived (a : P.Similar f c) :
    (⁅P.isometries,P.isometries⁆ : Subgroup _).map (Semi.action f) ≤
      ⁅P.isometries,P.isometries⁆ := by
  rw [Subgroup.map_commutator]
  exact Subgroup.commutator_mono a.normalize a.normalize

theorem Similar.special (a : P.Similar f c) :
    (ClassicalGeometry.special P.isometries).map (Semi.action f) ≤
      ClassicalGeometry.special P.isometries := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨a.normalize (Subgroup.mem_map.mpr ⟨x,hx.1,rfl⟩),MonoidHom.mem_ker.mpr ?_⟩
  exact Semi.matrix_special false f x (MonoidHom.mem_ker.mp hx.2)

end Polar

end

section

/-! ## Reading a multiplier and its change under a scalar -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (pairing dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
variable {D : Polar R (128+e)} {L : Type} {k : Kind} {K : Subgroup (LinearGroup R (128+e))}
open Choices (Twists)

theorem Polar.pair_scale (P : Polar R r) (t : R) (x y) :
    P.B (t • x) (t • y) = P.σ t * t * P.B x y := by
  rw [P.smul_left,P.smul_right,mul_assoc]

theorem Polar.Similar.ambiguity (fr : Frame D)
    {f g : Semi σ (128+e)} {a b : Rˣ} (u : D.Similar f a) (v : D.Similar g b)
    (d : Rˣ) (eq : ∀ x, f x = d.val • g x) :
    a.val = D.σ d.val * d.val * b.val := by
  have h := u.pair (unit (pos e 0)) (unit (negPos e 0))
  rw [eq,eq,D.pair_scale,v.pair,fr.left,Pairing.unit_eq,map_one,mul_one,mul_one] at h
  exact h.symm

def Multipliers (D : Polar R (128+e)) (a : (R ≃+* R) → L → Rˣ) :=
  ∀ σ t, ∃ f : Semi σ (128+e), D.Similar f (a σ t)

def FormSubgroup (D : Polar R (128+e)) (K : Subgroup (LinearGroup R (128+e))) :=
  K = D.isometries ∨ K = special D.isometries ∨ K = ⁅D.isometries,D.isometries⁆

theorem FormSubgroup.between (a : FormSubgroup D K) : Between K D.isometries := by
  rcases a with rfl|rfl|rfl
  · exact ⟨le_rfl,derived_sub _⟩
  · exact between_special _
  exact ⟨derived_sub _,le_rfl⟩

theorem FormSubgroup.normal (a : FormSubgroup D K) {s : Twists R (128+e) L}
    {t : (R ≃+* R) → L → Rˣ} (sim : ∀ σ d, D.Similar (s σ d) (t σ d)) :
    Choices.Normalizes s (fun _ : Unit => false) D.isometries K := by
  intro σ d g _ x hx
  have z := (sim σ d).pre g
  have le : K.map (Semi.action (g.val.trans (s σ d))) ≤ K := by
    rcases a with rfl|rfl|rfl
    · exact z.normalize
    · exact z.special
    exact z.derived
  exact le (Subgroup.mem_map.mpr ⟨_,hx,rfl⟩)

end

section

/-! ## The comparison for form groups from multiplier and scalar counts -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (pairing dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
variable {D : Polar R (128+e)} {L : Type} {k : Kind} {K : Subgroup (LinearGroup R (128+e))}
open Choices (Twists)

variable [Fintype R] (p : ImageMap K T) (simple : SimpleQuotients.NonabelianSimple T) (frame : Frame D)
  (planes : D.PlaneExtension) (sub : FormSubgroup D K)
  (idx : K.relIndex D.isometries = indexSize q (Fintype.card R) k) (upper : OrderBound R T r q b k)

include simple frame planes sub idx upper

theorem form_comparison [Finite L] (a : (R ≃+* R) → L → Rˣ) (C : Rˣ → Prop) (one : C 1)
    (inj : ∀ σ, Function.Injective (a σ)) (ex : Multipliers D a)
    (scal : ∀ σ t u (d : Rˣ), (a σ t).val = D.σ d.val * d.val * (a σ u).val → C d)
    (bound : outerFactor r q b k * Nat.card {d // C d} ≤ Nat.card L *
       indexSize q (Fintype.card R) k * Nat.card p.hom.ker)
    (u : LinearGroup R (128+e) ≃ Fin l) :
    Offered.Comparison (spaceAction u) (inside u K) T (quotientMap u p) := by
  choose s sim using ex
  refine Choices.comparison s C (fun _ : Unit => false) p simple sub.between
    (fun v => .form frame (D.table_full v) planes) idx upper one
    (fun _ _ _ => Subsingleton.elim _ _) (by intro _ h; contradiction) (sub.normal sim)
    ?_ ?_ ?_ u
  · intro σ t u x y h
    apply inj σ
    apply Units.ext
    have eq := ((sim σ t).pre x).ambiguity frame ((sim σ u).pre y) 1 (fun v => by
      rw [Units.val_one,one_smul]
      exact h v)
    rwa [Units.val_one,map_one,one_mul,one_mul] at eq
  · intro σ t u x y c h
    exact scal σ t u c (((sim σ t).pre x).ambiguity frame ((sim σ u).pre y) c h)
  rwa [Nat.card_unique (α:=Unit),one_mul]

theorem all_multipliers (ex : Multipliers D (fun _ d => d))
    (bound : outerFactor r q b k ≤ indexSize q (Fintype.card R) k * Nat.card p.hom.ker)
    (u : LinearGroup R (128+e) ≃ Fin l) :
    Offered.Comparison (spaceAction u) (inside u K) T (quotientMap u p) := by
  apply form_comparison p simple frame planes sub idx upper (fun _ d => d)
    (fun _ => True) trivial (fun _ => Function.injective_id) ex (fun _ _ _ _ _ => trivial)
  rw [all_scalars,Nat.card_units,Nat.card_eq_fintype_card,mul_assoc,mul_comm]
  exact Nat.mul_le_mul_left _ bound

theorem single_multiplier (a : (R ≃+* R) → Rˣ) (C : Rˣ → Prop) (one : C 1)
    (ex : ∀ σ, ∃ f : Semi σ (128+e), D.Similar f (a σ))
    (scal : ∀ d : Rˣ, D.σ d.val * d.val = 1 → C d)
    (bound : outerFactor r q b k * Nat.card {d // C d} ≤
       indexSize q (Fintype.card R) k * Nat.card p.hom.ker)
    (u : LinearGroup R (128+e) ≃ Fin l) :
    Offered.Comparison (spaceAction u) (inside u K) T (quotientMap u p) := by
  apply form_comparison p simple frame planes sub idx upper (fun σ (_ : Unit) => a σ) C one
    (fun _ _ _ _ => Subsingleton.elim _ _) (fun σ _ => ex σ)
  · intro σ _ _ d eq
    apply scal
    exact mul_right_cancel₀ (a σ).ne_zero (eq.symm.trans (one_mul _).symm)
  rwa [Nat.card_unique (α:=Unit),one_mul]

end

section

/-! ## Treating all the hyperbolic coordinates as two blocks -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (pairing dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
open SWP.LinearSeries (pair front back front_pair back_pair pair_parts lift inject)
variable {U : Polar R (128+(h+h+b))}
open Pairing (total)

theorem total_sum (x : Vec R r) : total x = ∑ i, x i := by
  induction r with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Fin.sum_univ_succ]; rfl

theorem pairing_sum (σ : R → R) (x y : Vec R r) :
    pairing σ x y = ∑ i, σ (x i) * y i := total_sum _

theorem pairing_parts (σ : R → R) (x y : Vec R (a+b)) :
    pairing σ x y = pairing σ (front x : Vec R a) (front y) +
      pairing σ (back x : Vec R b) (back y) := by
  rw [pairing_sum,Fin.sum_univ_add,pairing_sum,pairing_sum]
  rfl

theorem dot_parts (x y : Vec R (a+b)) :
    dot x y = dot (front x : Vec R a) (front y) + dot (back x : Vec R b) (back y) :=
  pairing_parts id x y

abbrev Triple (R : Type) (d b : Nat) := Vec R d × Vec R d × Vec R b

def pack (x y : Vec R (64+h)) (z : Vec R b) : Vec R (128+(h+h+b)) :=
  pair (pair (front (a:=64) x) (front (a:=64) y)) (pair (pair (back x) (back y)) z)

def blocks (h b : Nat) : Triple R (64+h) b ≃ₗ[R] Vec R (128+(h+h+b)) where
  toFun w := pack w.1 w.2.1 w.2.2
  invFun v := (pair (front (b:=64) (front (a:=128) v)) (front (front (back v))),
    pair (back (a:=64) (front (a:=128) v)) (back (front (back v))),back (back v))
  left_inv x := by simp only [pack,front_pair,back_pair,pair_parts]
  right_inv x := by simp only [pack,front_pair,back_pair,pair_parts]
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, pack, ← pair_add]
    congr 3
    exact pair_add _ _ _ _
  map_smul' s x := by
    simp only [Prod.smul_fst, Prod.smul_snd, pack, RingHom.id_apply, ← pair_smul]
    congr 3
    exact pair_smul _ _ _

attribute [local irreducible] pack in
theorem blocks_apply (x y : Vec R (64+h)) (z : Vec R b) :
    blocks h b (x,y,z) = pack x y z := by rw [← LinearEquiv.toFun_eq_coe]; rfl

theorem pack_cases (v : Vec R (128+(h+h+b))) :
    ∃ (x y : Vec R (64+h)) (z : Vec R b), v = pack x y z := by
  obtain ⟨⟨x,y,z⟩,rfl⟩ := (blocks h b).surjective v
  exact ⟨x,y,z,blocks_apply x y z⟩

end

section

/-! ## The invariant forms on the two blocks and the tail -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (pairing dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
open SWP.LinearSeries (pair front back front_pair back_pair pair_parts lift inject)
variable {U : Polar R (128+(h+h+b))}
open Pairing (total)

theorem Frame.pairFormula {D : Polar R (128+e)} (fr : Frame D)
    (x y x' y' : Vec R 64) (z z' : Vec R e) :
    D.B (pair (pair x y) z) (pair (pair x' y') z') =
      pairing D.σ x y' + (D.eps * pairing D.σ y x' + D.B (lift 128 z) (lift 128 z')) := by
  have a := fr.chart.pair (fr.restOutside z) (fr.restOutside z') x y x' y'
  rw [fr.vectors ⟨x,y,z⟩,fr.vectors ⟨x',y',z'⟩] at a
  exact a

theorem Frame.qFormula {D : Polar R (128+e)} (fr : Frame D) (q : D.quad = true)
    (x y : Vec R 64) (z : Vec R e) :
    D.Q (pair (pair x y) z) = dot x y + D.Q (lift 128 z) := by
  have a := fr.chart.value q (fr.restOutside z) x y
  rw [fr.vectors ⟨x,y,z⟩] at a
  exact a

theorem Residual.tailMix (D : Residual U) (x y : Vec R h) (z : Vec R b) :
    lift 128 (pair (pair x y) z) = D.chart.mix x y (ClassicalGeometry.tail h z) := by
  simp only [Chart.mix,chart,tail,lift,inject,show ∀ n, Rank.zeros R n = (0 : Vec R n)
    from fun _ => rfl,← pair_add,add_zero,zero_add]

theorem Residual.tailOutside (D : Residual U) (z : Vec R b) :
    D.chart.Outside (tail h z) := D.outside 0 z

theorem WittBasis.pairFormula (D : WittBasis U)
    (x y x' y' : Vec R (64+h)) (z z' : Vec R b) :
    U.B (pack x y z) (pack x' y' z') = pairing U.σ x y' +
      U.eps * pairing U.σ y x' + U.B (ClassicalGeometry.tail h z) (ClassicalGeometry.tail h z') := by
  rw [pack,pack,D.first.pairFormula,D.rest.tailMix,D.rest.tailMix,
    D.rest.chart.pair (D.rest.tailOutside z) (D.rest.tailOutside z'),
    pairing_parts (a:=64) (b:=h) U.σ x, pairing_parts (a:=64) (b:=h) U.σ y]
  ring

theorem WittBasis.qFormula (D : WittBasis U) (q : U.quad = true)
    (x y : Vec R (64+h)) (z : Vec R b) :
    U.Q (pack x y z) = dot x y + U.Q (ClassicalGeometry.tail h z) := by
  rw [pack,D.first.qFormula q,D.rest.tailMix,
    D.rest.chart.value q (D.rest.tailOutside z),dot_parts (a:=64) (b:=h) x]
  exact (add_assoc _ _ _).symm

end

section

/-! ## Twisting both hyperbolic blocks and scaling the second -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (pairing dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
open SWP.LinearSeries (pair front back front_pair back_pair pair_parts lift inject)
variable {U : Polar R (128+(h+h+b))}
open Pairing (total)

open Semi (twist)

def tripleMap (f g : Semi σ d) (w : Semi σ b) :
    Triple R d b ≃ₛₗ[(σ : R →+* R)] Triple R d b where
  toFun x := (f x.1,g x.2.1,w x.2.2)
  invFun x := (f.symm x.1,g.symm x.2.1,w.symm x.2.2)
  left_inv x := by simp only [LinearEquiv.symm_apply_apply]
  right_inv x := by simp only [LinearEquiv.apply_symm_apply]
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add]; rfl
  map_smul' s x := by simp only [Prod.smul_fst,Prod.smul_snd,LinearEquiv.map_smulₛₗ]; rfl

def extendTail (h : Nat) (a : Rˣ) (w : Semi σ b) : Semi σ (128+(h+h+b)) :=
  (blocks h b).symm.trans ((tripleMap (twist σ _) ((twist σ _).trans (dilate _ a)) w).trans
    (blocks h b))

theorem tail_apply (a : Rˣ) (w : Semi σ b) (x y : Vec R (64+h)) (z : Vec R b) :
    extendTail h a w (pack x y z) =
      pack (twist σ _ x) (a.val • twist σ _ y) (w z) := by
  rw [← blocks_apply,extendTail,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply,← blocks_apply]
  apply congrArg (blocks h b)
  rfl

theorem twist_pair (σ τ : R ≃+* R) (comm : ∀ x, τ (σ x) = σ (τ x))
    (x y : Vec R d) :
    pairing τ (twist σ d x) (twist σ d y) = σ (pairing τ x y) := by
  rw [pairing_sum,pairing_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change τ (σ (x i)) * σ (y i) = _
  rw [comm,map_mul]

theorem twist_dot (σ : R ≃+* R) (x y : Vec R d) :
    dot (twist σ d x) (twist σ d y) = σ (dot x y) :=
  twist_pair σ (RingEquiv.refl R) (fun _ => rfl) x y

end

section

/-! ## Extending a similarity of the final summand -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (pairing dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
open SWP.LinearSeries (pair front back front_pair back_pair pair_parts lift inject)
variable {U : Polar R (128+(h+h+b))}
open Pairing (total)

open Semi (twist)

theorem pairing_left (τ : R ≃+* R) (s : R) (x y : Vec R d) :
    pairing τ (s • x) y = τ s * pairing τ x y := by
  rw [pairing_sum,pairing_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]

theorem pairing_right (τ : R → R) (s : R) (x y : Vec R d) :
    pairing τ x (s • y) = s * pairing τ x y := by
  rw [pairing_sum,pairing_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem extend_pair (D : WittBasis U) (off : U.quad = false) (a : Rˣ) (w : Semi σ b)
    (comm : ∀ x, U.σ (σ x) = σ (U.σ x)) (fixed : U.σ a.val = a.val)
    (sgn : σ U.eps = U.eps)
    (small : ∀ z z', U.B (tail h (w z)) (tail h (w z')) =
      a.val * σ (U.B (tail h z) (tail h z'))) :
    U.Similar (extendTail h a w) a := by
  intro v v'
  obtain ⟨x,y,z,rfl⟩ := pack_cases v
  obtain ⟨x',y',z',rfl⟩ := pack_cases v'
  simp only [Polar.measure,off,Bool.false_eq_true,ite_false,tail_apply,D.pairFormula,
    pairing_left,pairing_right,twist_pair σ U.σ comm,fixed,small,map_add,map_mul,sgn]
  ring

theorem extend_quadratic (D : WittBasis U) (onQ : U.quad = true) (a : Rˣ) (w : Semi σ b)
    (small : ∀ z, U.Q (tail h (w z)) = a.val * σ (U.Q (tail h z))) :
    U.Similar (extendTail h a w) a := by
  intro v _
  obtain ⟨x,y,z,rfl⟩ := pack_cases v
  have scale (s : R) (u v : Vec R (64+h)) : dot u (s • v) = s * dot u v :=
    pairing_right id s u v
  simp only [Polar.measure,onQ,ite_true,tail_apply,D.qFormula onQ,scale,twist_dot,small,
    map_add,mul_add]

end

section

/-! ## All multipliers in the absence of a final summand -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (pairing dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
open SWP.LinearSeries (pair front back front_pair back_pair pair_parts lift inject)
variable {U : Polar R (128+(h+h+b))}
open Pairing (total)

theorem tail_zero (h : Nat) : tail h (0 : Vec R b) = 0 := by
  simp only [tail,lift,show ∀ d, Rank.zeros R d = (0 : Vec R d) from fun _ => rfl,pair_zero]

theorem tail_scale (h : Nat) (s : R) (z : Vec R b) : tail h (s • z) = s • tail h z := by
  have a : Linear (tail (R:=R) (b:=b) h) :=
    (LinearSeries.linear_lift _).comp (LinearSeries.linear_lift _)
  have eq : tail h (s • z + 0) = s • tail h z + tail h 0 := a s z 0
  rwa [add_zero,tail_zero,add_zero] at eq

theorem tail_add (h : Nat) (x y : Vec R b) : tail h (x+y) = tail h x + tail h y :=
  Chart.add_map ((LinearSeries.linear_lift _).comp (LinearSeries.linear_lift _)) x y

theorem no_tail (small : b = 0) (h : Nat) (z : Vec R b) : tail h z = 0 := by
  subst b
  rw [Subsingleton.elim z 0,tail_zero]

theorem alternating_multipliers (D : WittBasis U) (ft : FormType U .symplectic)
    (small : b = 0) : Multipliers U (fun _ a => a) := by
  cases ft with
  | alternating off sgn triv =>
    intro σ a
    refine ⟨_,extend_pair D off a (Semi.twist σ b) (fun x => by rw [triv,triv])
      (triv _) (by rw [sgn,map_neg,map_one]) ?_⟩
    intro x y
    simp only [no_tail small,U.zero,map_zero,mul_zero]

theorem split_multipliers (D : WittBasis U) (q : U.quad = true) (small : b = 0) :
    Multipliers U (fun _ a => a) := by
  intro σ a
  refine ⟨_,extend_quadratic D q a (Semi.twist σ b) ?_⟩
  intro x
  simp only [no_tail small,U.qzero q,map_zero,mul_zero]

end

section

/-! ## Counting similarities of symplectic groups -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped commutatorElement
open SWP.Pairing (pairing dot)
variable {P : Polar R r} {f : Semi σ r} {c : Rˣ}
open SWP.LinearSeries (pair front back front_pair back_pair pair_parts lift inject)
variable {U : Polar R (128+(h+h+b))}
open Pairing (total)

theorem Polar.scalar_mem (off : P.quad = false) {c : Rˣ} (norm : P.σ c.val * c.val = 1) :
    dilate r c ∈ P.isometries := by
  refine ⟨?_,fun h => by rw [off] at h; contradiction⟩
  intro x y
  rw [dilate_apply,dilate_apply,P.pair_scale,norm,one_mul]

theorem symplectic_comparison [Fintype R] (D : WittBasis U) (ft : FormType U .symplectic)
    (small : b = 0) (p : ImageMap U.isometries T) (simple : SimpleQuotients.NonabelianSimple T)
    (planes : U.PlaneExtension)
    (idx : U.isometries.relIndex U.isometries = 1)
    (upper : OrderBound R T (64+h) (Fintype.card R) b .symplectic)
    (u : LinearGroup R (128+(h+h+b)) ≃ Fin l) :
    Offered.Comparison (spaceAction u) (inside u U.isometries) T (quotientMap u p) := by
  apply all_multipliers (k:=.symplectic) (q:=Fintype.card R) p simple D.first planes
    (.inl rfl) idx upper (alternating_multipliers D ft small)
  rw [indexSize,one_mul,outerFactor]
  apply p.lower 2
  intro c eq
  cases ft with
  | alternating off _ triv =>
    apply Polar.scalar_mem off
    have a := congrArg Units.val eq
    rw [sq,Units.val_mul,Units.val_one] at a
    rwa [triv]

end

end SWP.ClassicalGeometry
