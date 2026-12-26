import SWP.S06FactorActions.Models.RootClassicalModel
import SWP.S06FactorActions.Models.RootGroupFull

/-! # The first 64 pairs and their orthogonal complement -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Kind)
variable {R : Type} [Field R] {a b d e h l m n t q p r u : Nat}
variable {T : FinGroup m}

section
open SWP.Pairing (Space)
open SWP.LinearSeries (flatten unpack flatten_unpack)
variable (u : LinearGroup R (128+e) ≃ Fin l)
open SWP.LinearSeries (pair front back front_pair back_pair lift inject unit_front
  unit_back linear_front linear_back linear_lift linear_inject parts)
variable {P : Polar R (128+e)}

def Frame.chart (D : Frame P) : Chart P 64 where
  L x := inject e (inject 64 x)
  D x := inject e (lift 64 x)
  x z := front (b:=64) (front (b:=e) z)
  y z := back (a:=64) (front (b:=e) z)
  linL := (linear_inject _).comp (linear_inject _)
  linD := (linear_inject _).comp (linear_lift _)
  linX := linear_front.comp linear_front
  linY := linear_back.comp linear_front
  xL := by intro x; simp only [inject,front_pair]
  xD := by intro x; simp only [lift,inject,front_pair]; rfl
  yL := by intro x; simp only [inject,front_pair,back_pair]; rfl
  yD := by intro x; simp only [lift,inject,front_pair,back_pair]
  left := by
    intro i v
    have a := D.left i v
    rw [pos,unit_front,unit_front] at a
    exact a
  right := by
    intro i v
    have a := D.right i v
    rw [negPos,unit_front,unit_back] at a
    exact a
  valL := by
    intro q i
    have a := D.qleft q i
    rwa [pos,unit_front,unit_front] at a
  valD := by
    intro q i
    have a := D.qright q i
    rwa [negPos,unit_front,unit_back] at a

theorem Frame.restOutside (D : Frame P) (z : Vec R e) : D.chart.Outside (lift 128 z) := by
  simp only [Chart.Outside,Frame.chart,lift,front_pair]
  exact ⟨rfl,rfl⟩

theorem join (x : Vec R a) (y : Vec R b) : inject b x + lift a y = pair x y := by
  apply parts
  · rw [Chart.add_map linear_front,inject,lift,front_pair,front_pair,front_pair]
    exact add_zero _
  rw [Chart.add_map linear_back,inject,lift,back_pair,back_pair,back_pair]
  exact zero_add _

theorem Frame.vectors (D : Frame P) (v : Space R 64 e) :
    D.chart.mix v.x v.y (lift 128 v.rest) = flatten v := by
  dsimp only [Chart.mix,Frame.chart,flatten]
  rw [← add_assoc,← Chart.add_map (linear_inject e),join,join]

/-! ## Identifying the written forms with the invariant forms of the group -/

inductive FormType (P : Polar R r) : Kind → Prop where
  | alternating (off : P.quad = false) (sgn : P.eps = -1)
      (triv : ∀ x, P.σ x = x) : FormType P .symplectic
  | hermitian (off : P.quad = false) (sgn : P.eps = 1) : FormType P .unitary
  | quadratic (onQ : P.quad = true) : FormType P .orthogonal

def Polar.restForm (P : Polar R (128+e)) (x y : Vec R e) : R :=
  if P.quad then P.Q (lift 128 x) else P.B (lift 128 x) (lift 128 y)

def Polar.measure (P : Polar R r) (x y : Vec R r) : R :=
  if P.quad then P.Q x else P.B x y

theorem FormType.evaluate {k : Kind} (h : FormType P k) (D : Frame P) (x y : Space R 64 e) :
    Pairing.form P.σ P.restForm x y k = P.measure (flatten x) (flatten y) := by
  have a := D.chart.pair (D.restOutside x.rest) (D.restOutside y.rest) x.x x.y y.x y.y
  rw [D.vectors,D.vectors] at a
  cases h with
  | alternating off sgn triv =>
    simp only [Pairing.form,Polar.restForm,Polar.measure,off,Bool.false_eq_true,ite_false,
      a,Pairing.pairing,triv,sgn,neg_one_mul,add_assoc]
  | hermitian off sgn =>
    simp only [Pairing.form,Polar.restForm,Polar.measure,off,Bool.false_eq_true,ite_false,
      a,sgn,one_mul,add_assoc]
  | quadratic onQ =>
    have t := D.chart.value onQ (D.restOutside x.rest) x.x x.y
    rw [D.vectors] at t
    simp only [Pairing.form,Polar.restForm,Polar.measure,onQ,ite_true,t]

theorem Polar.preserves_iff (P : Polar R r) (g : LinearGroup R r) :
    g ∈ P.isometries ↔ ∀ x y, P.measure (g x) (g y) = P.measure x y := by
  by_cases q : P.quad = true
  · simp only [measure,q,ite_true]
    refine ⟨fun h x _ => h.2 q x,fun h => ⟨?_,fun _ x => h x x⟩⟩
    intro x y
    have e := h (x+y) x
    rw [map_add,P.add_value q,P.add_value q,h x x,h y y] at e
    exact add_left_cancel (add_left_cancel e)
  simp only [measure,q]
  exact ⟨fun h => h.1,fun h => ⟨h,fun eq => (q eq).elim⟩⟩

end

section
open SWP.Pairing (Space)
open SWP.LinearSeries (flatten unpack flatten_unpack)
variable (u : LinearGroup R (128+e) ≃ Fin l)
open SWP.LinearSeries (pair front back front_pair back_pair lift inject unit_front
  unit_back linear_front linear_back linear_lift linear_inject parts)
variable {P : Polar R (128+e)}
variable {K J : Subgroup (LinearGroup R (128+e))} (p : ImageMap K T)

/-! ## Deriving both natural-action presentations -/

theorem FormType.isometry {k : Kind} (h : FormType P k) (D : Frame P) :
    Pairing.Isometry (spaceAction u) k P.σ P.restForm = inside u P.isometries := by
  funext g
  apply propext
  rw [inside,P.preserves_iff]
  constructor
  · intro mem x y
    have a := mem (unpack x) (unpack y)
    rwa [h.evaluate D,h.evaluate D,space_eval,space_eval,flatten_unpack,flatten_unpack] at a
  intro mem x y
  rw [h.evaluate D,h.evaluate D,space_eval,space_eval,mem]

theorem form_natural {k : Kind} (h : FormType P k) (D : Frame P)
    (between : Between K P.isometries) (simple : SimpleQuotients.NonabelianSimple T) (high : 160 ≤ 128+e) :
    Natural (spaceAction u) (inside u K) T (quotientMap u p) P.σ k P.restForm := by
  refine ⟨numbered_projection u p simple,high,space_full u,?_,?_,space_linear u⟩
  · intro _
    exact ⟨map_add _,map_mul _,map_one _⟩
  rw [h.isometry u D]
  exact index.soluble u between.sub between.derived

theorem linear_natural (between : Between K ⊤) (simple : SimpleQuotients.NonabelianSimple T)
    (high : 160 ≤ 128+e) :
    Natural (spaceAction u) (inside u K) T (quotientMap u p) id .linear (fun _ _ => 0) := by
  refine ⟨numbered_projection u p simple,high,space_full u,(by intro h; cases h),?_,space_linear u⟩
  have eq : Pairing.Isometry (spaceAction u) .linear id (fun _ _ => 0) = inside u ⊤ :=
    funext fun _ => propext ⟨fun _ => trivial,fun _ _ _ => rfl⟩
  rw [eq]
  exact index.soluble u between.sub between.derived

end

section
variable [Fintype R] {K J : Subgroup (LinearGroup R (128+(h+h+b)))} (p : ImageMap K T)

/-! ## Assembling the numbered matrix and projective groups -/

theorem ImageMap.realized (between : Between K J)
    (simple : SimpleQuotients.NonabelianSimple T) (small : K.relIndex J ≤ 4*(Fintype.card R+1))
    (classes : ClassNumber T r q) (type : Shape r q (128+(h+h+b)) (Fintype.card R))
    (big : 2 ≤ q)
    (std : ∀ {n} (v : J ≃ Fin n), Standard (transportGroup v) (table v))
    (nat : ∀ {l} (u : LinearGroup R (128+(h+h+b)) ≃ Fin l), ∃ σ k form,
      Natural (spaceAction u) (inside u K) T (quotientMap u p) σ k form)
    (cmp : ∀ {l} (u : LinearGroup R (128+(h+h+b)) ≃ Fin l),
      Offered.Comparison (spaceAction u) (inside u K) T (quotientMap u p)) :
    Realized T r q := by
  classical
  let _ : Finite (LinearGroup R (128+(h+h+b))) := finiteGL
  let _ : Fintype (LinearGroup R (128+(h+h+b))) := Fintype.ofFinite _
  let _ : Fintype J := Fintype.ofFinite _
  let u := Fintype.equivFin (LinearGroup R (128+(h+h+b)))
  let v := Fintype.equivFin J
  obtain ⟨σ,k,f,a⟩ := nat u
  obtain ⟨d,H,π,reader,ker⟩ := p.reader between simple v small
  obtain ⟨ι,I,inc⟩ := inclusion u p v between ker
  exact .model a (cmp u) classes (std v) reader I inc type big

end

section
open scoped commutatorElement
open SWP.LinearSeries (lift)
variable [Fintype R] {J K : Subgroup (LinearGroup R (128+(h+h+b)))} {k : Kind}

/-! ## The four classical series in Witt coordinates -/

noncomputable def special (J : Subgroup (LinearGroup R r)) := J ⊓ LinearEquiv.det.ker

def tail (h : Nat) (x : Vec R b) := lift 128 (lift (h+h) x)

/-- Standard presentations of the classical rows of A.6, with the
coordinates of A.11. The two numerical indices are the absolute Lie
rank and the field parameter. In even characteristic, odd-dimensional
orthogonal groups use the symplectic row. -/
inductive Series (R : Type) [Field R] [Fintype R] (h b : Nat) :
    Nat → Nat → Kind → Subgroup (LinearGroup R (128+(h+h+b))) →
      Subgroup (LinearGroup R (128+(h+h+b))) → Prop where
  | linear (small : b ≤ 1) :
      Series R h b (127+(h+h+b)) (Fintype.card R) .linear ⊤ (special ⊤)
  | symplectic (P : Polar R (128+(h+h+b))) (D : WittBasis P) (norm : P.Normalized)
      (kind : FormType P .symplectic) (alt : ∀ x, P.B x x = 0) (small : b = 0) :
      Series R h b (64+h) (Fintype.card R) .symplectic P.isometries P.isometries
  | unitary (q : Nat) (P : Polar R (128+(h+h+b))) (D : WittBasis P) (norm : P.Normalized)
      (kind : FormType P .unitary) (field : Fintype.card R = q^2) (power : ∀ x, P.σ x = x^q)
      (small : b ≤ 1) :
      Series R h b (127+(h+h+b)) q .unitary P.isometries (special P.isometries)
  | orthogonal (P : Polar R (128+(h+h+b))) (D : WittBasis P) (onQ : P.quad = true)
      (char : b = 1 → Odd (Fintype.card R))
      (anis : ∀ x : Vec R b, P.Q (tail h x) = 0 → x = 0) :
      Series R h b (64+h+b/2) (Fintype.card R) .orthogonal P.isometries
        ⁅P.isometries,P.isometries⁆

/-! ## Subgroups, parameters and the numerical use of A.13 -/

theorem derived_sub {U : Type} [Group U] (J : Subgroup U) : ⁅J,J⁆ ≤ J := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  rw [commutatorElement_def]
  exact J.mul_mem (J.mul_mem (J.mul_mem hx hy) (J.inv_mem hx)) (J.inv_mem hy)

omit [Fintype R] in
theorem between_special (J : Subgroup (LinearGroup R d)) : Between (special J) J := by
  refine ⟨inf_le_left,le_inf (derived_sub J) (Subgroup.commutator_le.mpr ?_)⟩
  intro x _ y _
  rw [MonoidHom.mem_ker,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,
    mul_comm (LinearEquiv.det x),mul_assoc _ (LinearEquiv.det x),mul_inv_cancel,
    mul_one,mul_inv_cancel]

theorem Series.between (s : Series R h b r q k J K) : Between K J := by
  cases s with
  | linear => exact between_special _
  | symplectic => exact ⟨le_rfl,derived_sub _⟩
  | unitary => exact between_special _
  | orthogonal => exact ⟨derived_sub _,le_rfl⟩

theorem Series.shape (s : Series R h b r q k J K) :
    Shape r q (128+(h+h+b)) (Fintype.card R) := by
  unfold Shape
  cases s with
  | linear => exact .inl ⟨by omega,.inl rfl⟩
  | symplectic => omega
  | unitary q P D norm kind field => exact .inl ⟨by omega,.inr field⟩
  | orthogonal => omega

def indexSize (q Q : Nat) : Kind → Nat
  | .linear => Q-1
  | .symplectic => 1
  | .unitary => q+1
  | .orthogonal => 2*Nat.gcd 2 (Q-1)

theorem index_bound {Q : Nat} (big : 2 ≤ q) (type : Shape r q d Q) :
    indexSize q Q k ≤ 4*(Q+1) := by
  have a := (type.parameter_le big).1
  have b := Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_left 2 (Q-1))
  cases k <;> simp only [indexSize] <;> omega

end

end SWP.ClassicalGeometry
