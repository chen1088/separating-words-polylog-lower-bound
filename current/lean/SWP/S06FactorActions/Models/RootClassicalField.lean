import SWP.S06FactorActions.Models.GlobalFrame
import SWP.S06FactorActions.Models.RootLinearCopy

/-! # Field parameters in the high-rank case -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat Ambient Kind)
variable {R : Type} [Field R] {a b d e h l m n t q p r u : Nat}

section
open SWP.SimultaneousLinear (numeral Alphabet)

theorem numeral_eq (K : Type) [Field K] (p : Nat) : numeral K p = (p : K) := by
  induction p with
  | zero => exact Nat.cast_zero.symm
  | succ n ih => rw [ClassicalData.numeral_succ,ih,Nat.cast_succ]

variable [Fintype R]

theorem characteristic (R : Type) [Field R] [Fintype R] :
    ∃ p, ClassicalData.Characteristic R p ∧ 2 ≤ p ∧ p ∣ Fintype.card R ∧
      p ≤ Fintype.card R ∧ numeral (AlgebraicClosure R) p = 0 := by
  obtain ⟨p,ch,k,prime,eq⟩ := FiniteField.card' R
  have div : p ∣ Fintype.card R := eq.symm ▸ dvd_pow_self _ k.ne_zero
  have z : (p : R) = 0 := (CharP.cast_eq_zero_iff R p _).mpr dvd_rfl
  refine ⟨p,⟨(numeral_eq _ _).trans z,?_⟩,prime.two_le,div,
    Nat.le_of_dvd Fintype.card_pos div,?_⟩
  · intro i pos small zero
    rw [numeral_eq] at zero
    exact small.not_ge (Nat.le_of_dvd pos ((CharP.cast_eq_zero_iff R p i).mp zero))
  rw [numeral_eq,← map_natCast (algebraMap R (AlgebraicClosure R)),z,map_zero]

theorem labels (R : Type) [Fintype R] : ∃ f : R → Fin (Fintype.card R),
    Alphabet R _ f ∧ ∀ i, ∃ x, f x = i :=
  ⟨Fintype.equivFin R,⟨fun _ _ h => (Fintype.equivFin R).injective h⟩,
    (Fintype.equivFin R).surjective⟩

end

section
open SWP.BlockReader (Block Full Geometry Layout Orthogonal Rep shape)
open SWP.Rank (Rows mv)
variable {G : FinGroup n} {X : Fin n → Mat R r}

/-! ## From blocks of a Witt decomposition to the local reader rules -/

/-- A linear line with its dual, or a nonsingular summand with the
extension property of A.14 on the coefficient space. -/
inductive Summand (G : FinGroup n) (X : Fin n → Mat R r) : Block R r → Prop where
  | line (x y : Vec R r) (h : Full G X) (dual : Pairing.dot y x = 1) :
      Summand G X (BlockReader.linear x y)
  | form {B : Block R r} {P : Vec R r → Vec R r → R} {Q : Vec R r → R}
      {σ τ : R → R} {flag : Bool} {b : Nat} {Y : Rows R r b} {u v : Fin b → Fin B.size}
      (geom : Geometry B G X P Q σ τ flag) (layout : Layout B P Y u v)
      (witt : ∀ p g, Coefficients.Witt (shape B G X Q σ τ flag p g) b) : Summand G X B

theorem Summand.local_rule {B : Block R r} (p : Summand G X B) (rep : Rep G X) :
    BlockReader.Local B G X := by
  classical
  cases p with
  | line _ _ h dual => exact BlockReader.linear_local rep h dual
  | form geom layout witt => exact geom.local_rule rep layout witt

/-- These data describe the original basis, before asking for a reader.
Dual blocks are orthogonal and each coordinate belongs to a summand. -/
structure Decomposition (G : FinGroup n) (X : Fin n → Mat R r)
    (B : Fin t → Block R r) (order : List (Fin t)) : Prop where
  cost : order.length ≤ r
  orth : ∀ i j, i ≠ j → Orthogonal (B i) (B j)
  cover : ∀ j : Fin r, ∃ i ∈ order, ∃ k, (B i).col k = Pairing.unit j
  pieces : ∀ i, Summand G X (B i)

theorem Decomposition.basis {B : Fin t → Block R r} {order : List (Fin t)}
    (d : Decomposition G X B order) (rep : Rep G X) : BlockReader.Basis G X B order := by
  refine ⟨d.cost,d.orth,?_,fun i => (d.pieces i).local_rule rep⟩
  intro p g agree
  apply rep.faith
  intro i j
  obtain ⟨l,mem,k,e⟩ := d.cover j
  have eq := (agree l mem).column k i
  rw [e,Rank.mv_unit,Rank.mv_unit] at eq
  exact eq

end

section
open SWP.Pairing (Compatible Full Fixed Isometry SolubleOver)
open SWP.Offered (Projection Comparison ActsLinearly)
open SWP.SimultaneousLinear (Alphabet numeral)
open SWP.ClassicalData (Supply Atom)
open SWP.LinearSeries (natural det)
variable [Fintype R] {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop} {T : FinGroup m}
  {τ : Fin l → Fin m} {σ : R → R} {kind : Kind} {form : Vec R e → Vec R e → R}

/-! ## The classical group and its natural action -/

/-- A classical presentation in paired coordinates. The form is on the
complement of the first 64 hyperbolic pairs. -/
structure Natural (A : Ambient F R 64 e) (L : Fin l → Prop) (T : FinGroup m)
    (τ : Fin l → Fin m) (σ : R → R) (kind : Kind) (form : Vec R e → Vec R e → R) : Prop where
  proj : Projection A L T τ
  rank : 160 ≤ 128+e
  full : Full A
  law : kind = Kind.unitary → Fixed σ 1
  chain : SolubleOver F L (Isometry A kind σ form)
  lin : ActsLinearly A

theorem Natural.supply (h : Natural A L T τ σ kind form)
    (cmp : Comparison A L T τ)
    (classes : ∃ s, s ≤ 100 * (Fintype.card R)^(128+e) ∧
      ∃ B : Fin s → Fin m → Fin m, Readings.Classes T B)
    (width : ∀ {m} (T : FinGroup m), SimpleQuotients.NonabelianSimple T → NormalSubsetWidth T u)
    (sch : Projective.Schreier) {label : R → Fin (Fintype.card R)}
    (alpha : Alphabet R _ label) :
    Supply A L T τ det σ kind form (natural A) (algebraMap R (AlgebraicClosure R)) label
      u (120*u) := by
  classical
  obtain ⟨p,_,pos,_,le,z⟩ := characteristic R
  obtain ⟨emb,fld⟩ := LinearSeries.closure_data R
  have compat : Compatible form := by
    intro x y v w a b
    rw [funext a,funext b]
  exact ⟨h.proj,h.rank,h.full,LinearSeries.volume,compat,h.law,h.chain,cmp,h.lin,classes,
    GlobalInputs.uniform_class_width width,SimultaneousLinear.kernel_diameter width,sch,
    LinearSeries.matrices h.lin,emb,alpha,⟨p,z,by omega,le⟩,
    LinearSeries.splitting emb fld h.lin (h.full.available Pairing.Prime)⟩

end

section
open SWP.Pairing (Compatible Full Fixed Isometry SolubleOver)
open SWP.Offered (Projection Comparison ActsLinearly)
open SWP.SimultaneousLinear (Alphabet numeral)
open SWP.ClassicalData (Supply Atom)
open SWP.LinearSeries (natural det)
variable {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop} {T : FinGroup m}
  {τ : Fin l → Fin m} {σ : R → R} {kind : Kind} {form : Vec R e → Vec R e → R}
open SWP.LinearSeries (front back inject pair parts firstBlock natural_eval linear_front
  linear_inject flatten unpack flatten_unpack same_eq)
open SWP.Rank (mv tr zeros)

/-! ## The support of elementary paired matrices -/

/-- Columns and dual rows for the reserved subspace. -/
def frame (R : Type) [Field R] (a b : Nat) : Fin a → Vec R (a+b) :=
  fun i => Pairing.unit (i.castAdd b)

theorem read_frame (x : Vec R (a+b)) : mv (frame R a b) x = front x :=
  funext fun _ => Pairing.unit_dot _ _

theorem write_frame (x : Vec R a) : mv (tr (frame R a b)) x = inject b x := by
  have e : tr (frame R a b) = LinearSeries.matrix (inject (E:=R) (a:=a) b) := by
    funext i j
    exact congrFun (LinearSeries.unit_front j) i
  rw [e,(linear_inject _).eval]

theorem block_support (M : Mat R (a+b))
    (fst : ∀ x, front (mv M x) = mv (firstBlock a b M) (front x))
    (snd : ∀ x, back (mv M x) = back x) (x : Vec R (a+b)) :
    mv M x = Coefficients.act (tr (frame R a b)) (frame R a b) (Rank.diff (firstBlock a b M)) x := by
  unfold Coefficients.act
  rw [read_frame,write_frame]
  apply parts
  · rw [fst]
    funext i
    have z := congrFun (LinearSeries.front_pair
      (mv (Rank.diff (firstBlock a b M)) (front x)) (zeros R b)) i
    change _ = front x i + front (pair _ (zeros R b)) i
    rw [z,Rank.mv_diff,add_comm _ (_ + -_),add_assoc,neg_add_cancel,add_zero]
  rw [snd]
  funext i
  have z := congrFun (LinearSeries.back_pair
    (mv (Rank.diff (firstBlock a b M)) (front x)) (zeros R b)) i
  change _ = back x i + back (pair _ (zeros R b)) i
  rw [z]
  exact (add_zero _).symm

theorem Natural.support {X : Fin n → Mat R (128+e)} {ι : Fin l → Fin n}
    (h : Natural A L T τ σ kind form) (inc : ∀ g, L g → X (ι g) = natural A g)
    (g) (z : Atom A g) :
    ClassicalSampling.Supported X (frame R 128 e) (frame R 128 e) (ι g) := by
  classical
  have comp : Compatible form := fun _ _ _ _ a b => by rw [funext a,funext b]
  have mem := z.inside h.full LinearSeries.volume comp h.law h.chain
  obtain ⟨i,j,t,_,_,el⟩ := z
  have act (x : Vec R (128+e)) :
      mv (natural A g) x = flatten (Pairing.block i j t (unpack x)) := by
    have u := natural_eval h.lin g (unpack x)
    rw [flatten_unpack,same_eq (el _)] at u
    exact u
  have fst (x) : front (mv (natural A g) x) = mv (firstBlock 128 e (natural A g)) (front x) := by
    have q := (linear_front.comp ((LinearSeries.Linear.mv (natural A g)).comp
      (linear_inject e))).eval (front (a:=128) (b:=e) x)
    apply Eq.trans _ q.symm
    rw [act x,act]
    simp only [flatten,Pairing.block,unpack,inject,LinearSeries.front_pair]
  have snd (x) : back (mv (natural A g) x) = back (a:=128) (b:=e) x := by
    rw [act]
    exact LinearSeries.back_pair _ _
  rw [ClassicalSampling.Supported,inc g mem]
  exact ⟨_,fun x => congrFun (block_support _ fst snd x)⟩

end

section
open SWP.Rank (mv zeros)
open SWP.Affine (gp)
open SWP.BlockReader (Rep)
open SWP.ClassicalSampling (Cycle Complement Fixes)
variable {K : Type} [Field K] [Algebra R K] {G : FinGroup n} {X : Fin n → Mat R (128+e)}

/-! ## A cyclic field action and its contragredient -/

abbrev Func (R : Type) [Field R] (h : Nat) := (Fin h → R) →ₗ[R] R

/-- Transport multiplication by a unit through the basis of the extension. -/
noncomputable def singer (E : K ≃ₗ[R] (Fin h → R)) (z : Kˣ) :=
  (E.symm.trans ((LinearEquiv.smulOfUnit (M:=K) z).restrictScalars R)).trans E

theorem singer_apply (E : K ≃ₗ[R] (Fin h → R)) (z : Kˣ) (x : K) :
    singer E z (E x) = E (z.val*x) := by
  unfold singer
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,E.symm_apply_apply]
  rfl

theorem singer_one (E : K ≃ₗ[R] (Fin h → R)) :
    singer E 1 = LinearEquiv.refl R _ := by
  ext v i
  obtain ⟨x,rfl⟩ := E.surjective v
  rw [singer_apply,Units.val_one,one_mul]
  rfl

theorem singer_mul (E : K ≃ₗ[R] (Fin h → R)) (z w : Kˣ) :
    singer E (z*w) = (singer E w).trans (singer E z) := by
  ext v i
  obtain ⟨x,rfl⟩ := E.surjective v
  rw [LinearEquiv.trans_apply,singer_apply,singer_apply,singer_apply,Units.val_mul,mul_assoc]

/-- One nonzero functional gives a perfect pairing by multiplication. -/
noncomputable def beta (E : K ≃ₗ[R] (Fin h → R)) (i : Fin h) (x : K) : Func R h :=
  ((LinearMap.proj i).comp E.toLinearMap).comp
    ((LinearMap.mulLeft R x).comp E.symm.toLinearMap)

theorem beta_apply (E : K ≃ₗ[R] (Fin h → R)) (i : Fin h) (x y : K) :
    beta E i x (E y) = E (x*y) i := by
  change E (x * E.symm (E y)) i = _
  rw [E.symm_apply_apply]

theorem beta_zero (E : K ≃ₗ[R] (Fin h → R)) (i : Fin h) :
    beta E i 0 = 0 := by
  apply LinearMap.ext
  intro v
  obtain ⟨y,rfl⟩ := E.surjective v
  rw [beta_apply,zero_mul,map_zero]
  rfl

theorem beta_inj (E : K ≃ₗ[R] (Fin h → R)) (i : Fin h) :
    Function.Injective (beta E i) := by
  intro x y eq
  by_contra ne
  obtain ⟨z,hz⟩ := E.surjective (fun _ => 1)
  let w := (x-y)⁻¹*z
  have f : (x-y)*w = z := mul_inv_cancel_left₀ (sub_ne_zero.mpr ne) z
  have a := DFunLike.congr_fun eq (E w)
  rw [beta_apply,beta_apply] at a
  have b := congrFun (congrArg E f) i
  rw [sub_mul,map_sub,Pi.sub_apply,a,sub_self,hz] at b
  exact zero_ne_one b

theorem beta_dual (E : K ≃ₗ[R] (Fin h → R)) (i : Fin h) (z : Kˣ) (x : K) :
    (beta E i x).comp (singer E z).symm.toLinearMap = beta E i ((z⁻¹).val*x) := by
  apply LinearMap.ext
  intro v
  obtain ⟨y,rfl⟩ := E.surjective v
  change beta E i x ((singer E z).symm (E y)) = _
  have p : (singer E z).symm (E y) = E ((z⁻¹).val*y) := by
    apply (singer E z).injective
    rw [LinearEquiv.apply_symm_apply,singer_apply,← mul_assoc,Units.mul_inv,one_mul]
  rw [p,beta_apply,beta_apply,mul_left_comm,mul_assoc]

end

section
open SWP.Rank (mv zeros)
open SWP.Affine (gp)
open SWP.BlockReader (Rep)
open SWP.ClassicalSampling (Cycle Complement Fixes)
variable {K : Type} [Field K] [Algebra R K] {G : FinGroup n} {X : Fin n → Mat R (128+e)}
open SWP.LinearSeries (pair front back parts front_pair back_pair pair_parts)
variable {D : ((Fin h → R) × Func R h × (Fin t → R)) ≃+ (Fin e → R)}

/-! ## Residual hyperbolic pairs in the natural matrix group -/

/-- The last coordinates accommodate the anisotropic space. In the
unitary case the second coordinate uses the field involution. -/
def point (D : ((Fin h → R) × Func R h × (Fin t → R)) ≃+ (Fin e → R))
    (a : Fin 128 → R) (x : Fin h → R) (y : Func R h) (z : Fin t → R) :=
  pair a (D (x,y,z))

theorem point_zero :
    point D 0 0 0 0 = zeros R (128+e) := by
  change pair _ (D 0) = _
  rw [map_zero]
  apply parts
  · rw [front_pair]; rfl
  rw [back_pair]; rfl

theorem point_cases (x : Vec R (128+e)) : ∃ a b c d, point D a b c d = x := by
  obtain ⟨⟨b,c,d⟩,eq⟩ := D.surjective (back x)
  refine ⟨front x,b,c,d,?_⟩
  rw [point,eq,pair_parts]

theorem point_direct {x x' : Fin h → R} {y y' : Func R h}
    (eq : Coefficients.EqV (Pairing.combine 1 (point D 0 x 0 0) (point D 0 0 y 0))
      (Pairing.combine 1 (point D 0 x' 0 0) (point D 0 0 y' 0))) : x = x' ∧ y = y' := by
  have u : D (x,0,0) + D (0,y,0) = D (x',0,0) + D (0,y',0) := by
    funext i
    have v := congrFun (congrArg back (funext eq)) i
    rw [LinearSeries.linear_back _,LinearSeries.linear_back _,
      point,point,point,point,back_pair,back_pair,back_pair,back_pair] at v
    simpa only [Pairing.combine,one_mul,Pi.add_apply] using v
  rw [← map_add,← map_add] at u
  simpa using D.injective u

def OnPairs (X : Fin n → Mat R (128+e))
    (D : ((Fin h → R) × Func R h × (Fin t → R)) ≃+ (Fin e → R))
    (s : Fin n) (f : (Fin h → R) ≃ₗ[R] (Fin h → R)) :=
  ∀ a b c d, mv (X s) (point D a b c d) =
    point D a (f b) (c.comp f.symm.toLinearMap) d

/-- The usual diagonal action on a pair of dual spaces, retaining the
frame and the small unpaired summand. -/
def Paired (X : Fin n → Mat R (128+e)) (h t : Nat) :=
  ∃ D : ((Fin h → R) × Func R h × (Fin t → R)) ≃+ (Fin e → R),
    ∀ f, ∃ s, OnPairs X D s f

variable {s : Fin n} {f : (Fin h → R) ≃ₗ[R] (Fin h → R)}

theorem OnPairs.fixes (hs : OnPairs X D s f) (rep : Rep G X) :
    Fixes G X (frame R 128 e) (frame R 128 e) s := by
  constructor
  · intro i
    have u : frame R 128 e i = point D (Pairing.unit i) 0 0 0 := by
      change Pairing.unit _ = pair _ (D 0)
      rw [map_zero,LinearSeries.unit_front]
      rfl
    rw [u,hs,map_zero,LinearMap.zero_comp]
    exact .refl _
  intro i
  apply BlockReader.row_test
  intro v
  rw [BlockReader.read_row]
  have z (x) : front (a:=128) (b:=e) (mv (X s) x) = front x := by
    obtain ⟨a,b,c,d,rfl⟩ := point_cases (D:=D) x
    rw [hs,point,point,front_pair,front_pair]
  have v' := z (mv (X (G.inv s)) v)
  rw [← funext (rep.product _ _ _),G.mul_inv,funext (rep.act_one _)] at v'
  rw [frame,Pairing.unit_dot,Pairing.unit_dot]
  exact congrFun v'.symm i

end

section
open SWP.Rank (mv zeros)
open SWP.Affine (gp)
open SWP.BlockReader (Rep)
open SWP.ClassicalSampling (Cycle Complement Fixes)
variable {K : Type} [Field K] [Algebra R K] {G : FinGroup n} {X : Fin n → Mat R (128+e)}
open SWP.LinearSeries (pair front back parts front_pair back_pair pair_parts)
variable {D : ((Fin h → R) × Func R h × (Fin t → R)) ≃+ (Fin e → R)}
variable {s : Fin n} {E : K ≃ₗ[R] (Fin h → R)} {z : Kˣ}

/-! ## The two full cycles of a Singer element -/

theorem OnPairs.power (hs : OnPairs X D s (singer E z)) (rep : Rep G X) (i : Nat) :
    OnPairs X D (gp G s i) (singer E (z^i)) := by
  induction i with
  | zero =>
    rw [gp,pow_zero,singer_one]
    intro a b c d
    exact funext (rep.act_one _)
  | succ i ih =>
    intro a b c d
    rw [gp,funext (rep.product _ _ _),hs,ih,pow_succ,singer_mul]
    rfl

theorem OnPairs.period (hs : OnPairs X D s (singer E z)) (rep : Rep G X)
    {k : Nat} (p : z^k = 1) : gp G s k = G.one := by
  have e := hs.power rep k
  rw [p,singer_one] at e
  apply rep.faith
  intro i j
  have eq (v : Vec R (128+_)) : mv (X (gp G s k)) v = mv (X G.one) v := by
    obtain ⟨a,b,c,d,rfl⟩ := point_cases (D:=D) v
    rw [e,funext (rep.act_one _)]
    rfl
  exact (Rank.mv_unit _ j i).symm.trans
    ((congrFun (eq (Pairing.unit j)) i).trans (Rank.mv_unit _ j i))

omit [Algebra R K] in
theorem cycle_of_unit {a : Kˣ} (gen : ∀ w : Kˣ, ∃ i : Nat, a^i = w)
    (V : K → Vec R (128+e)) (eq : V 0 = zeros R _)
    (act : ∀ i : Nat, mv (X (gp G s i)) (V 1) = V (a^i : Kˣ).val)
    (label : Fin q ≃ K) : Cycle G X s (V 1) (fun i => V (label i)) := by
  constructor
  · intro i
    by_cases h : label i = 0
    · exact Or.inl (congrFun ((congrArg V h).trans eq))
    obtain ⟨k,w⟩ := gen (Units.mk0 _ h)
    right
    refine ⟨k,?_⟩
    rw [act,w]
    exact .refl _
  intro i
  obtain ⟨j,eq⟩ := label.surjective (a^i : Kˣ).val
  refine ⟨j,?_⟩
  rw [act,eq]
  exact .refl _

theorem OnPairs.orbits (hs : OnPairs X D s (singer E z)) (rep : Rep G X)
    (gen : ∀ w : Kˣ, ∃ i : Nat, z^i = w) (label : Fin q ≃ K) (i : Fin h) :
    ∃ L M : Fin q → Vec R (128+e), ∃ V U, ClassicalSampling.Direct L M ∧
      Cycle G X s V L ∧ Cycle G X s U M := by
  let A := fun x => point D 0 (E x) 0 0
  let B := fun x => point D 0 0 (beta E i x) 0
  have inv : ∀ w : Kˣ, ∃ j : Nat, z⁻¹^j = w := by
    intro w
    obtain ⟨j,eq⟩ := gen w⁻¹
    exact ⟨j,by rw [inv_pow,eq,_root_.inv_inv]⟩
  refine ⟨fun j => A (label j),fun j => B (label j),A 1,B 1,?_,
    cycle_of_unit gen A ?_ ?_ label,cycle_of_unit inv B ?_ ?_ label⟩
  · intro x y u v eq
    obtain ⟨l,r⟩ := point_direct eq
    exact ⟨label.injective (E.injective l),label.injective (beta_inj E i r)⟩
  · dsimp only [A]; rw [map_zero,point_zero]
  · intro j
    dsimp only [A]
    rw [hs.power rep j,singer_apply,mul_one,LinearMap.zero_comp]
  · dsimp only [B]; rw [beta_zero,point_zero]
  intro j
  dsimp only [B]
  rw [hs.power rep j,beta_dual,inv_pow,mul_one,map_zero]

end

section
open SWP.Rank (mv zeros)
open SWP.Affine (gp)
open SWP.BlockReader (Rep)
open SWP.ClassicalSampling (Cycle Complement Fixes)
variable {K : Type} [Field K] [Algebra R K] {G : FinGroup n} {X : Fin n → Mat R (128+e)}
variable [Fintype R]

/-! ## Complementary cycles from a residual pair of dual spaces -/

theorem Paired.complement (pairs : Paired X h t) (dim : e = h+h+t) (small : t ≤ 2)
    (big : 160 ≤ 128+e) (rep : Rep G X) :
    ∃ s, Complement G X (frame R 128 e) (frame R 128 e) s (Fintype.card R) h := by
  classical
  obtain ⟨D,action⟩ := pairs
  obtain ⟨p,ch,k,pp,_⟩ := FiniteField.card' R
  have : Fact p.Prime := ⟨pp⟩
  have : NeZero h := ⟨by omega⟩
  let K := FiniteField.Extension R p h
  let _ : Fintype K := Fintype.ofFinite K
  have eq : Nat.card K = (Fintype.card R)^h := by
    rw [FiniteField.natCard_extension R p h,Nat.card_eq_fintype_card]
  let label : Fin ((Fintype.card R)^h) ≃ K :=
    (Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card (α:=K)).symm.trans eq)).symm
  have rk : Module.finrank R K = Module.finrank R (Fin h → R) := by
    rw [FiniteField.finrank_extension R p h,Module.finrank_pi,Fintype.card_fin]
  let E := LinearEquiv.ofFinrankEq _ _ rk
  obtain ⟨z,gen⟩ := IsCyclic.exists_monoid_generator (α:=Kˣ)
  obtain ⟨s,hs⟩ := action (singer E z)
  have per : z ^ (Fintype.card R ^ h - 1) = 1 := by
    rw [← eq,← Nat.card_units]
    exact pow_card_eq_one'
  exact ⟨s,hs.period rep per,hs.fixes rep,by omega,by omega,by omega,
    hs.orbits rep (fun w => (Submonoid.mem_powers_iff w z).mp (gen w)) label ⟨0,by omega⟩⟩

end

end SWP.ClassicalGeometry
