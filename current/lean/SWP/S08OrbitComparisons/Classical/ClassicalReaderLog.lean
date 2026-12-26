import SWP.S08OrbitComparisons.Classical.ClassicalReaderEmit

/-! # The scalar kernel transports conjugation to projective matrix data -/

namespace SWP.ClassicalReader
open SWP.PositiveWalk
open SWP.Pairing (Mat)
open SWP.MatrixReader (Same FieldAlphabet)
open SWP.CosetReader (product)
open SWP.SimultaneousLinear (Alphabet)
open SWP.BlockReader (Rep Block Basis)
variable {R : Type} [Field R] {a b c d e f h k l m n p q r t u v w : Nat} {G : FinGroup n}
  {H : FinGroup d} {T : FinGroup m} {π : Fin n → Fin d} {ρ : Fin n → Fin m} {X : Fin n → Mat R r}
  {label : R → Fin q} {bits : R → Fin k → Bool} {J : Candidates.Tests R r} {B : Fin b → Block R r}
  {order : List (Fin b)}

section
open SWP.Rank (mm mv_mm)
open SWP.MatrixReader (Instance cast same_mul same_mv raw)
open SWP.Candidates (scale Unipotent)
open SWP.Restriction (IsScalar Irreducible HasEigen)
open SWP.SimultaneousLinear (Embedding)
variable {E : Type} [Field E] {φ : R → E} {S : Fin a → Fin m} {σ : Fin m → Fin n}

theorem Model.same_image (M : Model G H π T ρ X J S q)
    {g z : Fin n} (hg : π g = H.one) (hz : π z = H.one) (e : ρ g = ρ z) :
    ∃ c, Same (X g) (scale c (X z)) := by
  have K := M.group.epi.ker.1
  have iz := K.2.2 _ hz
  have p := M.group.hom
  have h : ρ (G.mul g (G.inv z)) = T.one := by
    rw [p _ _ hg iz,p.inv K hz,e,T.mul_inv]
  obtain ⟨c,t⟩ := M.center _ (K.2.1 _ _ hg iz) h
  have D := M.group.rep
  have eq : Same (X g) (mm (X (G.mul g (G.inv z))) (X z)) := by
    apply Same.trans _ (D.mul _ _)
    rw [G.mul_assoc,G.inv_mul,G.mul_one]
    exact Same.refl _
  refine ⟨c,?_⟩
  intro i j
  have x := same_mv eq (Pairing.unit j) i
  rw [Rank.mv_unit,mv_mm,t _ i,Rank.mv_unit] at x
  exact x

def probes (X : Fin n → Mat R r) (S : Fin a → Fin m) (σ : Fin m → Fin n) :=
  fun i => X (σ (S i))

def observed (T : FinGroup m) (X : Fin n → Mat R r) (S : Fin a → Fin m)
    (σ : Fin m → Fin n) (x : Fin m) := fun i => X (σ (conjugate T x (S i)))

theorem Model.projective (M : Model G H π T ρ X J S q) (D : SectionData H π ρ X S σ) (x) :
    Candidates.Projective (X (σ x)) (X (G.inv (σ x))) (probes X S σ) (observed T X S σ x) := by
  intro i
  have K := M.group.epi.ker.1
  have c := K.2.1 _ _ (K.2.1 _ _ (D.mem x) (D.mem (S i))) (K.2.2 _ (D.mem x))
  have h : ρ (σ (conjugate T x (S i))) = ρ (conjugate G (σ x) (σ (S i))) := by
    rw [D.proj,M.group.hom.conj K (D.mem x) (D.mem _),D.proj,D.proj]
  obtain ⟨b,p⟩ := M.same_image (D.mem _) c h
  have f := M.group.rep
  have a := (f.mul (G.mul (σ x) (σ (S i))) (G.inv (σ x))).trans
    (same_mul (f.mul _ _) (Same.refl _))
  exact ⟨b,fun j l => (p j l).trans (congrArg (b * ·) (a j l))⟩

end

section
open SWP.Rank (mm mv_mm)
open SWP.MatrixReader (Instance cast same_mul same_mv raw)
open SWP.Candidates (scale Unipotent)
open SWP.Restriction (IsScalar Irreducible HasEigen)
open SWP.SimultaneousLinear (Embedding)
variable {E : Type} [Field E] {φ : R → E} {S : Fin a → Fin m} {σ : Fin m → Fin n}

/-! ## The actual two lists supply every raw bit for the candidate algorithm -/

theorem Model.observed_unipotent (M : Model G H π T ρ X J S q)
    (D : SectionData H π ρ X S σ) (x i) : Unipotent (observed T X S σ x i) := by
  obtain ⟨j,e⟩ := M.stable i x
  unfold observed
  rw [← e]
  exact D.unip j

variable [DecidableEq R]

def input (M : Model G H π T ρ X J S q) (D : SectionData H π ρ X S σ)
    (base : Fin r) (x : Fin m) : Instance (probes X S σ) :=
  ⟨X (σ x),X (G.inv (σ x)),observed T X S σ x,inverse M.group.rep _,
    Candidates.lift_data base (inverse M.group.rep _) D.unip
      (M.observed_unipotent D x) (M.projective D x)⟩

theorem Model.inputs (M : Model G H π T ρ X J S q) (D : SectionData H π ρ X S σ)
    (base : Fin r) : Lifts G H π T ρ X J (input M D base) :=
  ⟨fun x => M.member _ (D.mem x),fun x => ⟨_,D.mem x,D.proj x,Same.refl _⟩,M.full⟩

theorem Model.raw (M : Model G H π T ρ X J S q) (D : SectionData H π ρ X S σ)
    (base : Fin r) (ore : Mixed.Ore T) (cls : Width T w) (fit : a ≤ 2^t)
    (bits : R → Fin k → Bool) :
    Raw T S (fun x => raw _ bits (input M D base x)) (rawCost a t w) := by
  intro i
  apply bit_gate ore M.stable (constants M.contains cls) cls fit i.1
  intro x y e
  change bits (X (σ (conjugate T x (S i.1))) i.2.1 i.2.2.1) i.2.2.2 =
    bits (X (σ (conjugate T y (S i.1))) i.2.1 i.2.2.1) i.2.2.2
  rw [e]

end

section
open SWP.Rank (mm mv_mm)
open SWP.MatrixReader (Instance cast same_mul same_mv raw)
open SWP.Candidates (scale Unipotent)
open SWP.Restriction (IsScalar Irreducible HasEigen)
open SWP.SimultaneousLinear (Embedding)
variable {E : Type} [Field E] {φ : R → E} {S : Fin a → Fin m} {σ : Fin m → Fin n}

/-! ## Extension of scalars preserves the representation and its scalar kernel -/

def extend (φ : R → E) (X : Fin n → Mat R r) := fun g => cast φ (X g)

omit [Field R] [Field E] in
theorem cast_same {A C : Mat R r} (φ : R → E) (h : Same A C) : Same (cast φ A) (cast φ C) :=
  fun i j => congrArg φ (h i j)

theorem Model.extend_rep (M : Model G H π T ρ X J S q) (ext : Embedding φ) :
    Restriction.Rep G (fun g => π g = H.one) (extend φ X) := by
  have D := M.group.rep
  refine ⟨M.group.epi.ker.1,?_,?_⟩
  · have id := (cast_same φ D.one).trans (MatrixReader.cast_eye ext r)
    exact fun v i => (same_mv id v i).trans (Rank.mv_eye v i)
  intro g z _ _ v i
  have eq : Same (extend φ X (G.mul g z)) (mm (extend φ X g) (extend φ X z)) :=
    (cast_same φ (D.mul _ _)).trans (ext.product (M:=X g) (N:=X z)
      (fun _ _ => rfl) (fun _ _ => rfl))
  exact (same_mv eq v i).trans (mv_mm _ _ _ _)

theorem cast_scalar (ext : Embedding φ) {A : Mat R r} (h : IsScalar A) : IsScalar (cast φ A) := by
  obtain ⟨c,h⟩ := h
  have rel : Same (cast φ A) (scale (φ c) (Pairing.eye E r)) := by
    intro i j
    have e := h (Pairing.unit j) i
    rw [Rank.mv_unit] at e
    apply Eq.trans (congrArg φ e)
    rw [ext.mul]
    have p := Rank.mv_eye (Pairing.unit (R:=R) j) i
    rw [Rank.mv_unit] at p
    exact congrArg (φ c * ·) ((congrArg φ p.symm).trans (MatrixReader.cast_eye ext r i j))
  exact ⟨φ c,fun v => Candidates.scaled_eigen rel (Rank.mv_eye v)⟩

theorem Model.spanning (M : Model G H π T ρ X J S q) (D : SectionData H π ρ X S σ)
    (ext : Embedding φ) (abs : Irreducible (extend φ X) (fun g => π g = H.one)) :
    Irreducible (fun i => cast φ (probes X S σ i)) CosetWords.Whole := by
  obtain ⟨x,ne,cls⟩ := M.contains
  apply Candidates.probe_irreducible (S:=fun i => σ (S i)) (M.extend_rep ext)
    M.group.hom (fun i => D.mem _) M.simple.2 ne _ _ abs (fun _ => Same.refl _)
  · intro g
    obtain ⟨i,h⟩ := cls g
    exact ⟨i,(D.proj _).trans h⟩
  exact fun z h e => cast_scalar ext (M.center z h e)

end

section
open SWP.Rank (mm mv_mm)
open SWP.MatrixReader (Instance cast same_mul same_mv raw)
open SWP.Candidates (scale Unipotent)
open SWP.Restriction (IsScalar Irreducible HasEigen)
open SWP.SimultaneousLinear (Embedding)
variable {E : Type} [Field E] {φ : R → E} {S : Fin a → Fin m} {σ : Fin m → Fin n}

/-! ## Reading the projective element from its conjugated probes -/

omit [Field R] in
theorem enum_field (alpha : Alphabet R q label) (onto : ∀ i, ∃ z, label z = i) :
    ∃ f : Fin q → R, ∀ z, ∃ i, f i = z := by
  obtain ⟨f,h⟩ := CosetWords.finite_selection (fun i z => label z = i) onto
  exact ⟨f,fun z => ⟨label z,alpha.inj _ _ (h _)⟩⟩

def stages (k u r) := cost (Candidates.depth 0 k u + 3) k u r

variable [DecidableEq R] [DecidableEq E]

theorem read (M : Model G H π T ρ X J S q) (basis : Basis G X B order)
    (alpha : Alphabet R q label) (onto : ∀ i, ∃ z, label z = i)
    (ext : Embedding φ) (abs : Irreducible (extend φ X) (fun g => π g = H.one))
    (split : ∀ A : Mat E r, HasEigen A)
    (ore : Mixed.Ore T) (cls : Width T w)
    (pos : 0 < k) (le : q ≤ 2^k) (hr : 0 < r) (fit : r ≤ 2^u) (size : a ≤ 2^t) :
    ∃ v : Mixed.Word a,
      v.length ≤ price r (q^(12*r)) (stages k u r) (rawCost a t w) ∧ Mixed.Reader T S v := by
  let base : Fin r := ⟨0,hr⟩
  obtain ⟨σ,D⟩ := M.sectionData
  obtain ⟨bits,sep,P,wires⟩ := Candidates.recover alpha onto le base fit ext
    (M.spanning D ext abs) (fun A _ => split A)
  obtain ⟨enum,all⟩ := enum_field alpha onto
  have K : FieldAlphabet R k := ⟨q,le,enum,all⟩
  obtain ⟨Y,keep,o⟩ := options M.group (M.inputs D base)
    ((wires J).1.restrict (input M D base)) (fun _ => (wires J).2 _) all
  obtain ⟨xs,F,h⟩ := factors M.group o basis K alpha le pos fit hr sep
  exact h.word ore (M.raw D base ore cls size bits)
    ((constants M.contains cls).mono (Nat.le_add_right _ _))

end

/-! ## The quadratic logarithm in candidate recovery fits linear rank depth -/

theorem square_step (e : 3 ≤ n) : (n+1)*(n+1) ≤ n*n*2 := by
  rw [Nat.succ_mul,Nat.mul_succ,Nat.add_assoc,Nat.mul_two]
  apply Nat.add_le_add_left
  have a : n + (n+1) ≤ n + (n+n) := Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.le_trans (by decide : 1 ≤ 3) e) n) n
  apply Nat.le_trans a
  have b : n+(n+n) = n*3 := by
    rw [Nat.mul_succ,Nat.mul_two,Nat.add_assoc]
  rw [b]
  exact Nat.mul_le_mul_left _ e

theorem log_square (u : Nat) : (u+1)*(u+1) ≤ 3*2^u := by
  induction u with
  | zero => decide
  | succ u ih =>
    cases u with
    | zero => decide
    | succ u =>
      cases u with
      | zero => decide
      | succ u =>
        rw [Nat.pow_succ,← Nat.mul_assoc]
        exact Nat.le_trans (square_step (Nat.succ_le_succ
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le u))))) (Nat.mul_le_mul_right _ ih)

theorem recovery (size : 2^u ≤ 2*r) (k) : Candidates.depth 0 k u ≤ r*k*276 := by
  have a := Nat.le_trans (log_square u) (Nat.mul_le_mul_left _ size)
  rw [← Nat.mul_assoc,Nat.mul_comm (3*2)] at a
  unfold Candidates.depth
  rw [Nat.zero_add,← Nat.mul_assoc]
  have h := Nat.mul_le_mul_right 46 (Nat.mul_le_mul_right k a)
  rw [Nat.mul_assoc r (3*2),Nat.mul_comm (3*2),← Nat.mul_assoc,Nat.mul_assoc (r*k)] at h
  exact h

/-! ## An explicit depth bound for the full reader -/

theorem add {x y z b : Nat} (p : x ≤ k*y) (f : z ≤ k*b) : x+z ≤ k*(y+b) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add p f

theorem small (hr : 0 < r) (pk : 0 < k) (u : Nat) : u ≤ r*k*u :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos hr pk)

theorem dot (hr : 0 < r) (pk : 0 < k) (le : u ≤ r)
    (p : h ≤ r*k*b) : BlockReader.dotDepth h k u ≤ r*k*(b+4+4) := by
  have a := MatrixReader.gate_bound pk
  have c := Nat.mul_le_mul le a
  have d := Nat.mul_le_mul (show 1 ≤ r from hr) a
  rw [Nat.one_mul,← Nat.mul_assoc] at d
  rw [← Nat.mul_assoc] at c
  exact add (add p d) c

theorem depth (hr : 0 < r) (pk : 0 < k) (le : u ≤ r) (size : 2^u ≤ 2*r) :
    stages k u r ≤ r*k*475 := by
  have a := add (recovery size k) (small hr pk 3)
  have b := dot hr pk le (dot hr pk le a)
  have e : (r+1)*(k*49) ≤ r*k*98 := by
    have h := Nat.mul_le_mul_right (k*49) (Nat.add_le_add_left (show 1 ≤ r from hr) r)
    rw [Nat.add_mul r r,← Nat.mul_assoc r k 49,
      ← Nat.mul_add] at h
    exact h
  have c : k ≤ r*k*1 := by rw [Nat.mul_one]; exact Nat.le_mul_of_pos_left _ hr
  have f := small hr pk 1
  have d : BlockReader.depth (Candidates.depth 0 k u + 3) k u r ≤ r*k*395 :=
    add (add (add b e) f) c
  have g : trial (BlockReader.depth (Candidates.depth 0 k u + 3) k u r) k r ≤ r*k*433 :=
    add (add d (Nat.le_refl (r*k*37))) f
  exact add (add (add (add (add (add g f) c) f) f) c) (Nat.le_refl (r*k*37))

section
variable {x y : Nat}

/-! ## Products and sums within an explicit linear exponent -/

def Cap (q r b x : Nat) := x ≤ q^(b*r)

theorem Cap.mono (h : Cap q r b x) (e : y ≤ x) : Cap q r b y := Nat.le_trans e h

theorem Cap.mul (h : Cap q r b x) (e : Cap q r c y) : Cap q r (b+c) (x*y) := by
  unfold Cap
  rw [Nat.add_mul,Nat.pow_add]
  exact Nat.mul_le_mul h e

theorem Cap.pow (h : Cap q r b x) (k : Nat) : Cap q r (k*b) (x^k) := by
  have z := Nat.pow_le_pow_left (show x ≤ q^(b*r) from h) k
  rw [← Nat.pow_mul,Nat.mul_comm _ k,← Nat.mul_assoc] at z
  exact z

theorem Cap.base (hr : 0 < r) (hq : 2 ≤ q) : Cap q r 1 q := by
  unfold Cap
  rw [Nat.one_mul]
  have p := Nat.pow_le_pow_right (n:=q) (Nat.lt_of_lt_of_le (by decide : 0 < 2) hq)
    (show 1 ≤ r from hr)
  rw [Nat.pow_one] at p
  exact p

theorem Cap.rank (hq : 2 ≤ q) : Cap q r 1 r := by
  unfold Cap
  rw [Nat.one_mul]
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hq _)

theorem Cap.fixed (hr : 0 < r) (hq : 2 ≤ q) (x) : Cap q r x x := by
  have p := ((base hr hq).mono hq).pow x
  rw [Nat.mul_one] at p
  exact p.mono (Nat.le_of_lt Nat.lt_two_pow_self)

theorem Cap.one (q r : Nat) : Cap q r 0 1 := by
  unfold Cap
  rw [Nat.zero_mul,Nat.pow_zero]

theorem Cap.add (h : Cap q r b x) (e : Cap q r c y) (hr : 0 < r) (hq : 2 ≤ q) :
    Cap q r (1+(b+c)) (x+y) := by
  have p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hq
  have a : Cap q r (b+c) (q^(b*r)*q^(c*r)) :=
    Cap.mul (Nat.le_refl _) (Nat.le_refl _)
  apply (((base hr hq).mono hq).mul a).mono
  rw [Nat.two_mul]
  exact Nat.add_le_add (Nat.le_trans h (Nat.le_mul_of_pos_right _ (Nat.pow_pos p)))
    (Nat.le_trans e (Nat.le_mul_of_pos_left _ (Nat.pow_pos p)))

end

/-! ## Conversion of logarithmic depth and class width to explicit exponents -/

theorem amplification (pk : 0 < k) (hr : 0 < r) (hq : 2 ≤ q)
    (le : u ≤ r) (fit : 2^u ≤ 2*r) (size : 2^k ≤ 2*q) :
    Cap q r 3800 (16^stages k u r) := by
  have p : 2^k ≤ q^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans size (Nat.mul_le_mul_right _ hq)
  have h : (2^4)^(r*k*475) = (2^k)^(1900*r) := by
    rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (r*k) 475,
      ← Nat.mul_assoc 4 475,← Nat.mul_assoc (4*475),Nat.mul_comm _ k]
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 16) (depth hr pk le fit))
  change (2^4)^(r*k*475) ≤ q^(3800*r)
  rw [h]
  have e := Nat.pow_le_pow_left p (1900*r)
  rw [← Nat.pow_mul q,← Nat.mul_assoc] at e
  exact e

def width (v k r : Nat) := v*(k*(r*r))

theorem class_width (cls : SimultaneousLinear.ClassWidth v) (simple : SimpleQuotients.NonabelianSimple T)
    (order : m ≤ q^(r*r)) (size : q ≤ 2^k) : Width T (width v k r) := by
  have e := Nat.le_trans order (Nat.pow_le_pow_left size _)
  rw [← Nat.pow_mul] at e
  exact cls T simple _ e

theorem width_cap (hr : 0 < r) (hq : 2 ≤ q) (le : k ≤ q) :
    Cap q r (v+3) (width v k r) :=
  (Cap.fixed hr hq v).mul (((Cap.base hr hq).mono le).mul
    ((Cap.rank hq).mul (Cap.rank hq)))

/-! ## An exponent uniform in the field, the rank and the probe list -/

def leafExp (w : Nat) :=
  let pair := 1+(0+w)
  let letter := 1+((1+(w+pair))+w)
  1+(w+(w+letter))

def rawExp (b w : Nat) := 1+(w+(b+(2*(1+b)+leafExp w)))

def exponent (b v : Nat) := 1+(12+(3800+rawExp b (v+3)))

theorem leaf_cap (hr : 0 < r) (hq : 2 ≤ q) (p : Cap q r v w) :
    Cap q r (leafExp v) (leafCost w) := by
  have h := (Cap.one q r).add p hr hq
  have f := (p.add h hr hq).add p hr hq
  exact p.add (p.mul f) hr hq

theorem raw_cap (hr : 0 < r) (hq : 2 ≤ q) (p : Cap q r v w)
    (size : Cap q r b a) (bound : 2^t ≤ 2*a) :
    Cap q r (rawExp b v) (rawCost a t w) := by
  have d := ((((Cap.base hr hq).mono hq).mul size).mono bound).pow 2
  rw [← Nat.pow_mul,Nat.mul_comm t 2,Nat.pow_mul] at d
  exact p.add (size.mul (d.mul (leaf_cap hr hq p))) hr hq

theorem price_cap (pk : 0 < k) (hr : 0 < r) (hq : 2 ≤ q) (kq : k ≤ q)
    (le : u ≤ r) (fit : 2^u ≤ 2*r) (size : 2^k ≤ 2*q)
    (p : Cap q r b a) (bound : 2^t ≤ 2*a) :
    Cap q r (exponent b v)
      (price r (q^(12*r)) (stages k u r) (rawCost a t (width v k r))) := by
  have z := raw_cap hr hq (width_cap (v:=v) hr hq kq) p bound
  have c : Cap q r 12 (q^(12*r)) := Nat.le_refl _
  exact (Cap.rank hq).mul (c.mul ((amplification pk hr hq le fit size).mul z))

section
open SWP.Rank (mm mv_mm)
open SWP.MatrixReader (Instance cast same_mul same_mv raw)
open SWP.Candidates (scale Unipotent)
open SWP.Restriction (IsScalar Irreducible HasEigen)
open SWP.SimultaneousLinear (Embedding)
variable {E : Type} [Field E] {φ : R → E} {S : Fin a → Fin m} {σ : Fin m → Fin n}

/-! ## Counting projective elements and choosing logarithms -/

theorem Model.order_bound (M : Model G H π T ρ X J S q) (alpha : Alphabet R q label) :
    m ≤ q^(r*r) := by
  obtain ⟨σ,D⟩ := M.sectionData
  rw [Nat.pow_mul]
  apply SimultaneousLinear.count (fun x => SimultaneousLinear.record label (X (σ x)))
  intro x y e
  have eq := M.group.rep.faith (SimultaneousLinear.read_record alpha e)
  exact (D.proj x).symm.trans ((congrArg ρ eq).trans (D.proj y))

theorem Model.positive (M : Model G H π T ρ X J S q) : 0 < a := by
  obtain ⟨_,_,p⟩ := M.contains
  obtain ⟨i,_⟩ := p T.one
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt

theorem logs (pos : 0 < a) : ∃ t, t ≤ a ∧ a ≤ 2^t ∧ 2^t ≤ 2*a := by
  obtain ⟨t,f,h,z⟩ := Signature.ceil pos (Nat.le_of_lt Nat.lt_two_pow_self)
  exact ⟨t,f,h,Nat.le_of_lt z⟩

theorem log_pos (le : q ≤ 2^k) (hq : 2 ≤ q) : 0 < k := by
  cases k with
  | zero => exact (Nat.not_succ_le_self 1 (Nat.le_trans hq le)).elim
  | succ k => exact Nat.succ_pos _

end

end SWP.ClassicalReader
