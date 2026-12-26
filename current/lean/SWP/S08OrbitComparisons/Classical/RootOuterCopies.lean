import SWP.S08OrbitComparisons.Classical.RootReaderStandard

/-! # Counting outer classes from the regular action -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat Ambient Kind)
variable {R : Type} [Field R] {a b e h l m t q p r u : Nat}
open SWP.Outer (Auto Covers)
open SWP.Pairing (Copy Ambient)
open SWP.Offered (Projection ActsLinearly nameCols nameRows)
variable {T : FinGroup m} {F : FinGroup l} {A : Ambient F R 64 e} {L : Fin l → Prop}
  {τ : Fin l → Fin m} {g : Fin l} {k c : Nat} {θ : Fin m → Fin m} {V : Fin k → Fin m → Fin m}

section

theorem regular_outer (simple : SimpleQuotients.NonabelianSimple T)
    (bound : m ≤ q^(r*r)) (large : 2 ≤ q) (hr : 128 ≤ r) :
    ∃ k, k ≤ (q^r)^3 ∧ ∃ V : Fin k → Fin m → Fin m, Covers T V := by
  obtain ⟨k,p,V,cover⟩ := SWP.External.outer_automorphisms_by_degree T
    simple m (Point.regular_degree simple)
  have hq : q ≤ 2^q := (Nat.lt_two_pow_self).le
  have le : k ≤ q * (r*r) * 3 := by
    apply Outer.exp_cancel
    apply p.trans
    apply (Nat.pow_le_pow_left bound _).trans
    rw [pow_mul 2 _ 3,pow_mul 2 q]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hq _) _
  have a : r ≤ q^r := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left large r)
  have b : 3*q ≤ q^r := by
    have h : 3 ≤ q^2 := le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_left large _)
    exact (Nat.mul_le_mul_right q h).trans (by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨k,le.trans ?_,V,cover⟩
  rw [Nat.mul_comm _ 3,← Nat.mul_assoc,show (q^r)^3 = q^r * (q^r * q^r) by ring]
  exact Nat.mul_le_mul b (Nat.mul_le_mul a a)

open SWP.SimultaneousLinear (Alphabet pack unpack)
variable {label : R → Fin q} {f f' : Fin m → Fin m}

theorem quotient_card (p : Projection A L T τ) (lin : ActsLinearly A)
    (alpha : Alphabet R q label) : m ≤ q^((128+e)*(128+e)) := by
  choose lift _ good using p.ep.surj
  rw [Nat.pow_mul]
  apply SimultaneousLinear.count (fun x =>
    SimultaneousLinear.record label (LinearSeries.natural A (lift x)))
  intro x y eq
  have h := SimultaneousLinear.read_record alpha eq
  have same : lift x = lift y := by
    apply A.faithful
    intro u
    apply LinearSeries.same_of_flat
    rw [← LinearSeries.natural_eval lin,← LinearSeries.natural_eval lin]
    exact funext (MatrixReader.same_mv h _)
  exact (good x).symm.trans ((congrArg τ same).trans (good y))

/-- Move the inner part to the input, so that it acts on the original
matrix subgroup. A covering list may have unused entries. -/
theorem outer_input (cover : Covers T V) (aut : Auto T f) :
    ∃ i t, Function.Injective (V i) ∧ ∀ x, V i (f x) = conjugate T t x := by
  obtain ⟨g,ag,inv,_⟩ := Readings.reverse aut
  obtain ⟨i,s,eq⟩ := cover g ag
  refine ⟨i,T.inv s,?_,?_⟩
  · intro x y e
    apply ag.inj
    rw [eq,eq,e]
  intro x
  have h := congrArg (conjugate T (T.inv s)) ((eq (f x)).symm.trans (inv x))
  rwa [← conjugate_mul,T.inv_mul,conjugate_one] at h

end

section
open SWP.SimultaneousLinear (Alphabet pack unpack)
variable {label : R → Fin q} {f f' : Fin m → Fin m}

/-! ## Counting restrictions without lifting an outer automorphism -/

/-- A name for an automorphism restricted to the base copy. -/
structure Names (A : Ambient F R 64 e) (T : FinGroup m) (τ : Fin l → Fin m)
    (b : Nat) where
  desc : (Fin m → Fin m) → Fin b → Prop
  all : ∀ f, Auto T f → ∃ i, desc f i
  unique : ∀ {f f' i}, desc f i → desc f' i → ∀ x, Copy A Pairing.Prime x →
    f (τ x) = f' (τ x)

def innerSize (q e : Nat) := q^((128+e)*128+128*(128+e))

def innerName (A : Ambient F R 64 e) (label : R → Fin q) (g : Fin l) :
    Fin (innerSize q e) :=
  Offered.join (nameCols label (A.act g)) (nameRows label (A.act (F.inv g)))

theorem outer_names (cover : Covers T V) (p : Projection A L T τ)
    (lin : ActsLinearly A) (alpha : Alphabet R q label)
    (inside : ∀ x, Copy A Pairing.Prime x → L x) :
    Nonempty (Names A T τ (innerSize q e * k)) := by
  let desc := fun f : Fin m → Fin m => fun u : Fin (innerSize q e * k) =>
    ∃ (g : Fin l) (i : Fin k), pack i (innerName A label g) = u ∧
      Function.Injective (V i) ∧ ∀ x, Copy A Pairing.Prime x →
        V i (f (τ x)) = τ (conjugate F g x)
  refine ⟨desc,?_,?_⟩
  · intro f hf
    obtain ⟨i,t,inj,eq⟩ := outer_input cover hf
    obtain ⟨g,hg,rfl⟩ := p.ep.surj t
    have hom : Section.Hom F L T τ := p.ep.mul
    exact ⟨_,g,i,rfl,inj,fun x mem =>
      (eq _).trans (hom.conj p.group hg (inside _ mem)).symm⟩
  rintro f f' _ ⟨g,i,rfl,inj,eq⟩ ⟨a,j,h,_,eq'⟩ x mem
  obtain ⟨rfl,same⟩ := SimultaneousLinear.unpack h
  obtain ⟨cols,rows⟩ := Offered.split_join same
  apply inj
  rw [eq _ mem,eq' _ mem,Offered.conjugate_same lin mem
    (Offered.read_cols alpha cols) (Offered.read_rows alpha rows)]

/-! ## A uniform bound on the number of restrictions -/

theorem names_exist (simple : SimpleQuotients.NonabelianSimple T) (p : Projection A L T τ)
    (lin : ActsLinearly A) (alpha : Alphabet R q label)
    (inside : ∀ x, Copy A Pairing.Prime x → L x) :
    ∃ b, b ≤ (q^(128+e))^259 ∧ Nonempty (Names A T τ b) := by
  obtain ⟨k,bound,V,cover⟩ := regular_outer simple (quotient_card p lin alpha) alpha.two
    (by omega)
  refine ⟨_,?_,outer_names cover p lin alpha inside⟩
  have h : innerSize q e = (q^(128+e))^256 := by
    rw [innerSize,Nat.mul_comm 128 (128+e),← Nat.mul_add,pow_mul]
  rw [h,show 259 = 256+3 from rfl,pow_add _ 256 3]
  exact Nat.mul_le_mul_left _ bound

def OfferedSet (A : Ambient F R 64 e) (T : FinGroup m) (τ : Fin l → Fin m)
    (D : Fin m → Prop) :=
  ∃ θ, Auto T θ ∧ ∀ z, (∃ x, Copy A Pairing.Prime x ∧ θ (τ x) = z) ↔ D z

theorem Names.count (names : Names A T τ b) {D : Fin k → Fin m → Prop}
    (dist : Offered.Distinct D) (off : ∀ i, OfferedSet A T τ (D i)) : k ≤ b := by
  choose θ aut eq using off
  choose code desc using fun i => names.all _ (aut i)
  apply SimultaneousLinear.count code
  intro i j same
  have u := names.unique ((show code i = code j from same) ▸ desc i) (desc j)
  apply dist i j
  intro z
  rw [← eq,← eq]
  exact exists_congr fun x => and_congr_right fun h => by rw [u x h]

end

section
open SWP.SimultaneousLinear (Alphabet pack unpack)
variable {label : R → Fin q} {f f' : Fin m → Fin m}
open SWP.Pairing (Full Volume Compatible Fixed SolubleOver Isometry)
variable {kind : Kind} {form : Vec R e → Vec R e → R} {σ : R → R} {Δ : Mat R 64 → R}
  {D : Fin m → Prop}

/-! ## The size of each offered image and the sum over distinct images -/

theorem offered_set [DecidableEq R] (full : Full A) (det : Volume Δ)
    (off : Offered.IsOffered A T τ Δ D) : OfferedSet A T τ D := by
  obtain ⟨θ,aut,u⟩ := off
  have iff := Pairing.characterization (Pairing.prime R) det (full.available Pairing.Prime)
  refine ⟨θ,aut,?_⟩
  intro t
  rw [← u]
  constructor
  · rintro ⟨x,h,e⟩
    exact ⟨_,⟨_,(iff x).mpr h,rfl⟩,e⟩
  rintro ⟨_,⟨x,h,rfl⟩,e⟩
  exact ⟨_,(iff x).mp h,e⟩

theorem OfferedSet.size [DecidablePred D] (off : OfferedSet A T τ D)
    (lin : ActsLinearly A) (alpha : Alphabet R q label) :
    coreCard D ≤ (q^(128+e))^128 := by
  obtain ⟨θ,_,eq⟩ := off
  have mem := (eq _).mp ⟨F.one,(Pairing.subgroup A Pairing.Prime).1,rfl⟩
  obtain ⟨p,_,hp⟩ := Section.number D mem
  choose c hc good using fun i => (eq (p i)).mpr (hp.valid i)
  rw [← pow_mul]
  apply SimultaneousLinear.count (fun i => nameCols label (A.act (c i)))
  intro i j e
  have a := Offered.from_columns lin (hc i) (hc j) (Offered.read_cols alpha e)
  apply hp.inj
  rw [← good i,← good j,a]

theorem Names.total {D : Fin k → Fin m → Prop} [∀ i, DecidablePred (D i)]
    (names : Names A T τ b) (le : b ≤ (q^(128+e))^259)
    (lin : ActsLinearly A) (alpha : Alphabet R q label) (dist : Offered.Distinct D)
    (off : ∀ i, OfferedSet A T τ (D i)) :
    Probability.sumFin k (fun i => coreCard (D i)) ≤ q^(387*(128+e)) := by
  have size := Probability.sumFin_mono (g:=fun _ : Fin k => (q^(128+e))^128)
    (fun i => (off i).size lin alpha)
  rw [Probability.sumFin_const] at size
  apply size.trans
  have h := Nat.mul_le_mul_right ((q^(128+e))^128) ((names.count dist off).trans le)
  rw [← pow_add,show 259+128 = 387 by decide] at h
  rw [Nat.mul_comm 387,pow_mul q (128+e) 387]
  exact h

/-! ## Lemma 8.26 by counting restrictions to the original copy -/

theorem copy_names (simple : SimpleQuotients.NonabelianSimple T) (p : Projection A L T τ)
    (lin : ActsLinearly A) (full : Full A)
    (law : kind = .unitary → Fixed σ 1)
    (chain : SolubleOver F L (Isometry A kind σ form)) (alpha : Alphabet R q label) :
    ∃ b, b ≤ (q^(128+e))^259 ∧ Nonempty (Names A T τ b) := by
  have compat : Compatible form := fun _ _ _ _ a b => by rw [funext a,funext b]
  have h := Pairing.embedded (by decide : 3 ≤ 64) (Pairing.prime R).one
    (full.available Pairing.Prime) compat (Pairing.base_coefficients kind law) chain
  exact names_exist simple p lin alpha h.2

/-- A.10 bounds the number of outer classes. Only the inner part of
each action is encoded by columns and rows in the matrix group. -/
theorem offered_total [Fintype R] {D : Fin k → Fin m → Prop} [∀ i, DecidablePred (D i)]
    (simple : SimpleQuotients.NonabelianSimple T) (p : Projection A L T τ)
    (lin : ActsLinearly A) (full : Full A)
    (law : kind = .unitary → Fixed σ 1)
    (chain : SolubleOver F L (Isometry A kind σ form))
    (dist : Offered.Distinct D)
    (off : ∀ i, Offered.IsOffered A T τ LinearSeries.det (D i)) :
    Probability.sumFin k (fun i => coreCard (D i)) ≤ (Fintype.card R)^(387*(128+e)) := by
  classical
  obtain ⟨label,alpha,_⟩ := labels R
  obtain ⟨b,le,⟨names⟩⟩ := copy_names simple p lin full law chain alpha
  exact names.total le lin alpha dist (fun i => offered_set full LinearSeries.volume (off i))

/-! ## Simultaneous readings from class and restriction counts -/

theorem Names.restrict (p : Names A T τ b) (off : OfferedSet A T τ D)
    {Y : Fin a → Fin m} (sub : ∀ i, D (Y i)) :
    ∃ U : Fin b → Fin m → Fin m, Readings.Restrictions T Y U := by
  obtain ⟨θ,aut,eq⟩ := off
  refine Readings.choose_names T Y (fun f => p.desc (fun x => f (θ x)))
    (fun f hf => p.all _ (Readings.comp hf aut)) ?_
  intro f g i hf hg z
  obtain ⟨x,hx,e⟩ := (eq _).mpr (sub z)
  rw [← e]
  exact p.unique hf hg _ hx

set_option exponentiation.threshold 500 in
theorem reading_cost (large : 2 ≤ q) (classes : c ≤ 100*q^(128+e))
    (names : b ≤ (q^(128+e))^259) (k : Nat) :
    k*k*(c*b) ≤ (k*q^(128+e))^263 := by
  cases k with
  | zero => simp
  | succ k =>
    let X := (k+1)*q^(128+e)
    have big : 100 ≤ q^(128+e) :=
      (show 100 ≤ 2^7 by decide).trans
        ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ 128+e by omega)).trans
          (Nat.pow_le_pow_left large _))
    have hq : q^(128+e) ≤ X := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hk : k+1 ≤ X := Nat.le_mul_of_pos_right _ (by omega)
    have hc : c ≤ X*X := classes.trans (Nat.mul_le_mul (big.trans hq) hq)
    have hb : b ≤ X^259 := names.trans (Nat.pow_le_pow_left hq 259)
    refine (Nat.mul_le_mul (Nat.mul_le_mul hk hk) (Nat.mul_le_mul hc hb)).trans ?_
    change X*X*(X*X*X^259) ≤ X^263
    rw [← pow_two,← pow_add,← pow_add,show 2+(2+259)=263 by decide]

theorem readings_with_classes [Fintype R] (simple : SimpleQuotients.NonabelianSimple T)
    (p : Projection A L T τ) (lin : ActsLinearly A) (full : Full A)
    (law : kind = .unitary → Fixed σ 1)
    (chain : SolubleOver F L (Isometry A kind σ form))
    (classes : ∃ s, s ≤ 100*(Fintype.card R)^(128+e) ∧
      ∃ B : Fin s → Fin m → Fin m, Readings.Classes T B)
    (off : Offered.IsOffered A T τ LinearSeries.det D)
    {Y : Fin a → Fin m} (sub : ∀ i, D (Y i)) (k : Nat) :
    ∃ l, l ≤ (k*(Fintype.card R)^(128+e))^263 ∧
      ∃ f : Fin l → Int → Fin a → Fin m, ReadingShift.Representatives T Y k f := by
  classical
  obtain ⟨label,alpha,_⟩ := labels R
  obtain ⟨b,le,⟨names⟩⟩ := copy_names simple p lin full law chain alpha
  obtain ⟨U,hU⟩ := names.restrict (offered_set full LinearSeries.volume off) sub
  obtain ⟨s,c,B,hB⟩ := classes
  obtain ⟨l,hl,f⟩ := Readings.representatives simple hB hU k
  exact ⟨l,hl.trans (reading_cost alpha.two c le k),f⟩

end

end SWP.ClassicalGeometry
