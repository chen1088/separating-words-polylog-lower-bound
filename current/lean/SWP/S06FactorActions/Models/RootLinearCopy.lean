import SWP.Foundations.Mathlib.ClassicalGroups
import SWP.S06FactorActions.Models.RootLinearImage

/-! # Extending the paired action without enlarging the finite group -/

namespace SWP.LinearSeries

section
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat combine unit eye)
open SWP.Rank (mv zeros)
variable {E : Type} [Field E] {a b c d e n : Nat}
open SWP.Pairing (Ambient Space Same mix Elementary Available Prime Copy)
open SWP.SimultaneousLinear (Embedding)
variable {R : Type} [Field R] {ι : R → E} {G : FinGroup n} {A : Ambient G R d e}

def liftAct (ι : R → E) (A : Ambient G R d e) (g) (u : Space E d e) :=
  unpack (mv (extend ι (natural A g)) (flatten u))

theorem liftAct_eval (g) (u : Space E d e) :
    flatten (liftAct ι A g u) = mv (extend ι (natural A g)) (flatten u) :=
  flatten_unpack _

def ambient (f : Embedding ι) (lin : Offered.ActsLinearly A) : Ambient G E d e where
  act := liftAct ι A
  one u := by
    apply same_of_flat
    rw [liftAct_eval]
    exact funext ((extended_rep f (matrices lin).rep).one _)
  mul g h u := by
    apply same_of_flat
    rw [liftAct_eval,liftAct_eval,liftAct_eval]
    exact funext ((extended_rep f (matrices lin).rep).mul trivial trivial _)
  faithful g h p := by
    apply mat_injective lin
    intro i j
    have z := congrArg flatten (same_eq (p (unpack (unit j))))
    rw [liftAct_eval,liftAct_eval,flatten_unpack] at z
    apply embedded_injective f
    exact (Rank.mv_unit (extend ι (natural A g)) j i).symm.trans
      ((congrFun z i).trans (Rank.mv_unit _ _ _))

theorem ambient_linear (f : Embedding ι) (lin : Offered.ActsLinearly A) :
    Offered.ActsLinearly (ambient f lin) := by
  intro g
  constructor
  · intro u v h
    rw [same_eq h]
    exact Same.refl _
  intro s u v
  apply same_of_flat
  change flatten (liftAct ι A g _) = flatten (mix _ (liftAct ι A g _) (liftAct ι A g _))
  rw [flatten_mix,liftAct_eval,liftAct_eval,liftAct_eval,flatten_mix,Linear.mv _ s]

def whole (H : Ambient G E d e) : Constituent.Quot H (d+d+e) where
  rel u x := flatten u = x
  onto x := ⟨unpack x,flatten_unpack _⟩
  respect h p := (congrArg flatten (same_eq h)).symm.trans p
  single p q := congrFun (p.symm.trans q)
  zero := by
    apply parts
    · rw [flatten,front_pair]
      apply parts
      · rw [front_pair]; rfl
      rw [back_pair]; rfl
    rw [flatten,back_pair]; rfl
  add s p q := by rw [flatten_mix,p,q]
  equiv p := by rw [same_eq (H.one _),p,funext (Rank.mv_eye _)]

theorem natural_action (f : Embedding ι) (lin : Offered.ActsLinearly A) (g) :
    Constituent.Acts (whole (ambient f lin)) g (extend ι (natural A g)) := by
  intro u x h
  change flatten u = x at h
  subst x
  exact liftAct_eval _ _

end

section
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat combine unit eye)
open SWP.Rank (mv zeros)
variable {E : Type} [Field E] {a b c d e n : Nat}
open SWP.Pairing (Ambient Space Same mix Elementary Available Copy)
open SWP.SimultaneousLinear (Embedding)
variable {R : Type} [Field R] {ι : R → E} {G : FinGroup n} {A : Ambient G R d e}

/-! ## Pairing.Prime scalars and elementary paired moves under field extension -/

theorem prime_map (f : Embedding ι) {t : R} (h : Pairing.Prime t) : Pairing.Prime (ι t) := by
  intro B sub
  apply h (fun x => B (ι x))
  refine ⟨f.zero.symm ▸ sub.zero,f.one.symm ▸ sub.one,?_,?_,?_,?_⟩
  · intro x y p q
    rw [f.add]
    exact sub.add p q
  · intro x y p q
    rw [f.mul]
    exact sub.mul p q
  · intro x p
    rw [f.neg]
    exact sub.neg p
  intro x p z
  rw [f.inv z]
  exact sub.inv p (f.ne z)

theorem prime_preimage (f : Embedding ι) {t : E} (h : Pairing.Prime t) :
    ∃ x, Pairing.Prime x ∧ ι x = t := by
  have P := Pairing.prime R
  apply h (fun t => ∃ x, Pairing.Prime x ∧ ι x = t)
  refine ⟨⟨0,P.zero,f.zero⟩,⟨1,P.one,f.one⟩,?_,?_,?_,?_⟩
  · rintro _ _ ⟨x,p,rfl⟩ ⟨y,q,rfl⟩
    exact ⟨_,P.add p q,f.add x y⟩
  · rintro _ _ ⟨x,p,rfl⟩ ⟨y,q,rfl⟩
    exact ⟨_,P.mul p q,f.mul x y⟩
  · rintro _ ⟨x,p,rfl⟩
    exact ⟨_,P.neg p,f.neg x⟩
  rintro _ ⟨x,p,rfl⟩ z
  have ne : x ≠ 0 := fun e => z ((congrArg ι e).trans f.zero)
  exact ⟨_,P.inv p ne,f.inv ne⟩

def castVec (ι : R → E) (x : Vec R d) : Vec E d := fun i => ι (x i)

def castSpace (ι : R → E) (u : Space R d e) : Space E d e :=
  ⟨castVec ι u.x,castVec ι u.y,castVec ι u.rest⟩

omit [Field E] [Field R] in
theorem cast_pair (x : Vec R d) (y : Vec R e) :
    castVec ι (pair x y) = pair (castVec ι x) (castVec ι y) := by
  apply parts
  · rw [front_pair]
    exact congrArg (castVec ι) (front_pair x y)
  rw [back_pair]
  exact congrArg (castVec ι) (back_pair x y)

omit [Field E] [Field R] in
theorem cast_flatten (u : Space R d e) :
    castVec ι (flatten u) = flatten (castSpace ι u) := by
  simp only [flatten,castSpace,cast_pair]

theorem cast_mv (f : Embedding ι) (M : Mat R d) (x : Vec R d) :
    castVec ι (mv M x) = mv (extend ι M) (castVec ι x) := by
  funext i
  unfold castVec mv Pairing.dot extend
  rw [f.sum]
  exact Pairing.total_congr (fun j => f.mul _ _)

theorem cast_move (f : Embedding ι) (i j : Fin d) (t : R) (x) :
    castVec ι (Pairing.move i j t x) = Pairing.move i j (ι t) (castVec ι x) := by
  funext l
  by_cases eq : l = i
  · rw [eq,castVec,Pairing.at_row,f.add,f.mul,Pairing.at_row]; rfl
  rw [castVec,Pairing.away eq,Pairing.away eq]; rfl

theorem cast_block (f : Embedding ι) (i j : Fin d) (t : R) (x : Space R d e) :
    castSpace ι (Pairing.block i j t x) = Pairing.block i j (ι t) (castSpace ι x) := by
  simp only [castSpace,Pairing.block,cast_move f,f.neg]

end

section
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat combine unit eye)
open SWP.Rank (mv zeros)
variable {E : Type} [Field E] {a b c d e n : Nat}
open SWP.Pairing (Ambient Space Same mix Elementary Available Copy)
open SWP.SimultaneousLinear (Embedding)
variable {R : Type} [Field R] {ι : R → E} {G : FinGroup n} {A : Ambient G R d e}
variable (f : Embedding ι) (lin : Offered.ActsLinearly A)

/-! ## The displayed paired copy is unchanged on extending scalars -/

include f in
theorem agree {F H : Vec E d → Vec E d} (p : Linear F) (q : Linear H)
    (h : ∀ v, F (castVec ι v) = H (castVec ι v)) (v) : F v = H v := by
  have same : matrix F = matrix H := by
    funext i j
    have e := h (unit j)
    have z : castVec ι (unit j) = unit j := funext (embedded_unit f j)
    rw [z] at e
    exact congrFun e i
  rw [← p.eval,← q.eval,same]

theorem elementary (i j : Fin d) (t : R) (g) :
    Elementary (ambient f lin) i j (ι t) g ↔ Elementary A i j t g := by
  let M := extend ι (natural A g)
  let B := Pairing.block (e:=e) i j (ι t)
  have cast (u : Space R d e) :
      castVec ι (flatten (A.act g u)) = mv M (castVec ι (flatten u)) := by
    rw [← natural_eval lin,cast_mv f]
  have block (u : Space R d e) :
      castVec ι (flatten (Pairing.block i j t u)) = inBasis B (castVec ι (flatten u)) := by
    rw [cast_flatten,cast_block f,inBasis,cast_flatten,unpack_flatten]
  constructor
  · intro h u
    apply same_of_flat
    have e := congrArg flatten (same_eq (h (castSpace ι u)))
    change flatten (liftAct ι A g _) = _ at e
    rw [liftAct_eval,← cast_flatten,← cast_block f,← cast_flatten] at e
    have eq := (cast u).trans e
    exact funext fun l => embedded_injective f _ _ (congrFun eq l)
  intro h u
  have eq (v : Vec R (d+d+e)) : mv M (castVec ι v) = inBasis B (castVec ι v) := by
    rw [← flatten_unpack v,← cast,← block,same_eq (h _)]
  have z := agree f (Linear.mv M) (inBasis_linear (Pairing.block_linear i j (ι t))) eq (flatten u)
  rw [inBasis,unpack_flatten] at z
  exact same_of_flat ((liftAct_eval _ _).trans z)

theorem available (p : Available A Pairing.Prime) : Available (ambient f lin) Pairing.Prime := by
  intro i j ne t h
  obtain ⟨s,q,rfl⟩ := prime_preimage f h
  obtain ⟨g,e⟩ := p i j ne s q
  exact ⟨g,(elementary f lin i j s g).mpr e⟩

theorem copy (g) : Copy (ambient f lin) Pairing.Prime g ↔ Copy A Pairing.Prime g := by
  constructor
  · intro h
    apply h _ (Pairing.subgroup A Pairing.Prime)
    intro i j t x ne ht e
    obtain ⟨s,q,rfl⟩ := prime_preimage f ht
    exact Pairing.generated A Pairing.Prime _ _ _ _ ne q ((elementary f lin i j s x).mp e)
  intro h
  apply h _ (Pairing.subgroup _ _)
  intro i j t x ne ht e
  exact Pairing.generated _ _ _ _ _ _ ne (prime_map f ht) ((elementary f lin i j t x).mpr e)

end

section
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat combine unit eye)
open SWP.Rank (mv zeros)
variable {E : Type} [Field E] {a b c d e n : Nat}
open SWP.Pairing (Ambient Space Same mix Elementary Available Copy)
open SWP.SimultaneousLinear (Embedding)
variable {R : Type} [Field R] {ι : R → E} {G : FinGroup n} {A : Ambient G R d e}
variable {l s : Nat} {L : FinGroup l} {ρ : Fin s → Fin l → Fin n} {S : Fin (b*a) → Fin l}
  {H : Ambient G R 64 e}
open SWP.ReadingInterval (Displays tuple Splitting)
open SWP.SimultaneousLinear (Coordinate Tables)

/-! ## Producing the coordinate data from a grid of lifted copies -/

theorem tuple_tables (lin : Offered.ActsLinearly H)
    (hom : ∀ k, KernelTests.Hom L G (ρ k)) (sep : ∀ x y, (∀ k, ρ k x = ρ k y) → x = y) :
    Tables L (tuple (natural H) ρ) := by
  have p := matrices lin
  constructor
  · intro k
    refine ⟨CosetWords.whole_subgroup _,?_,?_⟩
    · unfold tuple
      rw [(hom k).one]
      exact p.rep.one
    intro g h _ _
    unfold tuple
    rw [hom k]
    exact p.rep.mul trivial trivial
  intro x hx
  exact sep x _ (fun k => (p.faithful _ (hx k)).trans (hom k).one.symm)

variable [DecidableEq E]

theorem grid_coordinate (f : Embedding ι) (fld : SplittingField E) (lin : Offered.ActsLinearly H)
    (avail : Available H Pairing.Prime) (k : Fin s) (hom : KernelTests.Hom L G (ρ k))
    (showing : ∀ i : Fin b, Displays G (Copy H Pairing.Prime) (fun z => ρ k (S (Extract.pack i z)))) :
    ∃ C : Coordinate L S (tuple (natural H) ρ) ι, C.slot = k := by
  obtain ⟨Δ,det⟩ := fld.volume 64
  let P := fun p => ∃ i : Fin b, ∀ y, (∃ z, ρ k (S (Extract.pack i z)) = y) ↔
    Offered.Moved G (Copy H Pairing.Prime) p y
  let H' := ambient f lin
  have eq (g) : Pairing.Special H' Pairing.Prime Δ g ↔ Copy H Pairing.Prime g :=
    (Pairing.characterization (Pairing.prime E) det (available f lin avail) g).trans (copy f lin g)
  refine ⟨⟨k,n,G,ρ k,fun x y _ _ => hom x y,fun x y p => mat_injective lin _ _ p,
    e,H',available f lin avail,Δ,det,P,fun g _ => ambient_linear f lin g,?_,?_,
    whole H',fun x => natural_action f lin (ρ k x)⟩,rfl⟩
  · obtain ⟨u⟩ := Gain.pairs b a
    intro z
    rw [← u.recover z]
    rcases showing (u.left z) with zero|⟨p,hp⟩
    · exact .inl (zero _)
    obtain ⟨g,hg,ep⟩ := (hp _).mp ⟨u.right z,rfl⟩
    exact .inr ⟨p,⟨_,hp⟩,g,(eq g).mpr hg,ep.symm⟩
  rintro p ⟨i,hp⟩ g hg
  obtain ⟨z,hz⟩ := (hp _).mpr ⟨g,(eq g).mp hg,rfl⟩
  exact ⟨Extract.pack i z,hz⟩

/-- No simultaneous decomposition is assumed. The change of basis is
constructed for every grid, including the empty list of coordinates. -/
theorem splitting (f : Embedding ι) (fld : SplittingField E) (lin : Offered.ActsLinearly H)
    (avail : Available H Pairing.Prime) : Splitting G (Copy H Pairing.Prime) (natural H) ι := by
  intro s a b l A L ρ S gen hom sep _ showing
  exact adapted f fld gen (tuple_tables lin hom sep)
    (fun k => grid_coordinate f fld lin avail k (hom k) (showing k))

end

section
open SWP.Pairing (Mat Vec Volume)
variable {E : Type} [Field E] {d : Nat}

/-! ## Volume forms and eigenvalues from Mathlib

Use the original matrix entries and the explicit finite coordinates of
the project. All the field operations come from the given field. -/

def det (M : Mat E d) := (Matrix.of M).det

omit [Field E] in
private theorem as_update (M : Mat E d) (i x) :
    Matrix.of (Pairing.replace M i x) = (Matrix.of M).updateRow i x := by
  ext j k
  by_cases p : j = i
  · subst j
    simp [Pairing.replace]
  simp [Pairing.replace,Matrix.updateRow_apply,p]

theorem volume : Volume (det (E:=E) (d:=d)) := by
  constructor
  · intro M N h
    rw [show M = N from funext fun i => funext (h i)]
  · have e : Matrix.of (Pairing.eye E d) = (1 : Matrix (Fin d) (Fin d) E) := by
      ext i j
      simp [Matrix.one_apply,Pairing.eye,Pairing.unit,eq_comm]
    rw [det,e,Matrix.det_one]
  · intro M i j ne h
    exact Matrix.det_zero_of_row_eq (M:=Matrix.of M) ne (funext h)
  · intro M i x y
    simp only [det,as_update]
    exact Matrix.det_updateRow_add _ _ _ _
  intro M i s x
  simp only [det,as_update]
  exact Matrix.det_updateRow_smul _ _ _ _

def endomorphism (M : Mat E d) : Module.End E (Fin d → E) where
  toFun := Rank.mv M
  map_add' x y := by
    have h := Linear.mv M 1 x y
    unfold Pairing.combine at h
    simpa [Pi.add_def] using h
  map_smul' s x := by
    have h := Linear.mv M s x (Rank.zeros E d)
    rw [(Linear.mv _).zero] at h
    unfold Pairing.combine Rank.zeros at h
    simpa [Pi.smul_def] using h

theorem has_eigen [IsAlgClosed E] (pos : 0 < d) (M : Mat E d) : Restriction.HasEigen M := by
  let : Nonempty (Fin d) := ⟨⟨0,pos⟩⟩
  obtain ⟨c,h⟩ := Module.End.exists_eigenvalue (endomorphism M)
  obtain ⟨v,hv⟩ := h.exists_hasEigenvector
  exact ⟨c,v,fun i => congrFun hv.apply_eq_smul i,fun e => hv.2 (funext e)⟩

theorem field_data (E : Type) [Field E] [IsAlgClosed E] : SplittingField E :=
  ⟨fun _ => ⟨det,volume⟩,fun p => has_eigen p⟩

theorem closure_data (R : Type) [Field R] :
    SimultaneousLinear.Embedding (algebraMap R (AlgebraicClosure R)) ∧
      SplittingField (AlgebraicClosure R) :=
  ⟨⟨map_zero _,map_one _,map_add _,map_mul _⟩,field_data _⟩

end

end SWP.LinearSeries
