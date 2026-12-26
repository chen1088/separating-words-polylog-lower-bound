import SWP.S08OrbitComparisons.Classical.CandidatesRows

/-! # Irreducibility from one projective conjugacy class and scalar kernel -/

namespace SWP.Candidates
open SWP.PositiveWalk
open SWP.Pairing (Mat Vec total_congr mul_total)
open SWP.Rank (mm mv)
open SWP.MatrixReader (Plan Same Inverse Instance Data)
open SWP.CosetReader (Wire Lookup)
variable {a b d e f h k l m n p q r t u v w : Nat} {R E : Type} [Field R] {A B D : Mat R r}
  {X Y : Fin a → Mat R r} {c z : R} {j i : Fin r} {P : ∀ j, Plan X j}

section
open SWP.Restriction (Rep IsScalar Irreducible Subspace)
open SWP.Powers (Span span_subgroup in_span)
variable {G : FinGroup n} {K : Fin n → Prop} {L : Fin n → Mat R r} {S : Fin a → Fin n}
  {T : FinGroup m} {π : Fin n → Fin m} {x : Fin m}

theorem spanning_class (grp : FiniteSubgroup G K) (hom : Section.Hom G K T π)
    (mem : ∀ i, K (S i)) (simple : Powers.Simple T) (ne : x ≠ T.one)
    (probes : ∀ g, ∃ i, π (S i) = conjugate T g x) :
    ∀ t, ∃ y, Span G S y ∧ π y = t := by
  have sub : ∀ y, Span G S y → K y := by
    rintro _ ⟨w,rfl⟩
    exact Powers.word_in grp mem w
  have f : Section.Hom G (Span G S) T π := fun y z a b => hom y z (sub _ a) (sub _ b)
  intro t
  obtain ⟨w,rfl⟩ := Powers.conjugates_generate simple ne t
  apply Powers.word_in (f.group (span_subgroup G S)) (S:=fun g => conjugate T g x)
  intro g
  obtain ⟨i,e⟩ := probes g
  exact ⟨_,in_span G S i,e⟩

theorem preserving (rep : Rep G K L) {V} (sub : Subspace V) :
    FiniteSubgroup G (fun y => K y ∧ ∀ v, V v → V (mv (L y) v)) := by
  let A := fun y => K y ∧ ∀ v, V v → V (mv (L y) v)
  have one : A G.one := ⟨rep.group.1,fun v h => sub.same (fun i => (rep.one v i).symm) h⟩
  have mul : ∀ x y, A x → A y → A (G.mul x y) := fun _ _ a b =>
    ⟨rep.group.2.1 _ _ a.1 b.1,fun v h => sub.same (fun i => (rep.mul a.1 b.1 v i).symm)
      (a.2 _ (b.2 v h))⟩
  refine ⟨one,mul,?_⟩
  intro y hy
  have pw (l) : A (Affine.gp G y l) := by
    induction l with
    | zero => exact one
    | succ l ih => exact mul _ _ ih hy
  obtain ⟨l,pos,e⟩ := Minimal.power_return G y
  cases l with
  | zero => exact (Nat.lt_irrefl 0 pos).elim
  | succ l =>
    have d : G.inv y = Affine.gp G y l := by
      apply Counting.cancel_right G (x:=y)
      exact (G.inv_mul y).trans e.symm
    rw [d]
    exact pw l

theorem probe_irreducible (rep : Rep G K L) (hom : Section.Hom G K T π)
    (mem : ∀ i, K (S i)) (simple : Powers.Simple T) (ne : x ≠ T.one)
    (probes : ∀ g, ∃ i, π (S i) = conjugate T g x)
    (scalar : ∀ y, K y → π y = T.one → IsScalar (L y))
    (abs : Irreducible L K) (agree : ∀ i, Same (L (S i)) (X i)) :
    Irreducible X CosetWords.Whole := by
  intro V mod live
  have st := preserving rep mod.toSubspace
  have letters (i) : K (S i) ∧ ∀ v, V v → V (mv (L (S i)) v) :=
    ⟨mem i,fun v hv => mod.same (MatrixReader.same_mv (agree i).symm v)
      (mod.stable (x:=i) trivial hv)⟩
  apply abs V _ live
  refine ⟨mod.toSubspace,?_⟩
  intro y hy v h
  obtain ⟨a,⟨w,rfl⟩,e⟩ := spanning_class rep.group hom mem simple ne probes (π y)
  obtain ⟨ha,act⟩ := Powers.word_in st letters w
  have hz := rep.group.2.1 _ _ (rep.group.2.2 _ ha) hy
  obtain ⟨c,sc⟩ := scalar _ hz (by
    rw [hom _ _ (rep.group.2.2 _ ha) hy,hom.inv rep.group ha,e,T.inv_mul])
  have vp := mod.same (fun j => (sc v j).symm) (mod.scale h c)
  have r := mod.same (fun j => (rep.mul ha hz v j).symm) (act _ vp)
  rwa [← G.mul_assoc,G.mul_inv,G.one_mul] at r

end

section
open SWP.Restriction (NZ Eig Commute)
open SWP.Rank (diff FixedBy mv_mm mv_congr mv_diff)
variable {v : Vec R r}

/-! ## Unipotent representatives over an arbitrary field -/

/-- A power of the difference from the identity kills this vector. -/
def Dies (A : Mat R r) : Nat → Vec R r → Prop
  | 0, v => ∀ i, v i = 0
  | d+1, v => Dies A d (mv (diff A) v)

def Unipotent (A : Mat R r) := ∃ d, ∀ v, Dies A d v

theorem commuting_diff (A : Mat R r) : Restriction.Commute A (diff A) := by
  intro v i
  have e : ∀ j, mv (diff A) v j = Rank.sub (mv A v) v j := mv_diff A v
  rw [mv_congr A e, Rank.mv_sub, mv_diff]

variable [DecidableEq R]

theorem last_nonzero {D : Vec R r → Prop} (close : ∀ w, D w → D (mv (diff A) w))
    (live : NZ v) (mem : D v) (nil : Dies A d v) :
    ∃ w, NZ w ∧ D w ∧ FixedBy A w := by
  induction d generalizing v with
  | zero => exact (live nil).elim
  | succ d ih =>
    rcases Counting.casesOf (fun i => mv (diff A) v i ≠ 0) with ⟨i,hi⟩|all
    · exact ih (fun h => hi (h i)) (close v mem) nil
    refine ⟨v,live,mem,(Rank.fixed_kernel _ _).mpr ?_⟩
    intro i
    exact Decidable.byContradiction (all i)

theorem fixed_vector (a : Unipotent A) (base : Fin r) : ∃ v, NZ v ∧ FixedBy A v := by
  obtain ⟨d,h⟩ := a
  have ne : NZ (Pairing.unit (R:=R) base) :=
    fun z => zero_ne_one ((z base).symm.trans (Pairing.unit_eq base))
  obtain ⟨v,hv,_,e⟩ := last_nonzero (D:=fun _ => True) (fun _ _ => trivial) ne trivial (h _)
  exact ⟨v,hv,e⟩

theorem eigen_one (a : Unipotent A) (ne : NZ v) (h : Eig A c v) : c = 1 := by
  obtain ⟨d,k⟩ := a
  obtain ⟨w,hw,he,hf⟩ := last_nonzero (D:=Eig A c)
    (fun _ => Restriction.eig_stable (commuting_diff A)) ne h (k v)
  rcases Counting.casesOf (fun i => w i ≠ 0) with ⟨i,hi⟩|all
  · apply mul_left_cancel₀ hi
    rw [mul_comm,← he i,hf i,mul_one]
  exact (hw (fun i => Decidable.byContradiction (all i))).elim

end

section
open SWP.Restriction (NZ Eig Commute)
open SWP.Rank (diff FixedBy mv_mm mv_congr mv_diff)
variable {v : Vec R r}
variable {g b : Mat R r}

/-! ## Projectively specified unipotent probes lift exactly -/

theorem cancel_vector (inv : Inverse g b) (v : Vec R r) (i) : mv b (mv g v) i = v i :=
  (mv_mm _ _ _ i).symm.trans ((MatrixReader.same_mv inv.left v i).trans (Rank.mv_eye _ _))

theorem conjugate_fix (inv : Inverse g b) (live : NZ v) (fix : FixedBy A v) :
    NZ (mv g v) ∧ FixedBy (mm (mm g A) b) (mv g v) := by
  constructor
  · intro e
    apply live
    intro i
    exact (cancel_vector inv v i).symm.trans ((mv_congr b e i).trans (Rank.mv_zeros _ _))
  intro i
  rw [mv_mm,mv_congr _ (cancel_vector inv v),mv_mm,mv_congr _ fix]

theorem scaled_eigen (rel : Same B (scale c A)) (fix : FixedBy A v) : Eig B c v := by
  intro i
  rw [MatrixReader.same_mv rel,← fix i]
  apply Eq.trans _ (mul_total _ (fun j => A i j * v j))
  exact total_congr (fun _ => mul_assoc _ _ _)

def Projective (g b : Mat R r) (X Y : Fin a → Mat R r) :=
  ∀ i, ∃ c, Same (Y i) (scale c (mm (mm g (X i)) b))

variable [DecidableEq R]

theorem unique_lift (base : Fin r) (inv : Inverse g b)
    (a : Unipotent A) (d : Unipotent B) (rel : Same B (scale c (mm (mm g A) b))) :
    c = 1 := by
  obtain ⟨v,live,fix⟩ := fixed_vector a base
  obtain ⟨nz,f⟩ := conjugate_fix inv live fix
  exact eigen_one d nz (scaled_eigen rel f)

theorem lift_data (base : Fin r) (inv : Inverse g b)
    (src : ∀ i, Unipotent (X i)) (dst : ∀ i, Unipotent (Y i))
    (rel : Projective g b X Y) : Data g b X Y := by
  intro i
  obtain ⟨c,h⟩ := rel i
  rw [unique_lift base inv (src i) (dst i) h] at h
  exact h.trans (fun _ _ => one_mul _)

end

section
variable {Ω ι Ψ α : Type} {I : Ω → ι → Bool} {W : Ω → Fin a → Mat R r} {J : Tests R r}
  {base : Fin r}

/-! ## Only the entries of the conjugated probes are available as input -/

theorem restrict {D : Ω → Prop} (p : Wire I d D) (f : Ψ → Ω) :
    Wire (fun x => I (f x)) d (fun x => D (f x)) := by
  obtain ⟨v,b,e⟩ := p
  exact ⟨v,b,fun x => e (f x)⟩

theorem restrict_table {H : Ω → α} (p : Lookup I d H) (f : Ψ → Ω) :
    Lookup (fun x => I (f x)) d (fun x => H (f x)) :=
  fun D h => restrict (p D h) f

variable [DecidableEq R]

theorem Circuit.restrict (p : Circuit I P base J W d) (f : Ψ → Ω) :
    Circuit (fun x => I (f x)) P base J (fun x => W (f x)) d :=
  ⟨fun c => Candidates.restrict (p.test c) f,fun c i j => restrict_table (p.matrix c i j) f,
    fun c i j => restrict_table (p.inverse c i j) f⟩

set_option genInjectivity false in
structure Observation (X : Fin a → Mat R r) where
  g : Mat R r
  back : Mat R r
  Y : Fin a → Mat R r
  inverse : Inverse g back
  lifts : ∀ i, Unipotent (Y i)
  rel : Projective g back X Y

def Observation.bits (bits : R → Fin k → Bool)
    (o : Observation X) (j : Fin a × Fin r × Fin r × Fin k) :=
  bits (o.Y j.1 j.2.1 j.2.2.1) j.2.2.2

def Observation.input (base : Fin r) (src : ∀ i, Unipotent (X i))
    (o : Observation X) : Instance X :=
  ⟨o.g,o.back,o.Y,o.inverse,lift_data base o.inverse src o.lifts o.rel⟩

end

section
open SWP.Restriction (Rep IsScalar Irreducible Commute HasEigen)
variable [DecidableEq R] [Field E] [DecidableEq E] {φ : R → E} {G : FinGroup n} {K : Fin n → Prop}
  {L : Fin n → Mat E r} {S : Fin a → Fin n} {T : FinGroup m} {π : Fin n → Fin m} {x : Fin m}

/-! ## Lemma 8.29, candidates for the matrix lift -/

/-- The structural inputs are a simple projective image, a scalar kernel,
the matrix-units irreducibility of the ambient group, unipotent lifts
of the probes containing one full nontrivial conjugacy class, and a
splitting field. The candidate list uses the original coefficient field.
The same plans work for every choice of basis tests. -/
theorem matrix_candidates {label : R → Fin q} (alpha : SimultaneousLinear.Alphabet R q label)
    (onto : ∀ i, ∃ z, label z = i) (width : q ≤ 2^k) (base : Fin r) (fit : r ≤ 2^u)
    (ext : SimultaneousLinear.Embedding φ)
    (rep : Rep G K L) (hom : Section.Hom G K T π)
    (mem : ∀ i, K (S i)) (simple : Powers.Simple T) (ne : x ≠ T.one)
    (probes : ∀ g, ∃ i, π (S i) = conjugate T g x)
    (scalar : ∀ y, K y → π y = T.one → IsScalar (L y))
    (abs : Irreducible L K) (agree : ∀ i, Same (L (S i)) (MatrixReader.cast φ (X i)))
    (ev : ∀ B, (∀ i, Restriction.Commute B (MatrixReader.cast φ (X i))) → HasEigen B)
    (src : ∀ i, Unipotent (X i)) :
    ∃ bits : R → Fin k → Bool, CosetReader.Separates bits ∧
    ∃ P : ∀ j, Plan X j, ∀ J,
      Circuit (Observation.bits (X:=X) bits) P base J (fun o => o.Y) (depth 0 k u) ∧
      ∀ o, Exact P base J (Observation.input base src o) := by
  have irr := probe_irreducible rep hom mem simple ne probes scalar abs agree
  obtain ⟨bits,sep,P,h⟩ := recover alpha onto width base fit ext irr ev
  refine ⟨bits,sep,P,fun J => ⟨?_,fun o => (h J).2 (Observation.input base src o)⟩⟩
  exact (h J).1.restrict (Observation.input base src)

end

end SWP.Candidates
