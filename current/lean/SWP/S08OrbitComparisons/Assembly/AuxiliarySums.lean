import SWP.S08OrbitComparisons.Assembly.OrbitPointSize

/-! # Descending an orbit action and its auxiliary tests to one assignment -/

namespace SWP.AuxSums
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step term Model)
open SWP.OrbitTests (Domain Auxiliary)
open SWP.Earlier (Orbit)
open SWP.Catalogue (Valid)

section
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi Image)
open SWP.Abelian (AddGroup MapHom SubgroupP FiniteAction conjPow powG sumList sumList_congr
  recordLen)
variable {a b d e f i j k l m n r u B K : Nat} {G : FinGroup n} {A : FinGroup m} {Q : FinGroup l}
  {ψ : Fin n → Fin m} {π : Fin n → Fin l} {ρ : Fin l → Fin m} {D : Fin n → Prop} {x y g : Fin n}
  {I J : List Nat} {steps : List Step} {o : Orbit G steps} {S : Fin 2 → Fin n}
  {lab : Nat → Model → Nat} {α : Type} {U : Abelian.AddGroup α}

theorem factor (p : Epi G Q π) (q : Epi G A ψ)
    (kernel : ∀ x, π x = Q.one → ψ x = A.one) :
    ∃ ρ, Epi Q A ρ ∧ ∀ x, ρ (π x) = ψ x := by
  have onto : Onto G Whole A ψ :=
    ⟨fun x y _ _ => q.map_mul x y,fun y => (Schedule.whole q).onto y trivial⟩
  obtain ⟨ρ,e,h⟩ := (Schedule.whole p).descend onto (fun x _ => kernel x)
  refine ⟨ρ,⟨fun x y => e.mul x y trivial trivial,?_⟩,fun x => h x trivial⟩
  intro z
  obtain ⟨y,_,ey⟩ := e.surj z
  exact ⟨y,ey⟩

theorem projected (h : Reduce.Separating G S k) (v : Valid lab o) :
    ∃ l, ∃ Q : FinGroup l, ∃ π, Epi G Q π ∧ ∃ ρ, Epi Q o.A ρ ∧
      (∀ x, ρ (π x) = o.ψ x) ∧ Nonempty (FiniteAction Q k) := by
  obtain ⟨l,Q,F,p,w,z⟩ := OrbitPoint.projected h o.node (OrbitPoint.positive v)
  obtain ⟨ρ,ep,e⟩ := factor w.onto o.node.action z
  exact ⟨l,Q,p,w.onto,ρ,ep,e,⟨Reduce.padded w.faithful (Nat.le_refl k)⟩⟩

theorem domain (p : Epi G Q π) (e : ∀ x, ρ (π x) = ψ x) (steps : List Step) (i y) :
    Domain A ρ steps i y ↔ Image π (Domain A ψ steps i) y := by
  constructor
  · obtain ⟨x,rfl⟩ := p.onto y
    unfold Domain
    rw [e]
    exact fun h => ⟨x,h,rfl⟩
  rintro ⟨x,h,rfl⟩
  unfold Domain
  rw [e]
  exact h

end

section
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi Image)
open SWP.Abelian (AddGroup MapHom SubgroupP FiniteAction conjPow powG sumList sumList_congr
  recordLen)
variable {a b d e f i j k l m n r u B K : Nat} {G : FinGroup n} {A : FinGroup m} {Q : FinGroup l}
  {ψ : Fin n → Fin m} {π : Fin n → Fin l} {ρ : Fin l → Fin m} {D : Fin n → Prop} {x y g : Fin n}
  {I J : List Nat} {steps : List Step} {o : Orbit G steps} {S : Fin 2 → Fin n}
  {lab : Nat → Model → Nat} {α : Type} {U : Abelian.AddGroup α}

/-! ## Abelian maps on an auxiliary domain descend along the detecting projection -/

theorem subgroupP (p : FiniteSubgroup G D) : SubgroupP G D := ⟨p.1,p.2.1,p.2.2⟩

theorem same (p : FiniteSubgroup G D) (ep : Epi G Q π) (φ : MapHom G D α U)
    (kill : ∀ x, D x → π x = Q.one → φ.map x = U.zero)
    (hx : D x) (hy : D y) (e : π x = π y) : φ.map x = φ.map y := by
  have h := kill _ (p.2.1 _ _ hx (p.2.2 _ hy)) (by rw [ep.map_mul,ep.inv,e,Q.mul_inv])
  rw [φ.map_mul _ _ hx (p.2.2 _ hy),Abelian.map_inv (subgroupP p) φ hy] at h
  exact (U.neg_unique h).trans (U.neg_neg _)

theorem aux_of_kernel (e : ∀ x, ρ (π x) = ψ x) (q : Epi Q A ρ)
    (steps : List Step) (i) (h : π x = Q.one) : Auxiliary A ψ steps i x := by
  unfold Auxiliary Domain
  rw [← e,h,q.one]
  exact ⟨(Schedule.term_normal _ _ _).group.1,
    (Schedule.derived_normal (Schedule.term_normal _ _ _).group).group.1⟩

theorem descend (p : Epi G Q π) (q : Epi Q A ρ) (w : Epi G A ψ)
    (e : ∀ x, ρ (π x) = ψ x) (φ : MapHom G (Domain A ψ steps i) α U)
    (kill : ∀ x, Auxiliary A ψ steps i x → φ.map x = U.zero) :
    ∃ χ : MapHom Q (Domain A ρ steps i) α U,
      ∀ x, Domain A ψ steps i x → χ.map (π x) = φ.map x := by
  let D := Domain A ψ steps i
  let K := Domain A ρ steps i
  have group := (OrbitTests.test_normal w steps i).2.2.1.group
  obtain ⟨r,h⟩ := CosetWords.finite_selection (fun z x => π x = z) p.onto
  have inside (z) (a : K z) : D (r z) := by
    unfold D Domain
    rw [← e,h]
    exact a
  let f := fun z => φ.map (r z)
  have law (x) (hx : D x) : f (π x) = φ.map x := by
    have a : K (π x) := (domain (A:=A) p e steps i _).mpr ⟨x,hx,rfl⟩
    exact same group p φ (fun _ _ b => kill _ (aux_of_kernel e q _ _ b))
      (inside _ a) hx (h _)
  refine ⟨⟨f,?_,?_⟩,law⟩
  · rw [← p.one,law G.one group.1,φ.map_one]
  intro x y hx hy
  have v := law _ (group.2.1 _ _ (inside x hx) (inside y hy))
  rw [p.map_mul,h,h,φ.map_mul _ _ (inside _ hx) (inside _ hy)] at v
  exact v

/-! ## Integer starting positions for the stride identity -/

theorem cancel_succ (u v : Nat) :
    Int.subNatNat (u+1) (v+1) = Int.subNatNat u v := by
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]

theorem next (z : Int) (i : Nat) : z + Int.ofNat (i+1) = z+1 + Int.ofNat i := by
  cases z with
  | ofNat d => exact congrArg Int.ofNat (show d+(i+1) = (d+1)+i by rw [Nat.succ_add];rfl)
  | negSucc d =>
    cases d with
    | zero =>
      change Int.subNatNat (i+1) (0+1) = Int.ofNat (0+i)
      rw [cancel_succ,Nat.zero_add]
      unfold Int.subNatNat
      rw [Nat.zero_sub,Nat.sub_zero]
    | succ d => exact cancel_succ i (d+1)

theorem move (z : Int) (i : Nat) : Interval.move z i = z + Int.ofNat i := by
  induction i generalizing z with
  | zero => exact (Int.add_zero _).symm
  | succ i ih => rw [next,← ih,Interval.move_one];rfl

theorem shift (G : FinGroup n) (g x) (z : Int) (i : Nat) :
    Interval.B G (z + Int.ofNat i) x g = conjPow G g i (Interval.B G z x g) := by
  rw [← move]
  induction i with
  | zero => exact (Abelian.conjPow_zero _ _ _).symm
  | succ i ih =>
    rw [Interval.move,Interval.B_next,Abelian.conjPow_succ,ih]
    rfl

theorem map_shift (p : Epi G Q π) (g x) (z : Int) (i) :
    π (Interval.B G (z + Int.ofNat i) x g) =
      conjPow Q (π g) i (π (Interval.B G z x g)) := by
  rw [shift]
  induction i with
  | zero => rw [Abelian.conjPow_zero,Abelian.conjPow_zero]
  | succ i ih =>
    rw [Abelian.conjPow_succ,Abelian.conjPow_succ]
    exact (p.conj _ _).trans (congrArg (conjugate Q (π g)) ih)

theorem stable (h : NormalIn G Whole D) (hx : D x) (g) (z : Int) :
    D (Interval.B G z x g) := h.stable _ trivial _ hx

end

section
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi Image)
open SWP.Abelian (AddGroup MapHom SubgroupP FiniteAction conjPow powG sumList sumList_congr
  recordLen)
variable {a b d e f i j k l m n r u B K : Nat} {G : FinGroup n} {A : FinGroup m} {Q : FinGroup l}
  {ψ : Fin n → Fin m} {π : Fin n → Fin l} {ρ : Fin l → Fin m} {D : Fin n → Prop} {x y g : Fin n}
  {I J : List Nat} {steps : List Step} {o : Orbit G steps} {S : Fin 2 → Fin n}
  {lab : Nat → Model → Nat} {α : Type} {U : Abelian.AddGroup α}

/-! ## One pair of indices for all auxiliary domains and all integer offsets -/

/-- The choices of I and J are independent of the assignments, the
orbit, the test level and its abelian target, and of all time parameters. -/
def Equal (k : Nat) (I J : List Nat) :=
  ∀ {n} {G : FinGroup n} {S} {steps : List Step} {o : Orbit G steps} {lab},
    Reduce.Separating G S k → Valid lab o →
    ∀ {i} {α : Type} {U : Abelian.AddGroup α} (φ : MapHom G (Domain o.A o.ψ steps i) α U),
      (∀ x, Auxiliary o.A o.ψ steps i x → φ.map x = U.zero) →
      ∀ (g x : Fin n), Domain o.A o.ψ steps i x → ∀ (e : Nat), 1 ≤ e → ∀ z : Int,
        sumList U I (fun j => φ.map (Interval.B G (z + Int.ofNat (2*e*j)) x g)) =
        sumList U J (fun j => φ.map (Interval.B G (z + Int.ofNat (2*e*j)) x g))

theorem equal_of_abelian (w : Abelian.AllEqual k I J) : Equal k I J := by
  intro n G S steps o lab h v i α U φ kill g x hx e pos z
  obtain ⟨l,Q,π,p,ρ,q,a,⟨F⟩⟩ := projected h v
  obtain ⟨χ,law⟩ := descend p q o.node.action a φ kill
  have H := (OrbitTests.test_normal o.node.action steps i).2.2.1
  have K := (OrbitTests.test_normal q steps i).2.2.1
  have start := (domain (A:=o.A) p a steps i _).mpr
    ⟨_,stable H hx g z,rfl⟩
  have eq := w F (subgroupP K.group) χ (powG Q (π g) (2*e))
    (Abelian.conjBy_powG_mem (K := Domain o.A ρ steps i) (x := π g) (fun _ => K.stable _ trivial _) _) _ start
  have value (j) : φ.map (Interval.B G (z + Int.ofNat (2*e*j)) x g) =
      Abelian.conjSeq χ (powG Q (π g) (2*e)) (π (Interval.B G z x g)) j := by
    rw [← law _ (stable H hx _ _), map_shift p]
    unfold Abelian.conjSeq conjPow
    rw [Abelian.powG_powG]
  exact (sumList_congr U I value).trans (eq.trans (sumList_congr U J value).symm)

open SWP.Abelian (maskList maskAnd ones)

structure Masks (k : Nat) (R T : List Bool) : Prop where
  first : ∃ R' T', R = true::R' ∧ T = false::T'
  length : R.length = T.length
  bound : R.length ≤ recordLen k
  same : ones R = ones T
  apart : ones (maskAnd R T) = 0
  sums : Equal k (maskList 0 R) (maskList 0 T)

theorem masks (big : 2 ≤ k) : ∃ R T, Masks k R T := by
  obtain ⟨R,T,w⟩ := Abelian.normalized_masks big
  exact ⟨R,T,w.first,w.length,w.bound,w.same,w.apart,equal_of_abelian w.sums⟩

end

section
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi Image)
open SWP.Abelian (AddGroup MapHom SubgroupP FiniteAction conjPow powG sumList sumList_congr
  recordLen)
variable {a b d e f i j k l m n r u B K : Nat} {G : FinGroup n} {A : FinGroup m} {Q : FinGroup l}
  {ψ : Fin n → Fin m} {π : Fin n → Fin l} {ρ : Fin l → Fin m} {D : Fin n → Prop} {x y g : Fin n}
  {I J : List Nat} {steps : List Step} {o : Orbit G steps} {S : Fin 2 → Fin n}
  {lab : Nat → Model → Nat} {α : Type} {U : Abelian.AddGroup α}
open SWP.Abelian (maskList maskAnd ones)
variable {R T : List Bool}

/-! ## The abelian auxiliary test with its exact kernel -/

/-- A finite presentation of the actual auxiliary test. The kernel
predicate is applied only on its normal domain. -/
structure Test (G : FinGroup n) (A : FinGroup m) (ψ : Fin n → Fin m)
    (steps : List Step) (i : Nat) (χ : MapHom G (Domain A ψ steps i) α U) : Prop where
  onto : ∀ z, ∃ x, Domain A ψ steps i x ∧ χ.map x = z
  exact : ∀ x, Domain A ψ steps i x → (χ.map x = U.zero ↔ Auxiliary A ψ steps i x)

theorem abelian (p : Epi G A ψ) (steps : List Step) (i : Nat) :
    ∃ r, ∃ U : Abelian.AddGroup (Fin r), ∃ χ : MapHom G (Domain A ψ steps i) (Fin r) U,
      Test G A ψ steps i χ := by
  have h := (Schedule.term_normal A steps i).group
  obtain ⟨r,T,f,b,ker⟩ := Reduce.factor h (Schedule.derived_normal h)
  have u : Hom A (term A steps i) T f := b.mul
  have swap (j l) : T.mul j l = T.mul l j := by
    obtain ⟨x,hx,rfl⟩ := b.surj j
    obtain ⟨y,hy,rfl⟩ := b.surj l
    have a := Schedule.derived_mem (G:=A) hx hy
    apply (SimpleQuotients.comm_one _ _ _).mp
    rw [← Schedule.comm_map h u hx hy]
    exact (ker _ (Schedule.derived_sub h _ a)).mpr a
  let U : Abelian.AddGroup (Fin r) := Abelian.AddGroup.ofTable T swap
  have mul (x y) (hx : Domain A ψ steps i x) (hy : Domain A ψ steps i y) :
      f (ψ (G.mul x y)) = T.mul (f (ψ x)) (f (ψ y)) := by
    rw [p.map_mul,b.mul _ _ hx hy]
  refine ⟨r,U,⟨fun x => f (ψ x),?_,mul⟩,?_,?_⟩
  · exact (congrArg f p.one).trans (u.one h)
  · intro z
    obtain ⟨y,hy,e⟩ := b.surj z
    obtain ⟨x,rfl⟩ := p.onto y
    exact ⟨x,hy,e⟩
  intro x hx
  exact ⟨fun e => ⟨hx,(ker _ hx).mp e⟩,fun a => (ker _ hx).mpr a.2⟩

variable {χ : MapHom G (Domain A ψ steps i) α U}

theorem Test.kill (h : Test G A ψ steps i χ) (x) (hx : Auxiliary A ψ steps i x) :
    χ.map x = U.zero := (h.exact x hx.1).mpr hx

theorem Test.ratio (h : Test G A ψ steps i χ) (ep : Epi G A ψ)
    (hx : Domain A ψ steps i x) (hy : Domain A ψ steps i y) :
    χ.map x = χ.map y ↔ Auxiliary A ψ steps i (G.mul x (G.inv y)) := by
  have a := (OrbitTests.test_normal ep steps i).2.2.1.group
  refine Iff.trans ?_ (h.exact _ (a.2.1 _ _ hx (a.2.2 _ hy)))
  rw [χ.map_mul _ _ hx (a.2.2 _ hy),
    Abelian.map_inv (subgroupP a) χ hy]
  exact ⟨fun e => by rw [e,U.add_neg],fun e => (U.neg_unique e).trans (U.neg_neg _)⟩

end

section
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi Image)
open SWP.Abelian (AddGroup MapHom SubgroupP FiniteAction conjPow powG sumList sumList_congr
  recordLen)
variable {a b d e f i j k l m n r u B K : Nat} {G : FinGroup n} {A : FinGroup m} {Q : FinGroup l}
  {ψ : Fin n → Fin m} {π : Fin n → Fin l} {ρ : Fin l → Fin m} {D : Fin n → Prop} {x y g : Fin n}
  {I J : List Nat} {steps : List Step} {o : Orbit G steps} {S : Fin 2 → Fin n}
  {lab : Nat → Model → Nat} {α : Type} {U : Abelian.AddGroup α}
open SWP.Abelian (maskList maskAnd ones)
variable {R T : List Bool}

/-! ## Ordered products of the occupied positions differ by the auxiliary kernel -/

/-- Ordered left changes at the positions of one mask. -/
def placed (G : FinGroup n) (g x) (z : Int) (e : Nat) (R : List Bool) :=
  Reduce.changes G (powG G g (2*e)) (Interval.B G z x g) 0 R

theorem placed_mem (h : NormalIn G Whole D) (hx : D x) (g z e R) :
    D (placed G g x z e R) :=
  Reduce.subgroup_changes h.group (fun _ => h.stable _ trivial _) (stable h hx g z) 0 R

theorem placed_map (h : NormalIn G Whole D) (φ : MapHom G D α U) (hx : D x) (g z e R) :
    φ.map (placed G g x z e R) =
      sumList U (maskList 0 R) (fun i => φ.map (Interval.B G (z + Int.ofNat (2*e*i)) x g)) := by
  unfold placed
  rw [Reduce.image_changes φ h.group (fun _ => h.stable _ trivial _) (stable h hx g z)]
  apply sumList_congr
  intro j
  rw [shift]
  unfold Abelian.conjSeq conjPow
  rw [Abelian.powG_powG]

theorem Masks.ratio (w : Masks k R T) (h : Reduce.Separating G S k)
    (v : Valid lab o) (hx : Domain o.A o.ψ steps i x) (g z) (pos : 1 ≤ e) :
    Auxiliary o.A o.ψ steps i
      (G.mul (placed G g x z e R) (G.inv (placed G g x z e T))) := by
  obtain ⟨_,_,φ,test⟩ := abelian o.node.action steps i
  have norm := (OrbitTests.test_normal o.node.action steps i).2.2.1
  apply (test.ratio o.node.action (placed_mem norm hx _ _ _ _) (placed_mem norm hx _ _ _ _)).mp
  rw [placed_map norm φ hx,placed_map norm φ hx]
  exact w.sums h v φ test.kill g x hx e pos z

end

section
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi Image)
open SWP.Abelian (AddGroup MapHom SubgroupP FiniteAction conjPow powG sumList sumList_congr
  recordLen)
variable {a b d e f i j k l m n r u B K : Nat} {G : FinGroup n} {A : FinGroup m} {Q : FinGroup l}
  {ψ : Fin n → Fin m} {π : Fin n → Fin l} {ρ : Fin l → Fin m} {D : Fin n → Prop} {x y g : Fin n}
  {I J : List Nat} {steps : List Step} {o : Orbit G steps} {S : Fin 2 → Fin n}
  {lab : Nat → Model → Nat} {α : Type} {U : Abelian.AddGroup α}
open SWP.Abelian (maskList maskAnd ones)
variable {R T : List Bool}

/-! ## Lemma 8.20 for the actual orbit auxiliary tests, including signed offsets -/

structure Pair (k : Nat) (I J : List Nat) : Prop where
  length : I.length = J.length
  left : I.Pairwise (· < ·)
  right : J.Pairwise (· < ·)
  noLeft : I.Nodup
  noRight : J.Nodup
  bound : ∀ i, i ∈ I ∨ i ∈ J → i < 4*k^7
  apart : ∀ i, i ∈ I → i ∈ J → False
  first : 0 ∈ I
  sums : Equal k I J

theorem Masks.pair (w : Masks k R T) : Pair k (maskList 0 R) (maskList 0 T) := by
  refine ⟨?_, Abelian.maskList_ordered R 0, Abelian.maskList_ordered T 0,
    Abelian.maskList_nodup R, Abelian.maskList_nodup T, ?_, ?_, ?_, w.sums⟩
  · rw [Abelian.maskList_length, Abelian.maskList_length, w.same]
  · have h := w.bound.trans (OrbitCollision.recordLen_le_four_pow_seven k)
    intro i hx
    rcases hx with a|a
    · exact (Abelian.maskList_bounds R 0 i a).2.trans_le (by simpa using h)
    · exact (Abelian.maskList_bounds T 0 i a).2.trans_le (by simpa [← w.length] using h)
  · exact fun _ hi hj => Abelian.maskList_disjoint w.apart 0 hi hj
  · obtain ⟨_,_,rfl,_⟩ := w.first
    exact List.Mem.head _

/-- A single pair of finite sets works before the group, orbit, auxiliary
test, reference, element, positive stride and integer offset are chosen. -/
theorem uniform (big : 2 ≤ k) : ∃ I J, Pair k I J := by
  obtain ⟨_,_,p⟩ := masks big
  exact ⟨_,_,p.pair⟩

end

end SWP.AuxSums
