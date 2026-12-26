import SWP.S06FactorActions.Reduction.RootBoundedAlphabet
import SWP.S07OrbitRouting.Relations.RootPositionSupply
import SWP.S08OrbitComparisons.Root.TerminalCanonical

/-! # Covering the small-order models on the current list of generators

Two empty words allow the enlargement lemma to apply even at a level
with no active quotient. One enlargement works for all onto maps.
-/

namespace SWP.RootLevel

section
open SWP.PositiveWalk SWP.Counting
open SWP.LevelNames (Short Inside reading)
open SWP.RootPairs (Family ListAt)
open SWP.CosetWords (SignedGenerates lift lift_length lift_eval)
variable {n b K h L Q a c m : Nat} {G : FinGroup n} {S : Fin b → Fin n} {H : Fin n → Prop}
  {A : Family G K} {T : FinGroup m} {π : Fin n → Fin m} {ord : Fin c → Nat}
  {M : ∀ i, FinGroup (ord i)}

def pad (Y : Fin a → SignedWord b) (i : Fin (a+2)) : SignedWord b :=
  if p : i.val < a then Y ⟨i.val,p⟩ else []

theorem pad_short {Y : Fin a → SignedWord b} (sub : FiniteSubgroup G H)
    (mem : ∀ i, Short G S H L (Y i)) (j) : Short G S H L (pad Y j) := by
  unfold pad
  split
  · exact mem _
  exact ⟨sub.1,Nat.zero_le _⟩

theorem pad_generates {Y : Fin a → SignedWord b}
    (gen : SignedGenerates T (reading G S π Y)) :
    SignedGenerates T (reading G S π (pad Y)) := by
  intro x
  obtain ⟨w,rfl⟩ := gen x
  apply Powers.word_in (Powers.span_subgroup T (reading G S π (pad Y))) _ w
  intro j
  let i : Fin (a+2) := ⟨j.val,by omega⟩
  have eq : reading G S π (pad Y) i = reading G S π Y j := by
    simp [reading,pad,i,j.isLt]
  rw [← eq]
  exact Powers.in_span _ _ _

theorem orderSamples [DecidablePred H] (y : ListAt A S H h L) (sub : FiniteSubgroup G H)
    (big : 2 ≤ Q) (count : y.a ≤ Q) (src : Readout.Models M Q)
    (simple : ∀ j, SimpleQuotients.NonabelianSimple (M j)) :
    ∃ a, ∃ Z : Fin a → SignedWord b, a ≤ Q^8 ∧ (∀ i, Short G S H (Q^14*L) (Z i)) ∧
      ∀ j π, Onto G H (M j) π → Readout.Covers (reading G S π Z) := by
  have le : y.a+2 ≤ Q^2 := Enlarge.sum_bound (r:=1) big
    (by rw [Nat.pow_one]; exact count) (by rw [Nat.pow_one]; exact big)
  obtain ⟨ws,_,few,small,all⟩ := Enlarge.enlarge M big src.few src.size (a:=y.a+2)
    (by omega) (Nat.le_refl _) le
  let W := pad y.Y
  let Z := fun i => lift W (positiveToSigned (ws.get i))
  have bound : ∀ i, Short G S H L (W i) := pad_short sub y.words
  refine ⟨_,Z,few,?_,?_⟩
  · intro i
    constructor
    · unfold Inside Z
      rw [lift_eval]
      exact Powers.word_in sub (fun j => (bound j).1) _
    have len := lift_length W (fun j => (bound j).2) (positiveToSigned (ws.get i))
    rw [positiveToSigned_length] at len
    exact Nat.le_trans len (Nat.mul_le_mul_right _ (small _ (List.get_mem ws i)).2)
  intro j π onto x
  have gen := pad_generates (y.generates sub (simple j) onto)
  obtain ⟨w,mem,hit⟩ := all j _ (M j) id ⟨fun _ _ => rfl,fun z => ⟨z,rfl⟩⟩
    (fun _ _ e => e) _ gen x
  obtain ⟨i,rfl⟩ := List.get_of_mem mem
  refine ⟨i,?_⟩
  exact (LevelNames.project sub onto.mul (fun j => (bound j).1) _).2.trans
    ((evalPositive_asSigned _ _ _).trans hit)

end

section
open SWP.PositiveWalk
open SWP.Naming
open SWP.LevelNames (OrderSupply NaturalSupply)
open SWP.DyadicCalendar (ceilLog)
variable {Q a r c : Nat} {ord : Fin c → Nat} {M : ∀ i, FinGroup (ord i)}

/-! ## Keep the bounded reader used to choose each name

We need the same circuit for edge tables and names. We record its depth
at the least binary ceiling, before choosing a quotient or a constant.
-/

def orderBits (Q r : Nat) := ceilLog Q + ceilLog Q*r
def orderDepth (Q r : Nat) := 9 * orderBits Q r + 17
def naturalDepth (Q r : Nat) := 93 * (ceilLog Q*r) + 48

theorem ceilingDepth (big : 2 ≤ Q) : Depth Q 4 (ceilLog Q) := by
  obtain ⟨k,le,d⟩ := ceiling big
  exact ⟨⟨Nat.le_trans (Nat.pow_le_pow_right (by decide) (DyadicCalendar.ceilLog_le.mpr le))
    d.bound.le⟩⟩

theorem orderReader (src : Readout.Models M Q) (simple : ∀ i, SimpleQuotients.NonabelianSimple (M i))
    (big : 2 ≤ Q) (list : a ≤ Q^r) :
    ∃ C : Readout.Circuit a c Q, C.Small (orderDepth Q r) ∧ C.Reads M ∧ C.Canonical M ∧
      OrderSupply a r C M := by
  have bits := (DyadicCalendar.ceilLog_spec Q).1
  have size := Nat.le_trans list (Nat.pow_le_pow_left bits r)
  rw [← Nat.pow_mul] at size
  have fit : a ≤ 2^(orderBits Q r) := Nat.le_trans size
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have pow : Q ≤ 2^(orderBits Q r) := Nat.le_trans bits
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  obtain ⟨P⟩ := src.plan a
  obtain ⟨C,small,correct⟩ := P.circuit src pow fit
  rw [Readout.depth_eq] at small
  refine ⟨C,small,?_,fun _ _ _ _ _ _ _ _ _ _ _ left right iso =>
    left.canonical right iso.1.map_mul iso.2,?_⟩
  · intro n G Y model cover
    obtain ⟨o,hit⟩ := P.winner src pow fit model cover
    obtain ⟨π,h,_⟩ := correct.labels src cover hit
    exact ⟨_,π,h⟩
  intro l D letters t h B pos test z
  obtain ⟨w,len,ok⟩ := order_word correct src pow fit big list simple letters test z
  exact ⟨w,Nat.le_trans len (order_bound big pos (ceilingDepth big) src.few list h),ok⟩

theorem naturalReader (big : 9 ≤ Q) (list : a ≤ Q^r) :
    ∃ C : Points.Circuit a Q, C.Small (naturalDepth Q r) ∧ C.Reads ∧ C.Canonical ∧
      NaturalSupply a r C := by
  have two := Nat.le_trans (show 2 ≤ 9 by decide) big
  have bits := (DyadicCalendar.ceilLog_spec Q).1
  obtain ⟨C,small,reads,canon⟩ := Points.polynomial_list list bits
  refine ⟨C,small,reads,canon,?_⟩
  intro l D letters t h B pos test z even
  obtain ⟨w,len,ok⟩ := natural_word small bits (Nat.le_trans (by decide) big) list letters test even
  exact ⟨w,Nat.le_trans len (natural_bound two pos (ceilingDepth two) r h),ok⟩

end

section
open SWP.PositiveWalk SWP.Counting
open SWP.LevelNames (Short Inside reading)
open SWP.RootTerminal (Tests onto_iso covered_iso)
open SWP.Readout (Iso)
open SWP.Support (Action)
open SWP.Pure (Alternating)
variable {n b Q a c m d l : Nat} {G : FinGroup n} {S : Fin b → Fin n} {H : Fin n → Prop}
  {T : FinGroup m} {π : Fin n → Fin m} {Z : Fin a → SignedWord b} {ord : Fin c → Nat}
  {M : ∀ i, FinGroup (ord i)} {F : FinGroup l} {A : Action T d} {B : Action F d}

/-! ## Normalizing a covered simple quotient
An isomorphism changes its labels while leaving the kernel unchanged.
In the natural case this isomorphism realizes the point numbering of
the reader inside the already chosen model action.
-/

theorem kernel {f : Fin m → Fin l} (iso : Iso T F f) (x : Fin m) :
    f x = F.one ↔ x = T.one :=
  ⟨fun e => iso.2 _ _ (e.trans iso.1.one.symm),fun e => (congrArg f e).trans iso.1.one⟩

theorem normalize_order {C : Readout.Circuit a c Q} (reads : C.Reads M)
    (canonical : C.Canonical M) {k : Fin c} {π : Fin n → Fin (ord k)}
    (onto : Onto G H (M k) π) (cover : Readout.Covers (reading G S π Z)) :
    ∃ j f, Iso (M k) (M j) f ∧ Tests (G:=G) (S:=S) C M Z H j (fun z => f (π z)) := by
  let Y := reading G S π Z
  obtain ⟨j,f,h⟩ := reads _ (M k) Y (Gate.itself M k) cover
  let V := fun i => f (Y i)
  have cv : Readout.Covers V := covered_iso cover h.1
  obtain ⟨l,g,u⟩ := reads _ (M j) V (Gate.itself M j) cv
  have e := canonical _ _ _ _ _ _ _ _ _ _ _ h u h.1 (fun _ => rfl)
  cases e.1
  have id' : g = id := by
    funext z
    obtain ⟨x,rfl⟩ := h.1.1.onto z
    exact Fin.ext (e.2 x).symm
  rw [id'] at u
  exact ⟨j,f,h.1,onto_iso onto h.1,cv,u⟩

theorem identify (a : Alternating A) (b : Alternating B) :
    ∃ f, Iso T F f ∧ ∀ x i, B.act (f x) i = A.act x i := by
  obtain ⟨f,e⟩ := CosetWords.finite_selection (fun x y => ∀ i, B.act y i = A.act x i)
    (fun x => b.full _ (a.even x))
  refine ⟨f,⟨⟨?_,?_⟩,?_⟩,e⟩
  · intro x y
    apply b.faithful
    intro i
    rw [e,B.mul,A.mul,e,e]
  · intro y
    obtain ⟨x,p⟩ := a.full _ (b.even y)
    exact ⟨x,b.faithful _ _ (fun i => (e x i).trans (p i))⟩
  intro x y p
  exact a.faithful _ _ (fun i => by rw [← e,p,e])

theorem transport {C : Points.Circuit a Q} {Y : Fin a → Fin m} {f : Fin m → Fin l}
    (labels : C.Labels Y A) (cover : Error.Covers A Y)
    (alt : Alternating B) (iso : Iso T F f) (act : ∀ x i, B.act (f x) i = A.act x i) :
    Error.Covers B (fun i => f (Y i)) ∧ C.Labels (fun i => f (Y i)) B := by
  refine ⟨?_,alt,labels.2.1,?_⟩
  · intro t
    obtain ⟨i,u⟩ := cover t
    exact ⟨i,fun j => (act _ _).trans (u j)⟩
  intro y
  obtain ⟨x,rfl⟩ := iso.1.onto y
  have eq := Points.holds (Y:=Y) (V:=fun i => f (Y i)) iso.1.map_mul iso.2 (fun _ => rfl) x
  refine ⟨fun i => (eq _).symm.trans ((labels.2.2 x).1 i),fun i j => ?_⟩
  rw [← eq, (labels.2.2 x).2]
  simp only [Points.Entry,act]

theorem normalize_natural {C : Points.Circuit a Q} (reads : C.Reads)
    (low : 9 ≤ d) (le : d ≤ Q) (src : Alternating A) (target : Alternating B)
    (onto : Onto G H T π) (cover : Error.Covers A (reading G S π Z)) :
    ∃ f, Iso T F f ∧ Onto G H F (fun z => f (π z)) ∧
      Error.Covers B (reading G S (fun z => f (π z)) Z) ∧
      C.Labels (reading G S (fun z => f (π z)) Z) B := by
  obtain ⟨N,labels⟩ := reads _ _ _ _ _ low le src cover
  obtain ⟨f,iso,act⟩ := identify labels.1 target
  exact ⟨f,iso,onto_iso onto iso,transport (Y:=reading G S π Z) (f:=f) labels (Naming.renamed cover N) target iso act⟩

end

section
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.SimpleQuotients (Epi NonabelianSimple)
open SWP.CosetWords (Whole whole_subgroup)
open SWP.OrbitPull (Attached Node)
open SWP.Schedule (Model)
variable {n b m l r t : Nat} {G : FinGroup n} {H : Fin n → Prop} {T : FinGroup m} {V : FinGroup l}
  {π : Fin b → Fin n → Fin m} {A : FinGroup r} {ψ : Fin n → Fin r} {P : FinGroup t}
  {θ : Fin n → Fin t} {D : Model} {p : Fin n → Fin D.size}

/-! ## Locating a quotient in a catalogue orbit

A catalogue attachment identifies the action kernel. The numbered
coordinates of that orbit may have been chosen independently. Simplicity
forces the given quotient to agree, up to isomorphism, with one of them.
-/

theorem locate [DecidablePred H] (coord : OrbitAction.Coordinates G H T π)
    (ep : Onto G H D.group p)
    (kill : ∀ x, H x → (∀ i, π i x = T.one) → p x = D.group.one) :
    ∃ i, ∀ x, H x → (p x = D.group.one ↔ π i x = T.one) := by
  obtain ⟨B,a,c,w,hom⟩ := subgroup coord.normal.group
  have restrict {s : Nat} {U : FinGroup s} {f : Fin n → Fin s}
      (u : Onto G H U f) : Epi B U (fun x => f (a x)) := by
    refine ⟨fun x y => ?_,fun z => ?_⟩
    · rw [hom,u.mul _ _ (w.valid x) (w.valid y)]
    obtain ⟨x,hx,rfl⟩ := u.surj z
    exact ⟨c x,congrArg f (w.decode x hx)⟩
  have e := restrict ep
  have q i := restrict (coord.onto i)
  apply Classical.byContradiction
  intro no
  have dist (i) : ¬∀ x, p (a x) = D.group.one ↔ π i (a x) = T.one := by
    intro same
    apply no
    refine ⟨i,fun x hx => ?_⟩
    rw [← w.decode x hx]
    exact same _
  have all := e.intersection_onto D.simple (fun i => (q i).ker)
    (fun i => SimpleQuotients.other_kernel_onto e (q i) D.simple coord.simple (dist i))
  obtain ⟨z,ne⟩ := Catalogue.live D.simple
  obtain ⟨x,hx,rfl⟩ := all z
  exact ne (kill _ (w.valid x) hx)

theorem factor [DecidablePred H] (coord : OrbitAction.Coordinates G H T π)
    (ep : Onto G H D.group p)
    (kill : ∀ x, H x → (∀ i, π i x = T.one) → p x = D.group.one) :
    ∃ i f, Readout.Iso T D.group f ∧ ∀ x, H x → f (π i x) = p x := by
  obtain ⟨i,same⟩ := locate coord ep kill
  have h := coord.onto i
  have mp : Schedule.Maps G H T Whole (π i) :=
    ⟨coord.normal.group,whole_subgroup _,h.mul,fun _ _ => trivial,fun z _ => h.surj z⟩
  obtain ⟨f,q,law⟩ := mp.descend ep (fun x hx => (same x hx).mpr)
  have epi : Epi T D.group f := by
    refine ⟨fun x y => q.mul _ _ trivial trivial,fun z => ?_⟩
    obtain ⟨y,_,e⟩ := q.surj z
    exact ⟨y,e⟩
  refine ⟨i,f,⟨epi,?_⟩,law⟩
  intro x y eq
  apply (SimpleQuotients.ratio_one _ _ _).mp
  apply OrbitBudget.kernel_trivial coord.simple.2 (Catalogue.live D.simple) epi
  rw [epi.map_mul,epi.inv,eq,D.group.mul_inv]

theorem attached [DecidablePred H] (o : Node G H A ψ P θ)
    (ep : Onto G H D.group p) (h : Attached G H D.group p A ψ) :
    ∃ i f, Readout.Iso o.T D.group f ∧ ∀ x, H x → f (o.π i x) = p x := by
  apply factor o.coord ep
  intro x hx hv
  apply Catalogue.kills h hx
  apply (o.kernel x).mpr
  intro i y hy
  have hom : Hom G H o.T (o.π i) := (o.coord.onto i).mul
  rw [hom.conj o.coord.normal.group hx hy,hv,conjugate_one]

end

section
open SWP.PositiveWalk SWP.Counting
open SWP.Gate (Bound)
open SWP.RootPairs (Family ListAt)
open SWP.LevelNames (Short Inside reading)
open SWP.AltInvert (Dictionary Small val)
open SWP.Schedule (Step term term_normal)
open SWP.Earlier (Orbit)
variable {n b a c K Q h L r i m : Nat} {G : FinGroup n} {S : Fin b → Fin n} {H : Fin n → Prop}
  {A : Family G K} {T : FinGroup m} {π : Fin n → Fin m} {steps : List Step} {W : Dictionary b a}

/-! ## Cover every live alternating coordinate with three-cycles

The raw dictionary contributes single letters. A nontrivial generator
exists in each simple projection of the joint list. The triple plan can
therefore be fixed before choosing that projection.
-/

theorem size (big : 2 ≤ Q) (left : a ≤ Q) (right : c ≤ Q) :
    Triples.size a c ≤ Q^72 := by
  have two : Bound Q 1 2 := .num big (by decide)
  have one : Bound Q 0 1 := .num big (by decide)
  have s : Bound Q 1 a := ⟨by rw [Nat.pow_one]; exact left⟩
  have t : Bound Q 1 c := ⟨by rw [Nat.pow_one]; exact right⟩
  have stride := (two.prod s).plus one big
  have count := (stride.exp 5).prod t
  exact (((two.prod count).plus one big).exp 4).le

theorem live [DecidablePred H] (y : ListAt A S H h L) (sub : FiniteSubgroup G H)
    (simple : SimpleQuotients.NonabelianSimple T) (ep : Onto G H T π) :
    ∃ j, π (evalWord G S (y.Y j)) ≠ T.one := by
  apply Classical.byContradiction
  intro no
  have all (j) : reading G S π y.Y j = T.one :=
    Classical.byContradiction (fun ne => no ⟨j,ne⟩)
  obtain ⟨z,ne⟩ := Catalogue.live simple
  obtain ⟨w,rfl⟩ := y.generates sub simple ep z
  exact ne (Powers.trivial_row all w)

def triples (y : ListAt A S H h L) (W : Dictionary b a) (p : Triples.Plan a y.a) :=
  p.substitute (fun j => positiveToSigned (W j)) y.Y

theorem triples_eval (y : ListAt A S H h L) (W : Dictionary b a) (p : Triples.Plan a y.a) (j) :
    evalWord G S (triples y W p j) =
      p.enlarge G (val G S W) (fun i => evalWord G S (y.Y i)) j := by
  unfold triples
  rw [p.evaluate]
  simp only [evalPositive_asSigned]
  rfl

theorem triples_short (y : ListAt A S (term G steps i) h L)
    (small : Small W 1) (big : 2 ≤ Q) (pos : 1 ≤ L)
    (p : Triples.Plan a y.a) (j) :
    Short G S (term G steps i) (Q^6*L) (triples y W p j) := by
  constructor
  · unfold Inside
    rw [triples_eval]
    have t := term_normal G steps i
    have norm := SimpleQuotients.normal_of_closed _ _ t.group (fun g => t.stable g trivial)
    exact p.stays norm (fun k => (y.words k).1) _ _
  have sm (k) : (positiveToSigned (W k)).length ≤ 1 := by
    rw [positiveToSigned_length]
    exact small k
  apply Nat.le_trans (p.charge sm (fun k => (y.words k).2) j)
  exact Nat.le_trans (by omega : 4*(5*1+L+5*1) ≤ 2^6*L)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left big _))

theorem cycleCover (o : Orbit G steps) (y : ListAt A S (term G steps o.level) h L)
    (raw : Successive.Raw W S o.node o.degree) (p : Triples.Plan a y.a) :
    ∃ B : Support.Action o.node.T o.degree, Pure.Alternating B ∧
      ∀ j, Error.Covers B (reading G S (o.node.π j) (triples y W p)) := by
  obtain ⟨low,_,_,B,Y,alt,list,acts⟩ := raw
  have ok := p.every o.node.coord o.node.law acts list alt (by omega)
    (E:=fun k => evalWord G S (y.Y k)) (fun k => (y.words k).1)
  refine ⟨B,alt,fun j => ?_⟩
  unfold reading
  simp only [triples_eval]
  exact ok.2 j (live y o.node.coord.normal.group o.node.coord.simple (o.node.coord.onto j))

end

section
open SWP.PositiveWalk SWP.Counting
open SWP.RootPairs (Family ListAt)
open SWP.LevelNames (Short Inside reading)
open SWP.AltInvert (Dictionary Small)
open SWP.Schedule (Step Model term)
open SWP.Earlier (Orbit)
open SWP.Readout (Iso)
open SWP.Pure (Alternating)
open SWP.Support (Action)
variable {n b a c K Q h L r i m l d t : Nat} {G : FinGroup n} {S : Fin b → Fin n} {A : Family G K}
  {T : FinGroup m} {V : FinGroup l} {f : Fin m → Fin l} {steps : List Step} {W : Dictionary b a}
  {O : Fin r → Orbit G steps} {lab : Nat → Model → Nat} {D : Model} {π : Fin n → Fin D.size}

/-! ## Three-cycle samples for every quotient in the alternating step -/

theorem reverseIso (iso : Iso T V f) :
    ∃ g, Iso V T g ∧ (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y := by
  obtain ⟨g,right⟩ := CosetWords.finite_selection _ iso.1.onto
  have left x := iso.2 _ _ (right (f x))
  refine ⟨g,⟨⟨?_,fun x => ⟨_,left x⟩⟩,?_⟩,left,right⟩
  · intro x y
    apply iso.2
    rw [right,iso.1.map_mul,right,right]
  intro x y e
  exact (right x).symm.trans ((congrArg f e).trans (right y))

theorem pushCycles {B : Action T d} {Y : Fin c → Fin m} {Z : Fin c → Fin l}
    (iso : Iso T V f) (alt : Alternating B) (cover : Error.Covers B Y)
    (law : ∀ j, f (Y j) = Z j) :
    ∃ C : Action V d, Alternating C ∧ Error.Covers C Z := by
  obtain ⟨g,e,left,_⟩ := reverseIso iso
  let C := Pure.pullback B (show KernelTests.Hom V T g from e.1.map_mul)
  refine ⟨C,⟨?_,fun _ => alt.even _,?_⟩,?_⟩
  · intro x y h
    exact e.2 _ _ (alt.faithful _ _ h)
  · intro u even
    obtain ⟨x,h⟩ := alt.full _ even
    obtain ⟨y,rfl⟩ := e.1.onto x
    exact ⟨y,h⟩
  intro u
  obtain ⟨j,w⟩ := cover u
  refine ⟨j,fun k => ?_⟩
  change B.act (g (Z j)) k = _
  rw [← law,left]
  exact w k

theorem atOrbit (o : Orbit G steps) (valid : Catalogue.Valid lab o)
    (raw : Successive.Raw W S o.node o.degree)
    (level : o.level = i) (y : ListAt A S (term G steps i) h L)
    (p : Triples.Plan a y.a) (member : ∀ j, Inside G S (term G steps i) (triples y W p j))
    (low : 10 ≤ d) (type : ModelList.Alt D d)
    (ep : Onto G (term G steps i) D.group π)
    (link : OrbitPull.Attached G (term G steps i) D.group π o.A o.ψ) :
    ∃ B : Action D.group d, Alternating B ∧ Error.Covers B (reading G S π (triples y W p)) := by
  subst i
  obtain ⟨j,f,iso,law⟩ := attached o.node ep link
  let E : Model := ⟨o.node.d,o.node.T,o.node.coord.simple⟩
  have equiv : ModelList.Equivalent E D := ⟨f,iso.1⟩
  have eq : d = o.degree :=
    ModelList.minimum ⟨E,o.degree,valid.1⟩ (by omega) (equiv.alt type)
  subst d
  obtain ⟨B,alt,ok⟩ := cycleCover o y raw p
  exact pushCycles iso alt (ok j) (fun k => law _ (member k))

theorem naturalSamples (cat : Catalogue.Ready lab O)
    (alpha : Successive.Alphabet K h W) (raw : RootAlphabetBound.RawAt K S W O)
    (big : 2 ≤ Q) (le : K^h ≤ Q) (pos : 1 ≤ L) (round : t < DyadicCalendar.rounds K)
    (y : ListAt A S (term G steps (3*t+1)) h L) :
    ∃ c, ∃ Z : Fin c → SignedWord b, c ≤ Q^72 ∧
      (∀ j, Short G S (term G steps (3*t+1)) (Q^6*L) (Z j)) ∧
      ∀ D : Model, OrbitPull.Eligible steps (3*t+1) D → ∀ d, 10 ≤ d → ModelList.Alt D d →
      ∀ π, Onto G (term G steps (3*t+1)) D.group π →
      ∃ B : Action D.group d, Alternating B ∧ Error.Covers B (reading G S π Z) := by
  obtain ⟨p⟩ := Triples.plan a y.a
  have few := size big (Nat.le_trans alpha.words le) (Nat.le_trans y.size le)
  have ok := triples_short y alpha.embedded big pos p
  refine ⟨_,triples y W p,few,ok,?_⟩
  intro E eligible d low alt π ep
  obtain ⟨x,level,attach⟩ := cat.covers _ _ _ eligible ep
  have hraw := raw x t round level
  exact atOrbit _ (cat.valid x) hraw level y p (fun j => (ok j).1) low alt ep attach

end

end SWP.RootLevel
