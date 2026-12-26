import SWP.S08OrbitComparisons.Root.Scene
import SWP.S07OrbitRouting.Tags.PrimeSchedule

/-! # A common local-action dictionary for the whole first model family

The dictionary is chosen for all pairwise-different fees in `ys`, before any
catalogue orbit is selected.  Every catalogue orbit at an alternating level
is then realized by the actual representative which generated that level.
-/

namespace SWP.RootUniform

section
open SWP.PositiveWalk SWP SWP.Counting SWP.Section
open SWP.Schedule (Step Model)
open SWP.OrbitBudget (Fee)
open SWP.AltInvert (Dictionary Small val)
open SWP.ModelList (Lists Within)
open SWP.LocalActions (Works)
variable {n K : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n} {ys zs : List Fee} {Δ : Nat}

/-- A quotient isomorphism of simple groups is an injective epimorphism. -/
theorem modelled_iso {q : Nat} {Z : Fin q → Fee}
    {steps : List Step} {o : Earlier.Orbit G steps} (i : Fin q)
    {π : Fin o.node.d → Fin (Z i).model.size}
    (iso : SimpleQuotients.Epi o.node.T (Z i).model.group π) :
    Gate.Modelled (fun i => (Z i).model.group) o.node.T := by
  refine ⟨i,π,iso,?_⟩
  intro x y eq
  apply (SimpleQuotients.ratio_one _ _ _).mp
  apply OrbitBudget.kernel_trivial o.node.coord.simple.2
    (Catalogue.live (Z i).model.simple) iso
  rw [iso.map_mul,iso.inv,eq,(Z i).model.group.mul_inv]

/-- Realize one literal orbit from the actual first-family representative,
its minimum degree, and its proved quotient isomorphism. -/
theorem firstRaw {q r R : Nat} {Z : Fin q → Fee} {W : Dictionary 2 r}
    {lab : Nat → Model → Nat} {steps : List Step} {o : Earlier.Orbit G steps}
    (j : Reduce.Separating G gen K) (valid : Catalogue.Valid lab o)
    (input : Outer.OuterDegreeInput o.node.T)
    (ls : Lists G ys zs) (works : Works K R (fun i => (Z i).model.group) W)
    (price : K^10 ≤ R) {fee : Fee} (mem : fee ∈ ys)
    (express : ∃ i, Z i = fee) {π : Fin o.node.d → Fin fee.model.size}
    (iso : SimpleQuotients.Epi o.node.T fee.model.group π) :
    Successive.Raw W gen o.node o.degree := by
  let current : Model := ⟨o.node.d,o.node.T,o.node.coord.simple⟩
  have equivalent : ModelList.Equivalent current fee.model := ⟨π,iso⟩
  have degree : o.degree = fee.degree := equivalent.degree valid.1 fee.minimum
  have first := (ls.first mem).2
  have alternate : ModelList.Alt fee.model o.degree := by
    rw [degree]
    exact first.2
  have own : ModelList.Alt current o.degree := equivalent.alt alternate
  obtain ⟨U,alt⟩ := own
  obtain ⟨l,Y,listing⟩ := Cycles.list_exists alt
  have large : 10 ≤ o.degree := by
    rw [degree]
    exact first.1
  obtain ⟨i,eq⟩ := express
  cases eq
  have model : Gate.Modelled (fun i => (Z i).model.group) o.node.T :=
    modelled_iso i iso
  exact works.enlarged (RootScene.scene j valid input) model large
    (OrbitPoint.degree j valid) alt listing price j.generated (fun _ => rfl)

/-- Recover the actual first-list fee which generated an alternating
schedule level, and retain its isomorphism to the literal orbit group. -/
theorem alternating_fee {num : Nat}
    {O : Fin num → Earlier.Orbit G (ModelList.plan ys zs K)}
    {lab : Nat → Model → Nat}
    (ready : Catalogue.Ready lab O) {x : Fin num} {t : Nat}
    (level : (O x).level = 3*t+1) (within : t < DyadicCalendar.rounds K) :
    ∃ fee ∈ ys, ∃ π : Fin (O x).node.d → Fin fee.model.size,
      SimpleQuotients.Epi (O x).node.T fee.model.group π := by
  have valid := ready.valid x
  obtain ⟨_,D,p,eligible,onto,attached,ell,size,minimum,iso⟩ := valid
  have current : OrbitPull.Eligible (ModelList.plan ys zs K) (3*t+1) D :=
    level ▸ eligible
  obtain ⟨tail,eq⟩ := RootSchedule.rounds_prefix _ _ (Nat.succ_le_of_lt within)
  unfold ModelList.plan at current
  rw [eq] at current
  have models := RootSchedule.eligible_at_alt tail current
  obtain ⟨fee,source,fit,model⟩ := (ModelList.listed ys K (t+1) D).mp models
  cases model
  exact ⟨fee,source,iso⟩

/-- The common binary dictionary constructs raw inversion data at every
large alternating slot of the generated root catalogue. -/
theorem alternating_raw {q r R : Nat} {Z : Fin q → Fee} {W : Dictionary 2 r}
    {lab : Nat → Model → Nat} {num : Nat}
    {O : Fin num → Earlier.Orbit G (ModelList.plan ys zs K)}
    (j : Reduce.Separating G gen K) (ready : Catalogue.Ready lab O)
    (out : Split.OuterInput) (ls : Lists G ys zs)
    (cover : ∀ fee ∈ ys, ∃ i, Z i = fee)
    (works : Works K R (fun i => (Z i).model.group) W) (price : K^10 ≤ R)
    (x : Fin num) (t : Nat) (within : t < DyadicCalendar.rounds K)
    (level : (O x).level = 3*t+1) :
    Successive.Raw W gen (O x).node (O x).degree := by
  obtain ⟨fee,mem,π,iso⟩ := alternating_fee ready level within
  exact firstRaw j (ready.valid x) (out _) ls works price mem (cover _ mem) iso

/-- The final-update models for the complete second-family list. -/
theorem secondModels {Φ : Bands.Fields} {F : Degree.Family} {N E D C h : Nat}
    (classify : ModelBounds.ListInput F ModelList.Alt N E)
    (degree : Degree.DegreeInput F D) (orders : Degree.OrderInput F C)
    (linear : Bands.ClassicalModels F Φ) (inputs : ModelProbes.SimpleInputs)
    (big : 2 ≤ K) (ls : Lists G ys zs)
    (fit : ∀ fee, fee ∈ ys ∨ fee ∈ zs → fee.degree ≤ K) :
    ∃ Z : Fin zs.length → Fee,
      (∀ i, Z i ∈ zs) ∧ (∀ fee ∈ zs, ∃ i, Z i = fee) ∧
      FinalUpdate.Models Φ K (Bands.exponent h N E D C)
        (fun i => (Z i).model.group) := by
  obtain ⟨Z,mem,cover,injective⟩ := FirstTag.Roster.enumerate_nodup zs
    (FirstTag.Roster.list_nodup ls.clean.2)
  have distinct : ∀ i j : Fin zs.length, i ≠ j →
      OrbitBudget.Different (Z i).model (Z j).model := by
    intro i j ne bad
    exact ne (injective i j (ls.clean.2.unique (mem i) (mem j) bad))
  have models := FinalUpdate.models classify degree orders linear big Z
    (fun i => fit _ (.inr (mem i))) distinct (fun i => (ls.second (mem i)).2)
    (fun i => (inputs (Z i).model.simple).1)
    (fun i => (inputs (Z i).model.simple).2.2) h
  exact ⟨Z,mem,cover,models⟩

/-- The original orbit action is detected by a faithful degree-`K`
representation coming from the quotient-image joint family. -/
theorem catalogue_detected {lab : Nat → Model → Nat} {steps : List Step}
    {o : Earlier.Orbit G steps} (j : Reduce.Separating G gen K)
    (valid : Catalogue.Valid lab o) : FinalUpdate.Detected K G o.ψ := by
  obtain ⟨m,T,U,full,faith,q,Y,D,fam⟩ := RootScene.family j
  exact FinalUpdate.detected o.node fam (OrbitPoint.positive valid)
    (fun i => Reduce.induced U (D i).hom)
    (fun i => Reduce.restricted (D i).hom (D i).injective faith)

/-- Each valid catalogue orbit has its actual available branch for the last
tree.  Model coverage supplies a representative with a literal quotient
isomorphism in one of the two constructed families. -/
theorem available {qA qS r R : Nat} {ZA : Fin qA → Fee} {ZS : Fin qS → Fee}
    {W : Dictionary 2 r} {lab : Nat → Model → Nat} {steps : List Step}
    {o : Earlier.Orbit G steps} (j : Reduce.Separating G gen K)
    (valid : Catalogue.Valid lab o) (input : Outer.OuterDegreeInput o.node.T)
    (ls : Lists G ys zs) (works : Works K R (fun i => (ZA i).model.group) W)
    (price : K^10 ≤ R) (coverAlt : ∀ fee ∈ ys, ∃ i, ZA i = fee)
    (coverSecond : ∀ fee ∈ zs, ∃ i, ZS i = fee) :
    LastTree.Available K W (fun i => (ZS i).model.group) gen o := by
  have checked := valid
  obtain ⟨least,D,p,eligible,onto,attached,label,size,minimum,map,iso⟩ := valid
  have occurs : ModelList.Occurs G D :=
    ⟨_,p,.step .top (Schedule.term_normal _ _ _),onto⟩
  obtain ⟨fee,mem,modelClass⟩ := ls.complete occurs
  let current : Model := ⟨o.node.d,o.node.T,o.node.coord.simple⟩
  have equivalent : ModelList.Equivalent current fee.model :=
    (show ModelList.Equivalent current D from ⟨map,iso⟩).trans modelClass
  obtain ⟨π,toFee⟩ := equivalent
  rcases mem with first|second
  · exact .inl (firstRaw j checked input ls works price first (coverAlt _ first) toFee)
  obtain ⟨i,eq⟩ := coverSecond fee second
  cases eq
  exact .inr ⟨catalogue_detected j checked,modelled_iso i toFee⟩

end

section
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step Model)
open SWP.OrbitBudget (Fee)
open SWP.AltInvert (Dictionary Small val)
open SWP.ModelList (Lists Within Equivalent)
open SWP.LocalActions (Works Dense)
open SWP.AltSample (Hit)
open SWP.Affine (gp)
open SWP.Earlier (Orbit)
variable {n K N E D B h Δ l d m R k r : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n}
  {ys zs : List Fee} {steps : List Step} {lab : Nat → Model → Nat}

/-! ## One local-action dictionary for all simple models at all levels

The diameter parameter only covers the large alternating models. The
dictionary itself is supplied for the entire roster. Its sampling bound
must include the probes used at mixed splits.
-/

theorem fullWorks {F : Degree.Family}
    (classify : ModelBounds.ListInput F ModelList.Alt N E)
    (degree : Degree.DegreeInput F D) (orders : Degree.OrderInput F B)
    (big : 2 ≤ K) (ls : Lists G ys zs)
    (fit : ∀ e, e ∈ ys ∨ e ∈ zs → e.degree ≤ K) (within : Within ys Δ) (h : Nat) :
    let e := LocalActions.exponent h N D E B
    ∃ q, ∃ Z : Fin q → Fee, (∀ f, f ∈ ys ∨ f ∈ zs → ∃ i, Z i = f) ∧
      ∃ r : Nat, r ≤ K^LocalActions.countPower e ∧ ∃ W : Dictionary 2 r,
        (∀ i, 0 < (W i).length) ∧
        Small W (2^(LocalActions.wordPower e * LocalActions.price K Δ)) ∧
        Works K (K^h) (fun i => (Z i).model.group) W := by
  obtain ⟨xs,_,clean,part⟩ := ls.data
  obtain ⟨Z,mem,cover,inj⟩ := FirstTag.Roster.enumerate_nodup xs
    (FirstTag.Roster.list_nodup clean)
  have distinct : ∀ i j, i ≠ j → OrbitBudget.Different (Z i).model (Z j).model :=
    fun i j ne bad => ne (inj i j (clean.unique (mem i) (mem j) bad))
  have diameter (i t) (low : 10 ≤ t) (alt : ModelList.Alt (Z i).model t) :
      CosetWords.diam (Z i).model.group ≤ Δ := by
    rcases part.complete (mem i) with one | two
    · exact within.2 _ one
    exact ((ls.second two).2 t low alt).elim
  refine ⟨_,Z,?_,LocalActions.explicit classify degree orders big Z
    (fun i => fit _ (part.complete (mem i))) distinct diameter h⟩
  rintro f (one|two)
  · exact cover f ((part.first f).mp one).1
  exact cover f ((part.second f).mp two).1

/-- An isomorphism on labels preserves the required densities. -/
theorem rename_dense {T : FinGroup m} {A : FinGroup d} {f : Fin m → Fin d}
    (iso : Readout.Iso T A f) {Y : Fin l → Fin m} (den : Dense T Y k R) :
    Dense A (fun i => f (Y i)) k R := by
  obtain ⟨v,hv⟩ := CosetWords.finite_selection _ iso.1.onto
  have size : d ≤ m := SimultaneousLinear.count v (fun x y he =>
    (hv x).symm.trans ((congrArg f he).trans (hv y)))
  have single (z) (le : m ≤ R*coreCard (Hit T k z)) :
      d ≤ R*coreCard (Hit A k (f z)) := by
    have into (x) (hx : Hit T k z x) : Hit A k (f z) (f x) := by
      change gp A (f x) k = f z
      rw [← Segment.gp_map (show KernelTests.Hom T A f from iso.1.map_mul),show gp T x k = z from hx]
    exact Nat.le_trans size (Nat.le_trans le (Nat.mul_le_mul_left R
      (Section.card_inj f into (fun _ _ _ _ h => iso.2 _ _ h))))
  exact ⟨by rw [← iso.1.one]; exact single _ den.1,fun i => single _ (den.2 i)⟩

def AllRaw {b num : Nat} (K h : Nat) (S : Fin b → Fin n) (O : Fin num → Orbit G steps) :=
  ∀ x l (Y : Fin l → Fin (O x).node.d) k, 0 < k → k ≤ K^h →
    Dense (O x).node.T Y k (K^h) →
    Triples.Raw (O x).node.F (O x).node.σ S (O x).node.T Y

theorem allRaw {q num b : Nat} {Z : Fin q → Fee} {W : Dictionary 2 r}
    {O : Fin num → Orbit G steps} {S : Fin b → Fin n}
    (j : Reduce.Separating G gen K) (cat : Catalogue.Ready lab O)
    (out : Split.OuterInput) (ls : Lists G ys zs)
    (cover : ∀ f, f ∈ ys ∨ f ∈ zs → ∃ i, Z i = f)
    (works : Works K (K^h) (fun i => (Z i).model.group) W)
    (inside : ∀ i, ∃ j, S j = val G gen W i) : AllRaw K h S O := by
  intro x l Y k pos le dense
  have valid := cat.valid x
  obtain ⟨_,T,p,_,onto,_,_,_,_,f,ep⟩ := valid
  have occ : ModelList.Occurs G T := ⟨_,p,.step .top (Schedule.term_normal _ _ _),onto⟩
  obtain ⟨fee,mem,related⟩ := ls.complete occ
  obtain ⟨i,rfl⟩ := cover fee mem
  let current : Model := ⟨(O x).node.d,(O x).node.T,(O x).node.coord.simple⟩
  obtain ⟨g,a⟩ := (show Equivalent current T from ⟨f,ep⟩).trans related
  have model := modelled_iso (Z:=Z) (o:=O x) i a
  have raw := works _ _ _ _ _ _ _ _ _ _ _ _ Y
    (RootScene.scene j (cat.valid x) (out _)) model ⟨k,pos,le,dense⟩
  intro i j y
  obtain ⟨z,ok⟩ := raw i j y
  obtain ⟨v,e⟩ := inside z
  exact ⟨v,by rw [e]; exact ok⟩

end

end SWP.RootUniform
