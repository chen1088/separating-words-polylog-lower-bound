import SWP.S08OrbitComparisons.Root.BaseAction
import SWP.S08OrbitComparisons.Root.RequestDigits

/-! # The full orbit action in the order and labels of a model -/

namespace SWP.RootBatch
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)

section
open SWP.BaseAction (base)
open SWP.OrbitAction (Sends Realizes Wreath)
open SWP.Support (Action)
open SWP.Prepare (Presents)
open SWP.EdgeRead (target frame)
open SWP.SimpleQuotients (NonabelianSimple)
variable {n m d : Nat} {G : FinGroup n} {steps : List Step} {o : Orbit G steps} {T : FinGroup m}

structure Naming (o : Orbit G steps) (T : FinGroup m) (d : Nat) where
  order : Fin d ≃ Fin o.node.b
  coord : Coordinates o T
  simple : NonabelianSimple T

namespace Naming
variable (u : Naming o T d)

def act : Action G d where
  act g i := u.order.symm (o.node.F.act g (u.order i))
  one i := by rw [o.node.F.one,Equiv.symm_apply_apply]
  mul g h i := by rw [o.node.F.mul,Equiv.apply_symm_apply]

theorem move (g i) : u.order (u.act.act g i) = o.node.F.act g (u.order i) :=
  u.order.apply_symm_apply _

noncomputable def spin (g i) := u.coord.spin g (u.order i)

theorem wreath : Wreath G T u.act u.spin := by
  refine ⟨fun _ _ => u.coord.wreath.auto _ _,fun _ _ => u.coord.wreath.one _ _,?_⟩
  intro g h i z
  unfold spin
  rw [u.coord.wreath.mul,u.move]

noncomputable def π (i : Fin d) (g : Fin n) :=
  u.coord.back (u.order i) (BaseAction.π o (u.order i) g)

theorem square (i g) : u.coord.send (u.order i) (u.π i g) =
    BaseAction.π o (u.order i) g := u.coord.right _ _

theorem kernel (i g) : u.π i g = T.one ↔ BaseAction.π o (u.order i) g = o.node.T.one := by
  rw [← u.square]
  exact ⟨fun h => (congrArg (u.coord.send _) h).trans (u.coord.iso _).1.one,
    fun h => (u.coord.iso _).2 _ _ (h.trans (u.coord.iso _).1.one.symm)⟩

theorem sends {g i j} (h : Sends G (base o) o.node.T (BaseAction.π o) g
    (u.order i) (u.order j)) : Sends G (base o) T u.π g i j := by
  intro x hx
  rw [u.kernel,u.kernel]
  exact h x hx

theorem coords : OrbitAction.Coordinates G (base o) T u.π := by
  have p := BaseAction.coords o
  refine ⟨p.normal,u.simple,?_,?_,?_,?_⟩
  · intro i
    constructor
    · intro x y hx hy
      apply (u.coord.iso (u.order i)).2
      rw [u.square,(p.onto _).mul _ _ hx hy,(u.coord.iso _).1.map_mul,u.square,u.square]
    intro y
    obtain ⟨x,hx,e⟩ := (p.onto (u.order i)).surj (u.coord.send (u.order i) y)
    exact ⟨x,hx,(u.coord.iso _).2 _ _ ((u.square _ _).trans e)⟩
  · intro i j h
    apply u.order.injective
    apply p.distinct
    intro x hx
    rw [← u.kernel,← u.kernel]
    exact h x hx
  · intro g i
    obtain ⟨j,h⟩ := p.closed g (u.order i)
    obtain ⟨k,rfl⟩ := u.order.surjective j
    exact ⟨k,u.sends h⟩
  intro i j
  obtain ⟨g,h⟩ := p.orbit (u.order i) (u.order j)
  exact ⟨g,u.sends h⟩

theorem law : Realizes G (base o) T u.π u.act u.spin := by
  intro g i x hx
  apply (u.coord.iso (u.order (u.act.act g i))).2
  rw [u.square,u.move,spin,u.coord.square,u.square,BaseAction.law _ _ _ _ hx]

theorem kernel_action (x) : o.ψ x = o.A.one ↔
    ∀ i y, base o y → u.π i (conjugate G x y) = u.π i y := by
  rw [(BaseAction.node o).kernel x]
  constructor
  · intro h i y hy
    apply (u.coord.iso (u.order i)).2
    rw [u.square,u.square]
    exact h _ y hy
  intro h i y hy
  change BaseAction.π o i _ = BaseAction.π o i _
  obtain ⟨j,rfl⟩ := u.order.surjective i
  rw [← u.square,← u.square,h j y hy]

theorem point (x) : o.θ x = o.P.one ↔ ∀ i, u.act.act x i = i := by
  rw [o.node.fixed]
  constructor
  · exact fun h i => u.order.injective ((u.move _ _).trans (h _))
  intro h i
  obtain ⟨j,rfl⟩ := u.order.surjective i
  rw [← u.move,h]

noncomputable def node : OrbitPull.Node G (base o) o.A o.ψ o.P o.θ :=
  ⟨d,m,T,u.π,u.act,u.spin,u.coords,u.wreath,u.law,
    o.node.action,o.node.point,u.kernel_action,u.point⟩

theorem presents {g} (hg : base o g) :
    Presents o (fun i => u.coord.send i (u.π (u.order.symm i) g)) (o.ψ g) := by
  have eq (i) : u.coord.send i (u.π (u.order.symm i) g) = BaseAction.π o i g := by
    rw [π,Equiv.apply_symm_apply,u.coord.right]
  rw [funext eq]
  exact BaseAction.presents o hg

variable {r K C : Nat} {O : Fin r → Orbit G steps} {M : RootModels.Index K C O}

noncomputable def atOrbit (lab : RootRequests.Labels M)
    {x j} (hx : M.index x = j) : Naming (O x) (RootRequests.group M j) (O x).node.b :=
  ⟨lab.order x,lab.localMap hx,(M.fee j).model.simple⟩

end Naming

end

section
open SWP.TempLabels (Signals Source projected Model delta Chart World sample)
open SWP.Prepare (Presents)
open SWP.EdgeRead (frame target)
open SWP.AltInvert (Dictionary)
open SWP.AtRows (projection edges)
variable {n m b a c l C v k : Nat} {G : FinGroup n} {steps : List Step} {o : Orbit G steps}
  {T : FinGroup m} {S : Fin l → Fin n} {R : PositiveWord l} {Y : Fin a → Fin m} {z : Fin a}
  {D : Fin b → Dictionary l a} {f : Fin m → Fin o.node.d} {V : Fin b → Fin a → Fin n}

/-! ## A covering row in common model coordinates -/

namespace Coordinates
variable (u : Coordinates o T)

end Coordinates

structure Installed (u : Coordinates o T) (S : Fin l → Fin n) (R : PositiveWord l)
    (D : Fin b → Dictionary l a) (Y : Fin a → Fin m) (z : Fin a) where
  F : Signals m o.node.b b a
  chart : Chart T Y z F
  book : Boundary.Book o.node.F (chart.renamed o.node.F u.spin) T Y
  seen : ∀ j y, Presents o (fun i => u.send i (F i j y))
    (projection o S R (D j y))

theorem installNamed (u : Naming o T o.node.b) (d : Model T Y C v k)
    (nz : Y z ≠ T.one) (cov : Row.Covers u.node Y (delta G S R D)) :
    Nonempty (Installed u.coord S R D Y z) := by
  let F := TempLabels.projected u.node (delta G S R D)
  have src : Source T Y z F := TempLabels.source cov nz
  have seen : Source T Y z (fun i => F (u.order.symm i)) :=
    ⟨nz,fun _ => src.exists_at _,fun _ _ j p q => u.order.symm.injective (src.unique _ _ j p q),
      fun _ => src.shape _,fun _ => src.absent _⟩
  obtain ⟨chart⟩ := TempLabels.chart seen
  obtain ⟨book⟩ := chart.build u.coord.wreath d.data.distinct d.stable
  refine ⟨⟨_,chart,book,fun i y => ?_⟩⟩
  rcases cov.sound i with quiet | ⟨j,g,h⟩
  · have eq (k) : u.coord.send k (F (u.order.symm k) i y) = (o.node.T.one) := by
      unfold F projected
      rw [ite_eq_left (quiet y)]
      exact (u.coord.iso _).1.one
    rw [funext eq,projection,show o.ψ (ExtraCalls.diff G S (D i y) R) = o.A.one from quiet y]
    exact TempLabels.one_tuple _
  have eq (k) : u.coord.send k (F (u.order.symm k) i y) =
      u.coord.send k (u.π (u.order.symm k) (delta G S R D i y)) :=
    congrArg (u.coord.send k) (TempLabels.at_base (o:=u.node) (V:=delta G S R D)
      (x:=y) (j:=i) (h.member y) _)
  rw [funext eq]
  exact u.presents (h.member y)

namespace Installed
variable {u : Coordinates o T} (p : Installed u S R D Y z)

noncomputable def world (U : Dictionary l c) (i : Fin o.node.b) : World b c T Y z :=
  ⟨o.node.b,n,G,o.node.F,u.spin,u.wreath,_,p.chart,p.book,i,evalPositive G S R,
    TwoEnds.values G S U⟩

theorem read (U : Dictionary l c) (w j y) :
    Presents o (fun i => u.send i (sample (p.world U i) w j y))
      (conjugate o.A (o.ψ (evalPositive G (edges G S U R) w)) (projection o S R (D j y))) := by
  let g := evalPositive G (edges G S U R) w
  have h (i) : u.send i (sample (p.world U i) w j y) =
      frame o.node.F o.node.σ g i (u.send (target o.node.F g i) (p.F (target o.node.F g i) j y)) := by
    exact u.frames g i (p.F (target o.node.F g i) j y)
  rw [funext h]
  exact TempLabels.transported (p.seen j y) _

end Installed

end

section
open SWP.TempLabels (Columns World Bank Ports RecordPorts Model)
open SWP.AltInvert (Dictionary)
open SWP.AtRows (projection edges)
open SWP.Boundary (Stops)
variable {n m b a c l C v k q t d : Nat} {G : FinGroup n} {steps : List Step} {o : Orbit G steps}
  {T : FinGroup m} {S : Fin l → Fin n} {R : PositiveWord l} {Y : Fin a → Fin m} {z : Fin a}
  {D : Fin b → Dictionary l a} {Ω : Type} {w : PositiveWord c} {st : Stops w}
  {X : Ω → World b c T Y z}

/-! ## Gated copies of a single set of boundary columns

Only the ungated families receive temporary names. Each family also
provides copies switched by the bits of the common record. -/

abbrev Column (q t : Nat) := Fin q × Option (Fin t)
def size (q t : Nat) := Fintype.card (Column q t)
noncomputable def number (q t : Nat) := Fintype.equivFin (Column q t)

def flag (f : Fin t → Bool) : Option (Fin t) → Bool
  | none => true
  | some i => f i

namespace Gated
variable (Z : Columns b a st q) (X : Ω → World b c T Y z) (f : Ω → Fin t → Bool)

noncomputable def opening (t : Nat) (j y) := number q t (Z.start j y,none)
noncomputable def site (i : Fin (size q t)) := Z.site ((number q t).symm i).1
noncomputable def values (x : Ω) (i : Fin (size q t)) :=
  let key := (number q t).symm i
  if flag (f x) key.2 then Z.values X x key.1 else T.one

theorem get (x h bit) : values Z X f x (number q t (h,bit)) =
    if flag (f x) bit then Z.values X x h else T.one := by
  simp only [values, Equiv.symm_apply_apply]

theorem first (x j y) :
    values Z X f x (opening Z t j y) = (X x).signals (X x).origin j y := by
  obtain ⟨p,e,h⟩ := Z.first j y
  rw [opening,get]
  change Z.values X x (Z.start j y) = _
  rw [Columns.values,p,e,h,TempLabels.initial]

theorem ports : Ports X (values Z X f) w := by
  intro p h j y
  obtain ⟨i,hi⟩ := Z.ports X p h j y
  refine ⟨number q t (i,none),fun x => ?_⟩
  rw [get]
  exact hi x

theorem bank (model : Model T Y C v k) : Bank X (values Z X f) (opening Z t) := by
  refine ⟨first Z X f,fun x i => ?_⟩
  obtain ⟨⟨h,bit⟩,rfl⟩ := (number q t).surjective i
  rw [get]
  split
  · exact (Z.bank X model).range x h
  exact model.data.unit

theorem record (F : Ω → Fin d → Prop)
    (read : ∀ i, ∃ bit, ∀ x, F x i ↔ flag (f x) bit = true) :
    RecordPorts X (values Z X f) (opening Z t) F := by
  intro i
  obtain ⟨bit,eq⟩ := read i
  refine ⟨fun j => number q t (Z.start j z,bit),fun x => ⟨Classical.em _,?_,?_⟩⟩
  · intro h j
    rw [get,ite_eq_left ((eq x).mp h),opening,get]
    rfl
  intro h j
  rw [get,ite_eq_right (fun e => h ((eq x).mpr e))]

noncomputable def words (F : Option (Fin t) → Fin b → Dictionary l a)
    (i : Fin (size q t)) :=
  let key := (number q t).symm i
  F key.2 (Z.fam key.1) (Z.probe key.1)

theorem link {u : Coordinates o T} (p : Installed u S R D Y z) (U : Dictionary l c)
    (F : Option (Fin t) → Fin b → Dictionary l a)
    (loc : Fin o.node.b → Ω) (chart : ∀ i, X (loc i) = p.world U i)
    (g : Fin t → Bool) (eq : ∀ i, f (loc i) = g)
    (here : ∀ bit j y, projection o S R (F bit j y) =
        if flag g bit then projection o S R (D j y) else o.A.one) :
    TempLabels.Link T (values Z X f) o S U R st (site Z) (words Z F) loc u.send := by
  refine ⟨u.iso,fun i => ?_⟩
  obtain ⟨⟨h,bit⟩,rfl⟩ := (number q t).surjective i
  simp only [get,eq,site,words,Equiv.symm_apply_apply,here,Columns.values,chart]
  by_cases yes : flag g bit = true
  · simp only [yes,ite_eq_left]
    exact p.read U _ _ _
  simp only [ite_eq_right yes,conjugate_identity]
  have e (i) := (u.iso i).1.one
  rw [funext e]
  exact TempLabels.one_tuple _

end Gated

end

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.TempLabels (Columns World Model input height RecordPorts)
open SWP.AltInvert (Dictionary)
open SWP.OneSplit (Directory)
open SWP.Boundary (Stops)
variable {n b c K C r l e t q L v k : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {R : PositiveWord l} {a : Book lab e t} {own : Fin r → Prop} {j : Fin M.size}
  {z : Fin (a.offers j).a} {D : Fin b → Dictionary l (a.offers j).a} {w : PositiveWord c}
  {st : Stops w}

/-! ## One family of readers over every active orbit of a model -/

structure Site (M : Index K C O) (own : Fin r → Prop) (j : Fin M.size) where
  x : Fin r
  live : own x
  eq : M.index x = j
  i : Fin (O x).node.b

structure Panel (S : Fin l → Fin n) (R : PositiveWord l) (a : Book lab e t)
    (own : Fin r → Prop) (j : Fin M.size) (z : Fin (a.offers j).a)
    (D : Fin b → Dictionary l (a.offers j).a) where
  pick : Fin l → Fin l
  basis : RootUniform.AllRaw K e (fun i => S (pick i)) O
  ind : a.Indexed (fun i => S (pick i))
  view : ∀ x, own x → ∀ hx : M.index x = j,
    Installed (lab.localMap hx) S R D (a.offers j).probes z

namespace Panel

variable (p : Panel S R a own j z D) (U : Dictionary l c) {src : Fin l → Fin c}
  (stored : ∀ i, U (src i) = [i]) (Z : Columns b (a.offers j).a st q)

noncomputable def world (y : Site M own j) : World b c (group M j) (a.offers j).probes z :=
  (p.view y.x y.live y.eq).world U y.i

include stored in
theorem source (i) : evalPositive G S (U (src i)) = S i := by
  rw [stored,evalPositive,evalPositive,G.mul_one]

include stored in
noncomputable def directory : Directory (p.world U) (fun i => src (p.pick i)) (K^2) where
  rank y := lab.index y.x
  distinct y := lab.unique y.x
  raw y := by
    change Triples.Raw _ _ (fun i => evalPositive G S (U (src (p.pick i)))) _ _
    simp only [source (G:=G) (S:=S) U stored]
    exact (lab.localMap y.eq).raw (a.offers j) (p.basis y.x)

def bits (a : Book lab e t) (y : Site M own j) := a.bits y.x

noncomputable def values := Gated.values Z (p.world U) (bits a)

theorem on (y : Site M own j) (bit : Option (Fin t)) :
    flag (bits a y) bit = a.gate bit y.x := by
  cases bit <;> rfl

include stored in
theorem points :
    RecordPorts (p.world U) (p.values U Z) (Gated.opening Z t)
      (p.directory U stored).present := by
  apply Gated.record
  intro i
  obtain ⟨bit,h⟩ := p.ind.point i
  exact ⟨some bit,fun y => (lab.present y.x i).trans (h y.x).symm⟩

include stored in
theorem actions (m y) :
    RecordPorts (p.world U) (p.values U Z) (Gated.opening Z t)
      (fun u i => (p.directory U stored).reports u i m y) := by
  apply Gated.record
  intro i
  obtain ⟨bit,h⟩ := p.ind.action j i m y
  refine ⟨some bit,fun u => ?_⟩
  change (∃ v, lab.index u.x v = i ∧
    LocalActions.ActsBy (O u.x).node.F (lab.localMap u.eq).spin (group M j) v
      (evalPositive G S (U (src (p.pick m)))) ((a.offers j).probes y)) ↔ a.bits u.x bit = true
  rw [source (S:=S) U stored (p.pick m),lab.report]
  exact (h u.x).symm

include stored in
theorem data (model : Model (group M j) (a.offers j).probes L v k)
    (fit : b ≤ 2^k) (points : K^2 ≤ 2^k) (letters : l ≤ 2^k)
    (short : w.length ≤ 2^k) (tour : Transport.Universal (K^2) w)
    {empty} (nil : U empty = []) (gen : EdgeRead.Generated G S) :
    OneSplit.Data (input (p.world U) (p.values U Z)) (height k) k (p.directory U stored) := by
  have bank := Gated.bank Z (p.world U) (bits a) model
  refine ⟨?_,fit,points,letters,
    fun i => (bank.record model fit (p.points U stored Z) i).mono (OneSplit.shallow k),
    fun i t y => (bank.record model fit (p.actions U stored Z t y) i).mono (OneSplit.shallow k)⟩
  refine TempLabels.tables (Gated.ports Z (p.world U) (bits a)) model fit short tour
    (fun y => lab.small y.x) ?_ (empty:=empty) ?_
  · exact fun y => AtRows.travels nil gen (fun i => ⟨src i,stored i⟩) R (O y.x) y.i
  intro y
  change evalPositive G S (U empty) = G.one
  rw [nil,evalPositive]

end Panel

end

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.TempLabels (Columns World Model input height RecordPorts)
open SWP.AltInvert (Dictionary)
open SWP.OneSplit (Directory)
open SWP.Boundary (Stops)
variable {n b c K C r l e t q L v k : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {R : PositiveWord l} {a : Book lab e t} {own : Fin r → Prop} {j : Fin M.size}
  {z : Fin (a.offers j).a} {D : Fin b → Dictionary l (a.offers j).a} {w : PositiveWord c}
  {st : Stops w}

/-! ## Spelling a request after the header in the common model -/

namespace Panel

variable (p : Panel S R a own j z D) (U : Dictionary l c) {src : Fin l → Fin c}
  (stored : ∀ i, U (src i) = [i]) (Z : Columns b (a.offers j).a st q)

open SWP.OneSplit (gated Aligned entry payload atOrigin quotient)
open SWP.LocalActions (ActsBy)
open SWP.ControlGate (Based)
open SWP.CosetReader (Wire Value)

def loc {x} (h : own x) (hx : M.index x = j) (i : Fin (O x).node.b) :
    Site M own j := ⟨x,h,hx,i⟩

def slots (a : Book lab e t) (j : Fin M.size) (own : Fin r → Prop)
    (bit : Option (Fin t)) (word : Fin (K^2) → Fin L → Fin (a.offers j).a)
    (zero : Fin (a.offers j).a) :=
  gated (fun (y : Site M own j) _ => a.gate bit y.x = true) (fun _ => word) zero

theorem digit (model : Model (group M j) (a.offers j).probes L v k)
    (fit : b ≤ 2^k) (bit word zero i d) :
    Value (input (p.world U) (p.values U Z)) (height k)
      (fun y => slots (L:=L) a j own bit word zero y i d) := by
  let wants := fun (y : Site M own j) (_ : Fin (K^2)) => a.gate bit y.x = true
  have f : RecordPorts (p.world U) (p.values U Z) (Gated.opening Z t) wants :=
    Gated.record _ _ _ _ (fun _ => ⟨bit,fun y => by rw [on]⟩)
  have bank := Gated.bank Z (p.world U) (bits a) model
  apply Value.mono _ (OneSplit.room k)
  exact OneSplit.select_digit (χ:=fun _ => word) (bank.record model fit f)
    (fun i d x => Wire.constant _ _ (word i d = x)) zero i d

include stored in
theorem parsed (bit word zero) (unit : (a.offers j).probes zero = (group M j).one)
    (y : Site M own j) (i : Fin (O y.x).node.b) :
    payload (p.directory U stored) (slots (L:=L) a j own bit word zero) y i =
      if a.gate bit y.x then entry (group M j) (a.offers j).probes (word (lab.index y.x i))
      else (group M j).one := by
  by_cases yes : a.gate bit y.x = true
  · rw [ite_eq_left yes]
    simp only [payload,slots,gated,ite_eq_left yes]
    rfl
  rw [ite_eq_right yes]
  exact OneSplit.mismatch unit _ _ _ yes

theorem acts {m o : Fin c} (based : ∀ x, own x → Based (O x) ((O x).ψ
    (quotient G (evalPositive G S (U m)) (evalPositive G S (U o))))) (y : Site M own j) :
    ∃ z, ActsBy (p.world U y).act (p.world U y).spin (group M j) (p.world U y).origin
      (OneSplit.diff (p.world U y) m o) z := by
  obtain ⟨f,hf⟩ := based y.x y.live
  let u := lab.localMap y.eq
  refine ⟨u.back y.i (f y.i),?_⟩
  apply (u.acts y.i _ _).mpr
  rw [u.right]
  exact OneSplit.action hf y.i

include stored in
theorem alignment {m o : Fin c} {x} (h : own x) (hx : M.index x = j)
    (bit word zero) (unit : (a.offers j).probes zero = (group M j).one)
    {req : ControlGate.Values O}
    (hit : a.Writes j (fun i => entry (p:=L) (group M j) (a.offers j).probes (word i)) bit req)
    (fixed : ∀ i, (O x).node.F.act
      (quotient G (evalPositive G S (U m)) (evalPositive G S (U o))) i = i) :
    Aligned (p.directory U stored) (slots a j own bit word zero) m o (O x)
      (evalPositive G S (U m)) (evalPositive G S (U o)) (req x)
      (loc h hx) (lab.localMap hx).send := by
  let g := evalPositive G S (U m)
  let v := quotient G g (evalPositive G S (U o))
  constructor
  · have eq (i) := p.parsed U stored bit word zero unit (loc h hx i) i
    unfold atOrigin
    simp only [show ∀ i, (p.world U (loc h hx i)).origin = i from fun i => rfl,eq]
    exact hit x hx
  · intro i
    let k := OneSplit.vertex (O x) g i
    exact (p.parsed U stored bit word zero unit (loc h hx i) k).trans
      (p.parsed U stored bit word zero unit (loc h hx k) k).symm
  · exact fun i y => (lab.localMap hx).frames (G.inv g) i y
  intro i y
  have eq := (lab.localMap hx).square v i y
  rw [show (O x).node.F.act v i = i from fixed i] at eq
  exact eq

end Panel

end

end SWP.RootBatch
