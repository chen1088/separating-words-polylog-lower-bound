import SWP.S08OrbitComparisons.Branches.EraseRead

/-! # Numbering automorphisms up to inner conjugation -/

namespace SWP.Erase
open SWP.TailRead
open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.EdgeRead (target target_perm)
open SWP.Affine (gp gp_mul)
open SWP.Boundary (Known)
open SWP.CosetReader (Wire)
variable {a b c d e f h k l m n p q r s t u B K H N R : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {A : Action G d} {Y : Fin a → Fin m} {g z : Fin n} {ι Ω : Type}
  {I : Ω → ι → Bool} {i j : Int} {x y : Fin d} {P : PositiveWord b} {w : PositiveWord c}
variable {D : Gain.Pair l N}
variable {X : Ω → OrbitData c d T Y} {F : Ω → Boundary.Table d a}
variable {π : Fin n → Fin m}
open SWP.Outer (Auto Covers)
variable {α₀ α₁ α₂ α₃ : Fin m → Fin m} {A₀ : Fin s → Fin m → Fin m}

def Related (T : FinGroup m) (f g : Fin m → Fin m) :=
  ∃ t, ∀ z, f z = conjugate T t (g z)

theorem Related.refl (T : FinGroup m) (f) : Related T f f :=
  ⟨T.one,fun _ => (conjugate_one T _).symm⟩

theorem Related.symm (h : Related T α₀ α₁) : Related T α₁ α₀ := by
  obtain ⟨x,e⟩ := h
  exact ⟨T.inv x,fun z => by rw [e,← conjugate_mul,T.inv_mul,conjugate_one]⟩

theorem Related.trans (h : Related T α₀ α₁) (b : Related T α₁ α₂) :
    Related T α₀ α₂ := by
  obtain ⟨x,e⟩ := h
  obtain ⟨y,f⟩ := b
  exact ⟨T.mul x y,fun z => by rw [conjugate_mul,e,f]⟩

theorem Related.comp (h : Related T α₀ α₁) (b : Related T α₂ α₃)
    (a : Auto T α₁) :
    Related T (fun x => α₀ (α₂ x)) (fun x => α₁ (α₃ x)) := by
  obtain ⟨x,e⟩ := h
  obtain ⟨y,f⟩ := b
  have hom : KernelTests.Hom T T α₁ := a.mul
  refine ⟨T.mul x (α₁ y),?_⟩
  intro z
  dsimp only
  rw [e,f,hom.conj,conjugate_mul]

theorem Related.eq (e : ∀ x, α₀ x = α₁ x) : Related T α₀ α₁ :=
  ⟨T.one,fun x => (e x).trans (conjugate_one T _).symm⟩

def relDec (T : FinGroup m) (f g : Fin m → Fin m) : Decidable (Related T f g) := by
  let P := fun t => ∀ z, f z = conjugate T t (g z)
  letI : DecidablePred P := fun t => Prepare.all_dec (fun z => f z = conjugate T t (g z))
  exact Counting.existsDec P

structure Classes (T : FinGroup m) (A : Fin s → Fin m → Fin m) : Prop where
  auto : ∀ i, Auto T (A i)
  hit : ∀ f, Auto T f → ∃ i, Related T f (A i)
  unique : ∀ i j, Related T (A i) (A j) → i = j

theorem classes {a : Fin k → Fin m → Fin m} (cover : Covers T a) :
    ∃ s, 0 < s ∧ s ≤ k ∧ ∃ A : Fin s → Fin m → Fin m, Classes T A := by
  obtain ⟨n,B,auto,all⟩ := Readings.catalog T
  let R (i j) := Related T (B i) (B j)
  let _ : DecidableRel R := fun i j => relDec T (B i) (B j)
  have eq : Split.Relation R :=
    ⟨fun _ => Related.refl _ _,fun _ _ h => Related.symm h,fun _ _ _ h b => Related.trans h b⟩
  obtain ⟨o,_⟩ := all _ (Readings.id_auto T)
  obtain ⟨s,c,d,e⟩ := Split.classes eq (Nat.lt_of_le_of_lt (Nat.zero_le _) o.isLt)
  let A := fun i => B (d i)
  have unique (i j) (h : Related T (A i) (A j)) : i = j :=
    (e.hit _).symm.trans (((e.same _ _).mpr h).trans (e.hit _))
  have bound : s ≤ k := ModelBounds.representatives cover (f:=A) (fun i => auto _)
    (fun i j t h => unique i j ⟨t,h⟩)
  refine ⟨s,Nat.lt_of_le_of_lt (Nat.zero_le _) (c o).isLt,bound,A,fun i => auto _,?_,unique⟩
  intro f hf
  obtain ⟨i,h⟩ := all f hf
  exact ⟨c i,(Related.eq h).trans ((e.same _ _).mp (e.hit _).symm)⟩

/-! ## Finite multiplication on outer classes and its common exponent -/

theorem Classes.same (a : Classes T A₀) {i j : Fin s}
    (p : Related T α₀ (A₀ i)) (q : Related T α₀ (A₀ j)) : i = j :=
  a.unique i j (p.symm.trans q)

theorem Classes.group (a : Classes T A₀) :
    ∃ G : FinGroup s, Related T id (A₀ G.one) ∧
      ∀ i j, Related T (fun x => A₀ i (A₀ j x)) (A₀ (G.mul i j)) := by
  obtain ⟨o,u⟩ := a.hit _ (Readings.id_auto T)
  let law (i j k) := Related T (fun x => A₀ i (A₀ j x)) (A₀ k)
  obtain ⟨m,e⟩ := CosetWords.finite_selection
    (fun i (f : Fin s → Fin s) => ∀ j, law i j (f j))
    (fun i => CosetWords.finite_selection (law i) (fun j =>
      a.hit _ (Readings.comp (a.auto i) (a.auto j))))
  have refl (i) := Related.refl T (A₀ i)
  have prod (i j) : Related T (fun x => A₀ i (A₀ j x)) (A₀ (m i j)) := e _ _
  have assoc (i j k) : m (m i j) k = m i (m j k) :=
    a.same (((prod i j).comp (refl k) (a.auto _)).trans (prod _ _))
      (((refl i).comp (prod j k) (a.auto _)).trans (prod _ _))
  have right (i) : m i o = i :=
    a.same (((refl i).comp u (a.auto i)).trans (prod _ _)) (refl i)
  have left (i) : m o i = i :=
    a.same ((u.comp (refl i) (a.auto o)).trans (prod _ _)) (refl i)
  have existsInv (i) : ∃ j, m i j = o ∧ m j i = o := by
    obtain ⟨g,t,p,q⟩ := Readings.reverse (a.auto i)
    obtain ⟨j,f⟩ := a.hit g t
    refine ⟨j,?_,?_⟩
    · exact a.same (((refl i).comp f (a.auto _)).trans (prod i j))
        ((Related.eq q).trans u)
    exact a.same ((f.comp (refl i) (a.auto _)).trans (prod j i))
      ((Related.eq p).trans u)
  obtain ⟨inv,h⟩ := CosetWords.finite_selection (fun i j => m i j = o ∧ m j i = o) existsInv
  exact ⟨⟨m,o,inv,assoc,right,left,fun i => (h i).1,fun i => (h i).2⟩,u,prod⟩

def iterate (f : Fin m → Fin m) : Nat → Fin m → Fin m
  | 0 => id
  | j+1 => fun x => iterate f j (f x)

def Exponent (T : FinGroup m) (s : Nat) :=
  ∀ f, Auto T f → Related T (iterate f s) id

theorem Classes.exponent (a : Classes T A₀) : Exponent T s := by
  obtain ⟨G,u,p⟩ := a.group
  intro f h
  obtain ⟨i,e⟩ := a.hit f h
  have step (k) : Related T (iterate f k) (A₀ (gp G i k)) := by
    induction k with
    | zero => exact u
    | succ k ih => exact (ih.comp e (a.auto _)).trans (p _ _)
  have b := step s
  rw [Mixed.period] at b
  exact b.trans u.symm

theorem exponent {a : Fin k → Fin m → Fin m} (cover : Covers T a) :
    ∃ s, 0 < s ∧ s ≤ k ∧ Exponent T s := by
  obtain ⟨s,ps,le,_,h⟩ := classes cover
  exact ⟨s,ps,le,h.exponent⟩

section

/-! ## A correction instance with actual orbit coordinates -/

set_option genInjectivity false in
structure World (d : Nat) (T : FinGroup m) (Y : Fin a → Fin m) (p : Nat) where
  D : OrbitData 3 d T Y
  H : Fin D.n → Prop
  π : Fin d → Fin D.n → Fin m
  coord : OrbitAction.Coordinates D.G H T π
  law : OrbitAction.Realizes D.G H T π D.A D.σ
  K : Fin D.n
  step : D.S jump = D.G.mul (gp D.G K p) (D.S plain)
  dest : Destinations D.A K p
  change : H (undo D.G (D.S left) (D.S plain))

namespace World
variable (X : World d T Y p)

def project := X.π X.D.origin
def frame (g) := EdgeRead.frame X.D.A X.D.σ g X.D.origin
def photo (g) := X.D.book.view g X.D.origin
def path (w) := evalPositive X.D.G X.D.S w
def ref (w) := evalPositive X.D.G (base (X.D.S plain) X.D.S) w
def invChange := undo X.D.G (X.D.S left) (X.D.S plain)
def startChange := first X.D.G (X.D.S left) X.K (X.D.S plain)
def targetValue (w n) := correction X.D.G (X.D.S left) X.K (X.D.S plain) (X.ref w) (X.path w) n

theorem normal : CoreNormal X.D.G X.H := by
  intro g x
  refine ⟨fun h => ?_,X.coord.normal.stable _ trivial _⟩
  have u := X.coord.normal.stable (X.D.G.inv g) trivial _ h
  rw [← conjugate_mul,X.D.G.inv_mul,conjugate_one] at u
  exact u

theorem point : Point X.D.G X.H T X.project :=
  ⟨X.coord.normal.group,X.normal,fun _ _ a b => (X.coord.onto _).mul _ _ a b⟩

theorem auto (g) : Auto T (X.frame g) := EdgeRead.frame_auto X.D.book.wreath _ _

theorem acts (g) (z) (hz : X.H z) :
    X.project (conjugate X.D.G g z) = X.frame g (X.π (target X.D.A g X.D.origin) z) :=
  EdgeRead.frame_eq X.law g _ z hz

theorem still {g} (h : X.H g) : target X.D.A g X.D.origin = X.D.origin := by
  apply X.coord.distinct
  intro z hz
  have e := X.acts g z hz
  rw [X.point.conj h z hz] at e
  have b : X.frame g T.one = T.one :=
    (show KernelTests.Hom T T (X.frame g) from (X.auto g).mul).one
  change _ ↔ X.project z = T.one
  constructor
  · intro a
    rw [a,b] at e
    have r := congrArg (conjugate T (T.inv (X.project g))) e
    rw [← conjugate_mul,T.inv_mul,conjugate_one,conjugate_identity] at r
    exact r
  intro a
  apply (X.auto g).inj
  rw [← e,a,conjugate_identity,b]

theorem inner {g} (h : X.H g) (z) : X.frame g z = conjugate T (X.project g) z := by
  obtain ⟨y,hy,rfl⟩ := (X.coord.onto X.D.origin).surj z
  have e := X.acts g y hy
  rw [X.still h,X.point.conj h y hy] at e
  exact e.symm

theorem answer (w n) : X.H (X.targetValue w n) :=
  X.point.group.2.1 _ _ (X.point.first_mem X.change X.K)
    (X.point.tail_mem (X.point.delta_mem X.change w) n)

end World

end

section
variable {D : World d T Y p}

/-! ## Detecting a first return and choosing its conjugator without choice -/

namespace World
variable (X : World d T Y p)

def hit (w t) := target X.D.A (gp X.D.G (X.path w) t) X.D.origin = X.D.origin
def period (w) (i : Fin d) := Trials.Period X.D.A (X.path w) X.D.origin (i.val+1)

theorem has_period (w) : ∃ i, X.period w i := by
  let g := X.path w
  let F := target X.D.A g
  have e (k) : Readings.path F X.D.origin k = Trials.pos X.D.A g X.D.origin k := by
    induction k with
    | zero => exact (Trials.start _ _ _).symm
    | succ k ih => rw [Readings.path,ih,Trials.step]
  obtain ⟨l,h,le,u,dist⟩ := Readings.cycle (target_perm X.D.A g) X.D.origin
  cases l with
  | zero => exact (Nat.lt_irrefl _ h).elim
  | succ l =>
    refine ⟨⟨l,le⟩,h,(e _).symm.trans u,?_⟩
    intro t pt lt eq
    have z := dist ⟨t,lt⟩ ⟨0,h⟩ ((e _).trans eq)
    exact Nat.ne_of_gt pt (congrArg Fin.val z)

theorem unique (w) (i j) (a : X.period w i) (b : X.period w j) : i = j := by
  rcases Nat.lt_trichotomy i.val j.val with l|e|r
  · exact (b.2.2 _ a.1 (Nat.succ_lt_succ l) a.2.1).elim
  · exact Fin.ext e
  exact (a.2.2 _ b.1 (Nat.succ_lt_succ r) b.2.1).elim

theorem iterate_frame {g} (fix : target X.D.A g X.D.origin = X.D.origin) (k z) :
    X.frame (gp X.D.G g k) z = iterate (X.frame g) k z := by
  induction k generalizing z with
  | zero => exact X.D.book.wreath.one _ _
  | succ k ih =>
    unfold frame
    rw [gp,EdgeRead.frame_mul X.D.book.wreath,Trials.repeat_fix fix]
    exact ih _

def matchesAt (g) (b : Fin m) := ∀ z, X.frame g z = conjugate T b z

def decAt (g b) : Decidable (X.matchesAt g b) :=
  Prepare.all_dec (fun z => X.frame g z = conjugate T b z)

def beta (g) := Prepare.scan (fun b => @decide (X.matchesAt g b) (X.decAt g b))
  T.one (Catalog.points m)

theorem conjugator (ex : Exponent T s) {w t} (h : X.hit w t) :
    X.matchesAt (gp X.D.G (X.path w) (t*s)) (X.beta (gp X.D.G (X.path w) (t*s))) := by
  rw [gp_mul]
  let g := gp X.D.G (X.path w) t
  obtain ⟨b,e⟩ := ex (X.frame g) (X.auto g)
  have ok : X.matchesAt (gp X.D.G g s) b := fun z => (X.iterate_frame h _ _).trans (e z)
  let _ := X.decAt (gp X.D.G g s)
  exact Prepare.scanned (X.matchesAt _) _ ok (Catalog.point b)

theorem returns (ex : Exponent T s) {w t} (h : X.hit w t) :
    Inner X.D.G X.H T X.project (gp X.D.G (X.path w) (t*s))
      (X.beta (gp X.D.G (X.path w) (t*s))) := by
  intro z hz
  rw [X.acts _ _ hz,X.conjugator ex h,gp_mul,Trials.repeat_fix h]
  rfl

end World

end

section
variable {D : World d T Y p}
open SWP.Boundary (Visible Follow Frame Table)
open SWP.CosetReader (any)
variable {F₂ F₃ : Ω → Frame d a}

/-! ## Following an edge on a reachable frame only -/

def more (h k : Nat) := h+1+k+1+k

theorem margin (h k) : h ≤ more h k := by
  exact Nat.le_trans (Nat.le_trans (Nat.le_succ h) (Nat.le_add_right _ _))
    (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))

theorem enlarge (a : Visible I h F₂) (le : h ≤ k) : Visible I k F₂ :=
  ⟨fun _ => (a.point _).mono le,fun _ _ => (a.turn _ _).mono le⟩

theorem follow (f : Visible I h F₂) (edge : Edges I h X F)
    (live : ∀ ω, (X ω).live (F₂ ω).point) (law : ∀ ω, Follow (F ω) (F₂ ω) (F₃ ω))
    (size : d ≤ 2^k) (few : a ≤ 2^k) : Visible I (more h k) F₃ := by
  constructor
  · intro j
    have b := any (F:=fun i ω => (F₂ ω).point = i ∧
      (X ω).live i ∧ (F ω).toPoint i = j) size
      (fun i => (f.point i).both (edge.point i j))
    apply (b.mono (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))).congr
    intro ω
    rw [(law ω).1]
    exact ⟨fun ⟨i,t,_,h⟩ => by rw [t,h],fun h => ⟨_,rfl,live _,h⟩⟩
  intro z y
  have b (u : Fin a) := any (F:=fun i ω => (F₂ ω).point = i ∧
      (X ω).live i ∧ (F ω).turn i z = u) size
    (fun i => (f.point i).both (edge.turn i z u))
  have l : h ≤ h+1+k := Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
  have q := any (F:=fun u ω => (∃ i, (F₂ ω).point = i ∧
      (X ω).live i ∧ (F ω).turn i z = u) ∧ (F₂ ω).turn u = y) few
    (fun u => (b u).both ((f.turn u y).mono l))
  apply q.congr
  intro ω
  rw [(law ω).2]
  exact ⟨fun ⟨u,⟨i,t,_,r⟩,e⟩ => by rw [t,r,e],fun e => ⟨_,⟨_,rfl,live _,rfl⟩,e⟩⟩

theorem relative (f : Visible I h F₂) (g : Visible I h F₃) (few : a ≤ 2^k) (i j) :
    Wire I (h+1+k) (fun ω => ∃ u, (F₂ ω).turn u = i ∧ (F₃ ω).turn u = j) :=
  any (F:=fun u ω => (F₂ ω).turn u = i ∧ (F₃ ω).turn u = j) few
    (fun u => (f.turn u i).both (g.turn u j))

theorem full (a : Known I h F) (X : Ω → OrbitData c d T Y)
    (w : ∀ i, Wire I h (fun ω => (X ω).live i)) :
    Edges I (h+1) X F :=
  ⟨fun i j => (w i).both (a.point i j),fun i y z => (w i).both (a.turn i y z)⟩

end

end SWP.Erase
