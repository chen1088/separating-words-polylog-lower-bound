import SWP.S08OrbitComparisons.Branches.TailReadPlan

/-! # Only accessible points are required in the correction tour -/

namespace SWP.TailRead
open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.EdgeRead (target target_one target_mul arrows)
open SWP.Affine (gp gp_one)
open SWP.Boundary (Stops Read)
open SWP.Transport (Universal Reach)
open SWP.CosetReader (Wire)
variable {a b c d e f h k l m n p q r s t u v C K H N R : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {A : Action G d} {Y : Fin a → Fin m} {g z : Fin n} {ι Ω Θ : Type}
  {I : Ω → ι → Bool} {i j : Int} {x y : Fin d} {Z : PositiveWord b} {w : PositiveWord c}
open SWP.AltInvert (Dictionary expand)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (Mobile)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps}
  {req : Fin N → ∀ x, Fin (O x).m}
open SWP.Prepare (atTime)
open SWP.ControlGate (Board Place Values)
open SWP.Interval (move power)
open SWP.Extract (pack)
variable {Γ : Board O q N} {D : Gain.Pair l N}
variable {letters : Θ → Dictionary b c} {B₀ : PositiveWord b} {s₀ : Stops w}

section

set_option genInjectivity false in
structure OrbitData (c d : Nat) (T : FinGroup m) (Y : Fin a → Fin m) where
  n : Nat
  G : FinGroup n
  A : Action G d
  σ : Fin n → Fin d → Fin m → Fin m
  book : Boundary.Book A σ T Y
  S : Fin c → Fin n
  origin : Fin d

namespace OrbitData
variable (X : OrbitData c d T Y)

def live (i) := Reach (arrows X.A X.S) X.origin i

def view (w) := X.book.view (evalPositive X.G X.S w) X.origin

def front (s : Stops w) (i) := X.view (s.left i)

def endAt (s : Stops w) (i) := X.view (After s i)

def table (u) := X.book.table (X.S u)

def back (u) := X.book.table (X.G.inv (X.S u))

theorem step (s : Stops w) (i) :
    Boundary.Follow (X.table (s.label i)) (X.front s i) (X.endAt s i) := by
  rw [endAt,After,view,word_eval_append,
    show evalPositive X.G X.S [s.label i] = X.S (s.label i) from X.G.mul_one _]
  exact X.book.follow _ _ _

theorem prefix_live (s : Stops w) (i) : X.live (X.front s i).point := by
  change Reach _ _ (target X.A (evalPositive X.G X.S (s.left i)) X.origin)
  rw [Boundary.run]
  exact Transport.reachable _ _ _

theorem cover (s : Stops w) (tour : Universal K w) (le : d ≤ K) (h : X.live x) (u) :
    ∃ i, s.label i = u ∧ (X.front s i).point = x :=
  s.cover tour le h u

theorem closed (u i) : X.live ((X.table u).toPoint i) ↔ X.live i :=
  ⟨Reach.back u,Reach.step u⟩

theorem closed_inv (u i) : X.live ((X.back u).toPoint i) ↔ X.live i := by
  have h := X.closed u ((X.back u).toPoint i)
  have e : (X.table u).toPoint ((X.back u).toPoint i) = i := (X.book.inverse (X.S u)).2.1 _
  rw [e] at h
  exact h.symm

theorem active_power (g : Fin X.n)
    (h : ∀ i, X.live (target X.A g i) ↔ X.live i) (j i) :
    X.live (Trials.pos X.A g i j) ↔ X.live i := by
  induction j with
  | zero => rw [Trials.start]
  | succ j ih => rw [Trials.step]; exact (h _).trans ih

theorem extends_to {u v : Fin c} {g : Fin X.n}
    (e : X.S u = X.G.mul (gp X.G g p) (X.S v))
    (h : Destinations X.A g p) (i) :
    (X.live (target X.A g i) ↔ X.live i) ∧
      (X.live (target X.A (X.G.inv g) i) ↔ X.live i) := by
  have main (x) : X.live (target X.A g x) ↔ X.live x := by
    have step (i) : X.live (target X.A (gp X.G g p) i) ↔ X.live i := by
      have a : X.live (target X.A (X.S u) i) ↔ X.live i := X.closed u i
      rw [e,target_mul] at a
      exact (X.closed v _).symm.trans a
    obtain ⟨t,_,_,eq⟩ := h x
    rw [← eq]
    exact X.active_power _ step _ _
  have b := main (target X.A (X.G.inv g) i)
  rw [← target_mul,X.G.inv_mul,target_one] at b
  exact ⟨main i,b.symm⟩

end OrbitData

end

section
variable {X : Ω → OrbitData c d T Y} {F : Ω → Boundary.Table d a}

/-! ## Testing every visited point and probe, in the two directions -/

structure Edges (I : Ω → ι → Bool) (h : Nat) (X : Ω → OrbitData c d T Y)
    (F : Ω → Boundary.Table d a) : Prop where
  point : ∀ i j, Wire I h (fun x => (X x).live i ∧ (F x).toPoint i = j)
  turn : ∀ i z y, Wire I h (fun x => (X x).live i ∧ (F x).turn i z = y)

theorem Edges.mono (a : Edges I h X F) (le : h ≤ k) : Edges I k X F :=
  ⟨fun i j => (a.point i j).mono le,fun i z y => (a.turn i z y).mono le⟩

theorem invert (u : Fin c) (a : Edges I h X (fun x => (X x).table u)) (size : d ≤ 2^k) :
    Edges I (h+1+k) X (fun x => (X x).back u) := by
  have inv (x) : Boundary.Inverse ((X x).table u) ((X x).back u) :=
    (X x).book.inverse _
  have dest (x i j) : ((X x).live i ∧ ((X x).table u).toPoint i = j) ↔
      ((X x).live j ∧ ((X x).back u).toPoint j = i) := by
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨((X x).closed _ _).mpr h,(inv x).1.1 _⟩
    rintro ⟨h,rfl⟩
    exact ⟨((X x).closed_inv _ _).mpr h,(inv x).2.1 _⟩
  constructor
  · intro j i
    exact ((a.point i j).congr (fun x => dest x i j)).mono
      (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
  intro j z y
  have t := CosetReader.any (F:=fun i x => ((X x).live i ∧ ((X x).table u).toPoint i = j) ∧
      ((X x).live i ∧ ((X x).table u).turn i y = z)) size
    (fun i => (a.point i j).both (a.turn i y z))
  apply t.congr
  intro x
  constructor
  · rintro ⟨i,p,_,e⟩
    exact ⟨((dest x i j).mp p).1,(inv x).probe.mpr ⟨i,p.2,e⟩⟩
  rintro ⟨h,e⟩
  obtain ⟨i,rfl,a⟩ := (inv x).probe.mp e
  have v := ((X x).closed _ _).mp h
  exact ⟨i,⟨v,rfl⟩,v,a⟩

theorem decode (s : Stops w) (tour : Universal K w) (le : d ≤ K)
    (left : ∀ t, Boundary.Visible I h (fun x => (X x).front s t))
    (right : ∀ t, Boundary.Visible I h (fun x => (X x).endAt s t))
    (few : a ≤ 2^k) (short : w.length ≤ 2^k) (u) :
    Edges I (Boundary.forward h k) X (fun x => (X x).table u) := by
  have up : h ≤ h+1+k := Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
  have src (t i) := ((left t).point i).mono up
  constructor
  · intro i j
    have v := CosetReader.any (F:=fun t x => s.label t = u ∧
        ((X x).front s t).point = i ∧ ((X x).endAt s t).point = j)
      short (fun t => (Wire.constant _ _ (s.label t = u)).both
        ((src t i).both (((right t).point j).mono up)))
    apply v.congr
    intro x
    constructor
    · rintro ⟨t,rfl,rfl,rfl⟩
      exact ⟨(X x).prefix_live s t,((X x).step s t).1.symm⟩
    rintro ⟨h,e⟩
    obtain ⟨t,rfl,rfl⟩ := (X x).cover s tour le h u
    exact ⟨t,rfl,rfl,((X x).step s t).1.trans e⟩
  intro i z y
  have same (t) := CosetReader.any (F:=fun a x =>
      ((X x).front s t).turn y = a ∧ ((X x).endAt s t).turn z = a)
    few (fun a => ((left t).turn y a).both ((right t).turn z a))
  have v := CosetReader.any (F:=fun t x => s.label t = u ∧
      ((X x).front s t).point = i ∧ ∃ a, ((X x).front s t).turn y = a ∧
        ((X x).endAt s t).turn z = a)
    short (fun t => (Wire.constant _ _ (s.label t = u)).both ((src t i).both (same t)))
  apply v.congr
  intro x
  constructor
  · rintro ⟨t,rfl,rfl,e⟩
    exact ⟨(X x).prefix_live s t,(((X x).step s t).turn _ _).mpr e⟩
  rintro ⟨h,e⟩
  obtain ⟨t,rfl,rfl⟩ := (X x).cover s tour le h u
  exact ⟨t,rfl,rfl,(((X x).step s t).turn _ _).mp e⟩

end

section
variable {X : Ω → OrbitData c d T Y} {F : Ω → Boundary.Table d a}
variable {R₁ : Plan Γ S U Θ w.length} {f₀ : Values O} {place : Place O T}

/-! ## The end of the previous virtual tour supplies the initial boundary -/

def readAt (G : FinGroup n) (O : Fin r → Orbit G steps) (S : Fin b → Fin n)
    (letters : Θ → Dictionary b c) (w : PositiveWord c) (f : Values O) (i : Int)
    (u : PositiveWord c) (θ : Θ) :=
  TwoEnds.moved O (G.mul (power G (evalPositive G S (expand (letters θ) w)) i)
    (evalPositive G S (expand (letters θ) u))) f

theorem once (h : ControlGate.Supplied Γ f₀) (R : Plan Γ S U Θ l) (a : Fin l) (i : Int) :
    R.Written 1 (fun θ => TwoEnds.moved O
      (G.mul (power G (evalPositive G S (R.ref θ)) i) (R.go θ a)) f₀) := by
  obtain ⟨u,mob,e⟩ := h
  refine ⟨[(pack a u,i,true)],?_,Nat.le_refl _,?_⟩
  · intro t h
    cases h with
    | head =>
      change Mobile Γ.Z Γ.A Γ.req Γ.span (R.index.right (pack a u))
      rw [R.index.snd]
      exact mob
    | tail _ h => exact (nomatch h)
  intro θ x top
  let p := (O x).ψ
  let z := evalPositive G S (R.ref θ)
  have img : p (power G z i) = power (O x).A (p z) i := by
    unfold p
    cases i with
    | ofNat t => exact Successive.epi_power (O x).node.action _ _
    | negSucc t =>
      rw [power,power,(O x).node.action.inv,Successive.epi_power (O x).node.action]
  change (O x).A.mul (atTime (O x).A (p z) i
    (TwoEnds.rows O Γ.req R.index (R.go θ) (pack a u) x)) (O x).A.one =
    conjugate (O x).A (p (G.mul (power G z i) (R.go θ a))) (f₀ x)
  have hm : p (G.mul (power G z i) (R.go θ a)) =
      (O x).A.mul (p (power G z i)) (p (R.go θ a)) := (O x).node.action.map_mul _ _
  rw [(O x).A.mul_one,TwoEnds.row,TwoEnds.moved,e x top,hm,img,conjugate_mul]
  rfl

theorem after (a : Situated R₁ letters s₀ B₀) (h : ControlGate.Supplied Γ f₀) (j i) :
    R₁.Written 1 (readAt G O S letters w f₀ i (After s₀ j)) := by
  obtain ⟨u,b,c,d⟩ := once h R₁ j i
  refine ⟨u,b,c,?_⟩
  intro θ x top
  rw [d θ x top]
  dsimp only
  rw [a.1,a.2.1]
  rfl

theorem ending {u₁ : PositiveWord c} (p : TwoEnds.Prefix u₁ w) (s : Stops w) :
    u₁ = [] ∨ ∃ j, After s j = u₁ := by
  have split (u : PositiveWord c) : u = [] ∨ ∃ v t, u = v ++ [t] := by
    induction u with
    | nil => exact .inl rfl
    | cons i u ih =>
      rcases ih with e|⟨v,t,e⟩
      · rw [e]; exact .inr ⟨[],i,rfl⟩
      rw [e]
      exact .inr ⟨i::v,t,rfl⟩
  rcases split u₁ with e | ⟨v,t,e⟩
  · exact .inl e
  obtain ⟨z,h⟩ := p
  rw [e,Transport.assoc] at h
  obtain ⟨i,b,c⟩ := s.covers v t z h
  exact .inr ⟨i,by rw [After,b,c,e]⟩

def prev : Int → Int
  | .ofNat 0 => .negSucc 0
  | .ofNat (n+1) => .ofNat n
  | .negSucc n => .negSucc (n+1)

theorem prior (i : Int) : move (prev i) 1 = i := by
  cases i with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem previous (G : FinGroup n) (g : Fin n) (i : Int) :
    G.mul (power G g (prev i)) g = power G g i := by
  have e := Mixed.power_move G g (prev i) 1
  rw [prior,gp_one] at e
  exact e.symm

theorem present {u : PositiveWord c} (a : Situated R₁ letters s₀ B₀)
    (h : ControlGate.Supplied Γ f₀) (nonempty : w ≠ []) (pre : TwoEnds.Prefix u w) (i) :
    R₁.Written 1 (readAt G O S letters w f₀ i u) := by
  rcases ending pre s₀ with rfl | ⟨j,rfl⟩
  · obtain ⟨j,e⟩ := (ending (u₁:=w) ⟨[],(Transport.tail _).symm⟩ s₀).resolve_left nonempty
    have b := after a h j (prev i)
    rw [e] at b
    obtain ⟨v,m,n,t⟩ := b
    refine ⟨_,m,n,?_⟩
    intro θ x top
    rw [t θ x top,readAt,readAt,previous]
    change _ = TwoEnds.moved O (G.mul _ G.one) _ _
    rw [G.mul_one]
  exact after a h j i

/-! ## Reading all accessible edges from a finite set of prefix queries -/

abbrev Pin (w : PositiveWord c) (a d : Nat) :=
  Fin (w.length+1) × Fin d × Fin a × Fin a

def view (X : Ω → OrbitData c d T Y) (s : Stops w) (i x) :=
  (X x).view (TwoEnds.trace s i)

def bits (X : Ω → OrbitData c d T Y) (s : Stops w) (x : Ω) (i : Pin w a d) :=
  decide ((view X s i.1 x).read T Y i.2.1 i.2.2.1 = Y i.2.2.2)

theorem wire {u : PositiveWord c} (X : Ω → OrbitData c d T Y) (s : Stops w)
    (pre : TwoEnds.Prefix u w) : Read (bits X s) 0 T Y (fun x => (X x).view u) := by
  obtain ⟨i,rfl⟩ := TwoEnds.listed s pre
  intro j t v
  apply (Wire.bit (bits X s) (i,j,t,v)).congr
  exact fun _ => ⟨fun h => of_decide_eq_true h,fun h => decide_eq_true h⟩

theorem tables (X : Ω → OrbitData c d T Y) (s : Stops w)
    (tour : Universal K w) (le : d ≤ K) (size : d ≤ 2^k) (few : a ≤ 2^k)
    (short : w.length ≤ 2^k) (simple : SimpleQuotients.NonabelianSimple T)
    (data : Mixed.Data T Y C) (u) :
    Edges (bits X s) (Boundary.depth 0 k) X (fun x => (X x).table u) ∧
      Edges (bits X s) (Boundary.depth 0 k) X (fun x => (X x).back u) := by
  obtain ⟨_,live⟩ := Boundary.live simple data
  have v := decode (X:=X) s tour le
    (fun t => (wire X s (TwoEnds.stops s t).1).visible live data.distinct few size)
    (fun t => (wire X s (TwoEnds.stops s t).2).visible live data.distinct few size)
    few short u
  exact ⟨v.mono (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)),invert u v size⟩

theorem nonempty (p : Universal K w) (pk : 0 < K) (u : Fin c) : w ≠ [] := by
  let T : Transport.Table c 1 := fun _ i => i
  let z : Fin 1 := ⟨0,by decide⟩
  obtain ⟨a,b,e,_⟩ := p 1 T pk (fun _ _ _ h => h) z z .start u
  intro h
  rw [h] at e
  cases a <;> exact (nomatch e)

/-! ## Projecting actual transported inputs to a specified frame -/

def atFrame (X : OrbitData c d T Y) (w : PositiveWord c) (i : Int)
    (u : PositiveWord c) :=
  X.book.view (X.G.mul (power X.G (evalPositive X.G X.S w) i)
    (evalPositive X.G X.S u)) X.origin

theorem initial (X : OrbitData c d T Y) (w u) : atFrame X w 0 u = X.view u := by
  unfold atFrame
  rw [show power X.G _ 0 = X.G.one from rfl,X.G.one_mul]
  rfl

theorem hom_power {F : Fin n → Fin m} (h : KernelTests.Hom G T F) (g i) :
    F (power G g i) = power T (F g) i := by
  have p (t) : F (gp G g t) = gp T (F g) t := by
    induction t with
    | zero => exact h.one
    | succ t ih => rw [gp,gp,h _ _,ih]
  cases i with
  | ofNat t => exact p t
  | negSucc t => rw [power,power,h.inv,p]

theorem maps {F : Fin n → Fin m} (h : KernelTests.Hom G T F)
    (U : Dictionary b c) {D : Fin c → Fin m}
    (on : ∀ i, F (evalPositive G S (U i)) = D i) (w) :
    F (evalPositive G S (expand U w)) = evalPositive T D w := by
  induction w with
  | nil => exact h.one
  | cons i w ih =>
    rw [expand,word_eval_append,h _ _,on,ih]
    rfl

def Linked (X : OrbitData c d T Y) (O : Fin r → Orbit G steps)
    (S : Fin b → Fin n) (U : Dictionary b c) (x : Fin r) (place : Place O T)
    (j : Fin d) (z : Fin a) (f : Values O) :=
  (∀ y, place.put x y = (O x).A.one) ∨
    ∃ φ : Fin n → Fin X.n, ∃ π : Fin d → Fin X.n → Fin m, ∃ H : Fin X.n → Prop,
      ∃ ψ : Fin X.n → Fin (O x).m, ∃ v,
      KernelTests.Hom G X.G φ ∧ KernelTests.Hom X.G (O x).A ψ ∧ (∀ g, ψ (φ g) = (O x).ψ g) ∧
      (∀ i, φ (evalPositive G S (U i)) = X.S i) ∧
      CoreNormal X.G H ∧ OrbitAction.Realizes X.G H T π X.A X.σ ∧
      H v ∧ ψ v = f x ∧ (∀ i, π i v = ReadingShift.singleton T j (Y z) i) ∧
      ∀ a, H a → ∀ y, conjugate (O x).A (ψ a) (place.put x y) =
        place.put x (conjugate T (π X.origin a) y)

theorem Linked.read {D : OrbitData c d T Y} {θ : Θ} {u : PositiveWord c}
    {o : Fin r} {j : Fin d} {z : Fin a}
    (a : Linked D O S (letters θ) o place j z f₀) (w i y) :
    conjugate (O o).A (readAt G O S letters w f₀ i u θ o) (place.put o y) =
      place.put o (conjugate T ((atFrame D w i u).read T Y j z) y) := by
  rcases a with off | ⟨φ,π,H,ψ,v,hom,p,onto,on,normal,law,hv,h,e,projection⟩
  · rw [off,off,conjugate_identity]
  let g := G.mul (power G (evalPositive G S (expand (letters θ) w)) i)
    (evalPositive G S (expand (letters θ) u))
  have r : π D.origin (conjugate D.G (φ g) v) = (atFrame D w i u).read T Y j z := by
    unfold g
    rw [D.book.read law hv e,hom _ _,hom_power hom,
      maps hom _ on w,maps hom _ on u]
    rfl
  change conjugate _ (conjugate _ ((O o).ψ g) (f₀ o)) _ = _
  rw [← h,← onto,← p.conj,projection _ ((normal _ _).mpr hv),r]

end

end SWP.TailRead
