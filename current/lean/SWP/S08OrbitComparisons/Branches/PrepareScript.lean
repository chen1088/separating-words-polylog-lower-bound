import SWP.S08OrbitComparisons.Branches.PrepareTime

/-! # One reference length for all bounded signed scripts at either end -/

namespace SWP.Prepare
open SWP.PositiveWalk SWP.Counting
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Keys Variant Selection)
open SWP.LastTree (Family Top Response Solution)
open SWP.Earlier (Orbit Prior)
open SWP.Schedule (Step)
open SWP.Interval (move)
open SWP.ReadingShift (Automorphism singleton Vector)
open SWP.ReadingInterval (product)
open SWP.WordMerge (copies)
variable {a b c d e f h l m n p q r s t u v w K H L N Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {Z : Keys O q} {x y : Fin r}
  {A sel : Fin q → Prop} {U : Dictionary 2 b} {P V : PositiveWord b} {g z : Fin n} {i j : Int}
  {req : Fin N → ∀ x, Fin (O x).m}

section

abbrev Token (N : Nat) := Fin N × Int × Bool
abbrev Script (N : Nat) := List (Token N)

def instruction (G : FinGroup n) (g : Fin n) (f : Fin N → Fin n) (u : Token N) :=
  sign G u.2.2 (atTime G g u.2.1 (f u.1))

def compute (G : FinGroup n) (g : Fin n) (f : Fin N → Fin n) : Script N → Fin n
  | [] => G.one
  | t::rest => G.mul (instruction G g f t) (compute G g f rest)

def answer (O : Fin r → Orbit G steps) (req : Fin N → ∀ x, Fin (O x).m)
    (g : Fin n) (w : Script N) :=
  fun x => compute (O x).A ((O x).ψ g) (fun u => req u x) w

def Valid (Z : Keys O q) (A : Fin q → Prop) (req : Fin N → ∀ x, Fin (O x).m)
    (H : Nat) (w : Script N) := ∀ t ∈ w, Mobile Z A req H t.1

variable {w₀ : Script N}

theorem play (sol : Solution S U Z A req V) (ok : Valid Z A req H w₀)
    (i : Int) :
    ∃ P, Block Z A S V i (w₀.length*H) P (answer O req (evalPositive G S V) w₀) := by
  induction w₀ generalizing i with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact ⟨_,idle Z A S V i 0⟩
  | cons t w ih =>
    obtain ⟨P,a⟩ := (ok t (.head _)).emit sol (Nat.le_refl H) i t.2.1 t.2.2
    obtain ⟨Q,b⟩ := ih (fun u h => ok u (.tail _ h)) (move i H)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact ⟨_,a.seq b⟩

theorem pad (sol : Solution S U Z A req V) (ok : Valid Z A req H w₀) (len : w₀.length ≤ L)
    (i : Int) : ∃ P, Block Z A S V i (L*H) P (answer O req (evalPositive G S V) w₀) := by
  obtain ⟨P,p⟩ := play sol ok i
  obtain ⟨m,e⟩ := SWP.gap (Nat.mul_le_mul_right H len)
  rw [← e]
  refine ⟨_,(p.seq (idle Z A S V _ m)).map ?_⟩
  exact fun x _ => (O x).A.mul_one _

def Identity (Z : Keys O q) (A : Fin q → Prop) (req : Fin N → ∀ x, Fin (O x).m) :=
  ∃ t, ∀ x, Top Z A (Z.key x) → req t x = (O x).A.one

def copiesFor (H L : Nat) := 1+L*H

theorem realize (sol : Solution S U Z A req V) (unit : Identity Z A req)
    (ok : Valid Z A req H w₀) (len : w₀.length ≤ L) (side : End) :
    ∃ P, Variant U P (copies V (copiesFor H L)) ∧
      Response Z A (Top Z A) (answer O req (evalPositive G S V) w₀)
        (compareAt G S P (copies V (copiesFor H L)) side) := by
  let i := beginAt side (copiesFor H L)
  obtain ⟨t,e⟩ := unit
  obtain ⟨P,distinct₀,a⟩ := request sol i t
  obtain ⟨Q,b⟩ := pad sol ok len (move i 1)
  refine ⟨P++Q,?_,?_⟩
  · rw [copiesFor,block]
    exact distinct distinct₀ b.balance
  rw [← collect]
  apply again (a.seq b).reads
  intro x h
  unfold combine virtual
  rw [e _ h,atTime,conjugate_identity,(O x).A.one_mul]

end

section
open Schedule (term)
variable {o : Orbit G steps}

/-! ## Finite selection of representatives for each product tuple -/

abbrev Tuple (o : Orbit G steps) := ReadingShift.Vector o.node.d o.node.b

def Presents (o : Orbit G steps) (v : Tuple o) (z : Fin o.m) :=
  ∃ h, term G steps o.level h ∧ o.ψ h = z ∧ ∀ i, o.node.π i h = v i

def all_dec (P : Fin n → Prop) [DecidablePred P] : Decidable (∀ i, P i) :=
  match Counting.existsDec (fun i => ¬P i) with
  | .isTrue p => .isFalse (fun h => p.elim (fun i r => r (h i)))
  | .isFalse q => .isTrue (fun i => (Decidable.em (P i)).elim id
      (fun a => (q ⟨i,a⟩).elim))

def scan (f : Fin n → Bool) (a : Fin n) : List (Fin n) → Fin n
  | [] => a
  | i::s => if f i then i else scan f a s

theorem scanned (P : Fin n → Prop) [DecidablePred P] (a : Fin n) {j : Fin n}
    (p : P j) {s : List (Fin n)} (h : j ∈ s) : P (scan (fun x => decide (P x)) a s) := by
  induction s with
  | nil => exact (nomatch h)
  | cons i s ih =>
    rw [scan]
    by_cases d : P i
    · rw [ite_eq_left (decide_eq_true d)]; exact d
    rw [ite_eq_right (fun e => d (of_decide_eq_true e))]
    cases h with
    | head => exact (d p).elim
    | tail _ m => exact ih m

theorem lift_all (o : Orbit G steps) :
    ∃ f : Tuple o → Fin n, ∀ v, term G steps o.level (f v) ∧
      ∀ i, o.node.π i (f v) = v i := by
  let P (v : Tuple o) (h) := term G steps o.level h ∧ ∀ i, o.node.π i h = v i
  let dec : ∀ v, DecidablePred (P v) := fun v h =>
    letI := all_dec (fun i => o.node.π i h = v i)
    show Decidable (term G steps o.level h ∧ ∀ i, o.node.π i h = v i) from inferInstance
  refine ⟨fun v => scan (fun x => decide (P v x)) G.one (Catalog.points n),?_⟩
  intro v
  obtain ⟨h,p⟩ := o.node.coord.joint v
  exact scanned (P v) _ p (Catalog.point h)

variable {v₀ v₁ : Tuple o} {z₀ z₁ : Fin o.m}

theorem Presents.mul (p : Presents o v₀ z₀) (q : Presents o v₁ z₁) :
    Presents o (fun i => o.node.T.mul (v₀ i) (v₁ i)) (o.A.mul z₀ z₁) := by
  obtain ⟨a,x,rfl,f⟩ := p
  obtain ⟨b,y,rfl,h⟩ := q
  refine ⟨G.mul a b,o.node.coord.normal.group.2.1 _ _ x y,
    o.node.action.map_mul _ _,?_⟩
  intro i
  rw [(o.node.coord.onto i).mul _ _ x y,f,h]

theorem Presents.inv (p : Presents o v₀ z₀) :
    Presents o (fun j => o.node.T.inv (v₀ j)) (o.A.inv z₀) := by
  obtain ⟨a,x,rfl,f⟩ := p
  refine ⟨G.inv a,o.node.coord.normal.group.2.2 _ x,o.node.action.inv _,?_⟩
  intro i
  have hom : Section.Hom G (term G steps o.level) o.node.T (o.node.π i) :=
    (o.node.coord.onto i).mul
  rw [hom.inv o.node.coord.normal.group x,f]

end

section
open Schedule (term)
variable {o : Orbit G steps} {v₀ v₁ : Tuple o} {z₀ z₁ : Fin o.m}

/-! ## Coordinate equality and the kernel of the actual orbit action -/

theorem Presents.trivial (p : Presents o v₀ z₀) : z₀ = o.A.one ↔ ∀ i, v₀ i = o.node.T.one := by
  obtain ⟨x,hx,rfl,f⟩ := p
  have hom (i) : Section.Hom G (term G steps o.level) o.node.T (o.node.π i) :=
    (o.node.coord.onto i).mul
  constructor
  · intro e i
    rw [← f]
    apply Mixed.center o.node.coord.simple
    intro z
    obtain ⟨y,hy,rfl⟩ := (o.node.coord.onto i).surj z
    rw [← (hom i).conj o.node.coord.normal.group hx hy]
    exact (o.node.kernel x).mp e i y hy
  intro e
  apply (o.node.kernel x).mpr
  intro i y hy
  rw [(hom i).conj o.node.coord.normal.group hx hy,f,e,conjugate_one]

theorem Presents.equivalent (p : Presents o v₀ z₀) (q : Presents o v₁ z₁) :
    z₀ = z₁ ↔ ∀ i, v₀ i = v₁ i := by
  have h := (p.mul q.inv).trivial
  constructor
  · intro e i
    exact (SimpleQuotients.ratio_one _ _ _).mp (h.mp ((SimpleQuotients.ratio_one _ _ _).mpr e) i)
  intro e
  exact (SimpleQuotients.ratio_one _ _ _).mp (h.mpr (fun i => (SimpleQuotients.ratio_one _ _ _).mpr (e i)))

/-- Construct the base embedding and transport on the entire labelled product. -/
theorem transport (o : Orbit G steps) :
    ∃ put : Tuple o → Fin o.m, ∃ act : Fin o.m → Tuple o → Tuple o,
      (∀ v, Presents o v (put v)) ∧ ∀ g v, Presents o (act g v) (conjugate o.A g (put v)) := by
  obtain ⟨f,h⟩ := lift_all o
  obtain ⟨a,ha⟩ := CosetWords.finite_selection (fun z x => o.ψ x = z) o.node.action.onto
  let put (v) := o.ψ (f v)
  let act (g v i) := o.node.π i (conjugate G (a g) (f v))
  refine ⟨put,act,fun v => ⟨f v,(h v).1,rfl,(h v).2⟩,?_⟩
  intro g v
  refine ⟨conjugate G (a g) (f v),o.node.coord.normal.stable _ trivial _ (h v).1,
    ?_,fun _ => rfl⟩
  rw [o.node.action.conj,ha]

/-! ## The concrete orbit supplies the moving-singleton representation -/

theorem concrete (size : o.node.b ≤ K) (u : Fin o.node.b) :
    ∃ X : View o.A o.node.T K, ∀ z, Presents o (singleton o.node.T u z) (X.entry z) := by
  obtain ⟨put,act,p,h⟩ := transport o
  have same (x y : Tuple o) : (∀ i, x i = y i) → put x = put y :=
    ((p x).equivalent (p y)).mpr
  have one : put (fun _ => o.node.T.one) = o.A.one :=
    (p _).trivial.mpr (fun _ => rfl)
  have mul (x y : Tuple o) : put (fun j => o.node.T.mul (x j) (y j)) = o.A.mul (put x) (put y) :=
    ((p _).equivalent ((p x).mul (p y))).mpr (fun _ => rfl)
  have eq (g x) : put (act g x) = conjugate o.A g (put x) :=
    ((p _).equivalent (h g x)).mpr (fun _ => rfl)
  have comp (g a x) : ∀ i, act (o.A.mul g a) x i = act g (act a x) i := by
    apply ((h _ _).equivalent (h _ _)).mp
    rw [eq,conjugate_mul]
  have unit (x) : ∀ i, act o.A.one x i = x i :=
    ((h _ _).equivalent (p _)).mp (conjugate_one _ _)
  have auto (g) : Automorphism o.node.T (act g) := by
    refine ⟨?_,?_,act (o.A.inv g),?_,?_⟩
    · intro x y
      apply ((h _ _).equivalent ((h g x).mul (h g y))).mp
      rw [mul,conjugate_product]
    · intro x y a
      apply ((h _ _).equivalent (h _ _)).mp
      rw [same x y a]
    · intro x i
      rw [← comp,o.A.mul_inv,unit]
    intro x i
    rw [← comp,o.A.inv_mul,unit]
  exact ⟨⟨o.node.b,size,u,put,same,one,mul,act,auto,comp,eq⟩,fun _ => p _⟩

theorem absent {f : Fin m → Fin n} {D : Fin m → Prop} (pos : 0 < K)
    (h : ∀ z, D z → f z = G.one) : ∃ X : View G T K, Coordinates X f D :=
  ⟨View.disabled _ _ pos,h⟩

end

section
variable {F : FinGroup l} {π : Fin m → Fin l}

/-! ## Move probes through the canonical model isomorphism -/

theorem renamed (X : View G F K) (iso : Readout.Iso T F π) :
    ∃ Y : View G T K, ∀ z, Y.entry z = X.entry (π z) := by
  obtain ⟨r,right⟩ := CosetWords.finite_selection (fun z x => π x = z) iso.1.onto
  let send (v : ReadingShift.Vector m X.d) := fun j => π (v j)
  let read (v : ReadingShift.Vector l X.d) := fun j => r (v j)
  let put (v) := X.put (send v)
  let act (g v) := read (X.act g (send v))
  have undo (v j) : send (read v) j = v j := right _
  have forward (g v j) : send (act g v) j = X.act g (send v) j := undo _ _
  have same (x y : ReadingShift.Vector m X.d) (h : ∀ j, x j = y j) : put x = put y :=
    X.same _ _ (fun j => congrArg π (h j))
  have unit : put (fun _ => T.one) = G.one :=
    (X.same _ _ (fun _ => iso.1.one)).trans X.one
  have product (x y : ReadingShift.Vector m X.d) :
      put (fun j => T.mul (x j) (y j)) = G.mul (put x) (put y) :=
    (X.same _ _ (fun _ => iso.1.map_mul _ _)).trans (X.mul (send x) (send y))
  have eq (g v) : put (act g v) = conjugate G g (put v) :=
    (X.same _ _ (forward g v)).trans (X.equiv _ _)
  have comp (g a v j) : act (G.mul g a) v j = act g (act a v) j := by
    apply iso.2
    change send (act _ _) _ = send (act _ _) _
    rw [forward,X.comp,forward]
    exact ((X.auto g).2.1 _ _ (forward a v) j).symm
  have actOne (v j) : act G.one v j = v j := by
    apply iso.2
    change send (act G.one v) j = send v j
    rw [forward]
    obtain ⟨_,stable,f,back,_⟩ := X.auto G.one
    rw [← stable _ _ (back (send v)),← X.comp,G.one_mul,back]
  have auto (g) : Automorphism T (act g) := by
    obtain ⟨mul,stable,_⟩ := X.auto g
    refine ⟨?_,?_,act (G.inv g),?_,?_⟩
    · intro x y i
      apply iso.2
      rw [iso.1.map_mul]
      change send (act _ _) _ = F.mul (send (act _ _) _) (send (act _ _) _)
      rw [forward,forward,forward,← mul]
      exact stable _ _ (fun j => iso.1.map_mul _ _) _
    · intro x y h j
      exact congrArg r (stable _ _ (fun i => congrArg π (h i)) j)
    · intro x j
      rw [← comp,G.mul_inv,actOne]
    intro x j
    rw [← comp,G.inv_mul,actOne]
  refine ⟨⟨X.d,X.bound,X.u,put,same,unit,product,act,auto,comp,eq⟩,?_⟩
  intro z
  apply X.same
  intro i
  change π (singleton T X.u z i) = singleton F X.u (π z) i
  unfold ReadingShift.singleton
  by_cases e : i = X.u
  · rw [ite_eq_left e,ite_eq_left e]
  rw [ite_eq_right e,ite_eq_right e,iso.1.one]

end

section
variable {Y : Fin a → Fin m} {D : Fin a → Fin m → Prop} {interval : Nat → Nat}

/-! ## The requested variants from 6.20 supply the movable alphabet -/

def Requested (T : FinGroup m) (D : Fin m → Prop) (o : Orbit G steps)
    (f : Fin m → Fin o.m) :=
  (∀ z, D z → f z = o.A.one) ∨
    ∃ π : Fin m → Fin o.node.d, Readout.Iso T o.node.T π ∧ ∃ u : Fin o.node.b,
      ∀ z, D z → Presents o (singleton o.node.T u (π z)) (f z)

theorem Requested.coordinates {o : Orbit G steps} {D : Fin m → Prop}
    {f : Fin m → Fin o.m} (p : Requested T D o f) (pos : 0 < K) (size : o.node.b ≤ K) :
    ∃ X : View o.A T K, Coordinates X f D := by
  rcases p with h | ⟨π,iso,u,a⟩
  · exact absent pos h
  obtain ⟨X,q⟩ := concrete size u
  obtain ⟨Y,eq⟩ := renamed X iso
  refine ⟨Y,fun z hz => ?_⟩
  rw [eq]
  exact ((a z hz).equivalent (q (π z))).mpr (fun _ => rfl)

/-- All entries in the offered subgroup use the same record bit and point.
The false, absent and mismatched cases are all the first disjunct of Requested. -/
theorem available [dec : ∀ i, DecidablePred (D i)]
    (probes : ClassicalData.ProbeData T Y D w interval) (j : Fin a)
    (p : Fin m → Fin N) (pos : 0 < K) (small : ∀ x, (O x).node.b ≤ K^2)
    (price : interval (K^2) ≤ H)
    (have_all : ∀ x, Top Z A (Z.key x) →
      Requested T (D j) (O x) (fun z => req (p z) x)) :
    Mobile Z A req H (p (Y j)) := by
  refine ⟨m,T,D j,K^2,p,Y j,probes.offers.group j,probes.offers.contains j,rfl,?_,?_⟩
  · exact fun l h => probes.offers.moves j _ _ (Nat.le_trans price h)
  exact fun x h => (have_all x h).coordinates (Nat.pow_pos pos) (small _)

end

section
variable {want want₀ : ∀ x, Fin (O x).m} {side : End}

/-! ## Selecting maximal keys and retaining every strict prerequisite -/

theorem use_selection (a : Selection Z A sel) (x) (h : sel (Z.key x)) :
    Top Z A (Z.key x) := ⟨⟨x,rfl⟩,a.maximal _ h⟩

def Targets (Z : Keys O q) (A sel : Fin q → Prop) (want got : ∀ x, Fin (O x).m) :=
  (∀ x, sel (Z.key x) → got x = want x) ∧
    ∀ x, Top Z A (Z.key x) → ¬sel (Z.key x) → got x = (O x).A.one

theorem apply_selection (a : Selection Z A sel) (fam : Family Z A)
    (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (p : Response Z A (Top Z A) want₀ g) (hit : Targets Z A sel want want₀) :
    Response Z A sel want g := by
  have all := LastTree.top fam.closed fam.idx fam.cases pr
  refine ⟨fun x h => (p.selected x (use_selection a x h)).trans (hit.1 x h),?_,p.auxiliary⟩
  intro x h no
  rcases all.cases (Z.key x) with q | nq
  · exact (p.selected x q).trans (hit.2 x q no)
  exact p.rest x h nq

def Control (Z : Keys O q) (A sel : Fin q → Prop) (req : Fin N → ∀ x, Fin (O x).m)
    (g : Fin n) (H L : Nat) (want : ∀ x, Fin (O x).m) :=
  ∃ w, Valid Z A req H w ∧ w.length ≤ L ∧ Targets Z A sel want (answer O req g w)

theorem pay (big : 2 ≤ K) (span : H ≤ K^c) (length : L ≤ K^d) :
    1 ≤ copiesFor H L ∧ copiesFor H L ≤ K^(d+c+1) := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  have u := Nat.mul_le_mul length span
  rw [← Nat.pow_add] at u
  rw [Nat.pow_succ]
  have step := Nat.mul_le_mul_left (K^(d+c)) big
  rw [Nat.mul_two] at step
  exact Nat.le_trans (Nat.add_le_add (Nat.pow_pos pos) u) step

theorem Control.realize (a : Selection Z A sel) (fam : Family Z A)
    (pr : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (sol : Solution S U Z A req V) (unit : Identity Z A req)
    (p : Control Z A sel req (evalPositive G S V) H L want) (side : End) :
    ∃ P, Variant U P (copies V (copiesFor H L)) ∧
      Response Z A sel want (compareAt G S P (copies V (copiesFor H L)) side) := by
  obtain ⟨w,valid,cost,hit⟩ := p
  obtain ⟨P,v,e⟩ := Prepare.realize sol unit valid cost side
  exact ⟨P,v,apply_selection a fam pr e hit⟩

end

end SWP.Prepare
