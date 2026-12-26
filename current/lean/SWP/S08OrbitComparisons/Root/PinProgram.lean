import SWP.S07OrbitRouting.Routing.RootGroupedKeys

/-! # Request values supplied by the model probes

Only the elements of the offered subgroups need addresses. Listing all
elements of a simple model would exceed the size budget. -/

namespace SWP.RootRequests
open SWP.PositiveWalk

section
open SWP.Probability (sumFin)
open SWP.ClassicalData (ProbeData)
open SWP.OrbitBudget (Fee)
variable {m a K c : Nat} {T : FinGroup m} {Y : Fin a → Fin m}

/-- Concatenation of the subgroup lists counts repeated values with their
multiplicities, exactly as in the total bound on the offers. -/
theorem table (D : Fin a → Fin m → Prop) [dec : ∀ i, DecidablePred (D i)] :
    ∃ xs : List (Fin m), xs.length = sumFin a (fun i => coreCard (D i)) ∧
      ∀ z, z ∈ xs ↔ ∃ i, D i z := by
  induction a with
  | zero =>
    refine ⟨[], rfl, fun _ => ⟨fun h => (List.not_mem_nil h).elim, ?_⟩⟩
    rintro ⟨i, _⟩
    exact i.elim0
  | succ a ih =>
    obtain ⟨xs, l, mem⟩ := ih (fun i => D i.castSucc)
    obtain ⟨f, e⟩ := Section.enumerate (D (Fin.last a))
    refine ⟨xs ++ List.ofFn f, ?_, ?_⟩
    · rw [List.length_append, List.length_ofFn, l, Probability.sumFin_succ]
    intro z
    rw [List.mem_append, List.mem_ofFn, mem]
    constructor
    · rintro (⟨i, h⟩ | ⟨i, rfl⟩)
      · exact ⟨i.castSucc, h⟩
      exact ⟨_, e.valid i⟩
    rintro ⟨i, h⟩
    rcases Coord.split i with rfl | ⟨j, rfl⟩
    · exact .inr (e.cover _ h)
    exact .inl ⟨j, h⟩

structure Offers (T : FinGroup m) (K c : Nat) where
  a : Nat
  probes : Fin a → Fin m
  D : Fin a → Fin m → Prop
  cases : ∀ i, DecidablePred (D i)
  interval : Nat → Nat
  price : interval (K^2) ≤ K^c
  data : @ProbeData a m T probes D cases (K^c) interval
  value : Fin (K^c) → Fin m
  sound : ∀ i, value i = T.one ∨ ∃ j, D j (value i)
  index : Fin m → Fin (K^c)
  hit : ∀ i z, D i z → value (index z) = z
  mark : Fin m
  live : mark ≠ T.one
  square : T.mul mark mark = T.one

theorem of_ready (pos : 0 < K) (ready : ModelProbes.Ready T K c Y) :
    ∃ p : Offers T K c, p.a = a := by
  obtain ⟨interval, le, D, dec, data⟩ := ready
  obtain ⟨xs, len, mem⟩ := @table _ _ D dec
  have bound := Nat.le_trans (Nat.le_of_eq len) data.offers.total
  let v (i : Fin (K^c)) := if h : i.val < xs.length then xs.get ⟨_, h⟩ else T.one
  have hit (z) : ∃ i, ∀ j, D j z → v i = z := by
    rcases Classical.em (z ∈ xs) with yes | no
    · obtain ⟨i, rfl⟩ := List.get_of_mem yes
      refine ⟨Fin.castLE bound i, fun _ _ => ?_⟩
      unfold v
      rw [dite_eq_left (show (Fin.castLE bound i).val < xs.length from i.isLt)]
      rfl
    exact ⟨⟨0, Nat.pow_pos pos⟩, fun j h => (no ((mem z).mpr ⟨j, h⟩)).elim⟩
  obtain ⟨z, ne, sq, _⟩ := data.small
  refine ⟨⟨a, Y, D, dec, interval, le, data, v, ?_, fun z => Classical.choose (hit z),
    fun i z => Classical.choose_spec (hit z) i, z, ne, sq⟩, rfl⟩
  intro i
  unfold v
  split
  · exact .inr ((mem _).mp (List.get_mem _ _))
  exact .inl rfl

theorem Offers.ready (p : Offers T K c) : ModelProbes.Ready T K c p.probes :=
  ⟨p.interval, p.price, p.D, p.cases, p.data⟩

/-- The degree of a model is its actual minimum in the roster. -/
theorem of_fee {Ξ : Degree.Family} {N E D B cut u v : Nat}
    (classify : ModelProbes.Classified Ξ N E D B cut u v)
    (inputs : ModelProbes.SimpleInputs) (pos : 0 < K)
    (fee : Fee) (fit : fee.degree ≤ K)
    (cost : ModelProbes.exponent E D B cut u v ≤ c) :
    Nonempty (Offers fee.model.group K c) := by
  obtain ⟨a, Y, interval, h, D₀, dec, data⟩ := ModelProbes.lists classify inputs fee.model.simple
    ⟨_, fee.minimum.1, fit⟩
  have le := Nat.pow_le_pow_right pos cost
  obtain ⟨p, _⟩ := of_ready (T := fee.model.group) (c := c) (Y := Y) pos
    ⟨interval, Nat.le_trans h le, D₀, dec, data.mono le (fun _ => Nat.le_refl _)⟩
  exact ⟨p⟩

end

section
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.Prepare (Presents)
open SWP.ReadingShift (singleton)
open SWP.ControlGate (Place)
open SWP.RootModels (Index)
variable {n r K C c : Nat} {G : FinGroup n} {steps : List Step} {O : Fin r → Orbit G steps}
  {M : Index K C O}

/-! ## Placing a model request at a coordinate

The coordinates and labellings may be chosen before any split. Absent
points and mismatched models get the identity. For the first point the
chosen involution gives the literal nontrivial lift used in extra calls. -/

abbrev group (M : Index K C O) (j : Fin M.size) := (M.fee j).model.group

structure Labels (M : Index K C O) where
  positive : ∀ x, 0 < (O x).node.b
  small : ∀ x, (O x).node.b ≤ K^2
  row : ∀ x, Fin (O x).node.b → Fin (O x).node.b
  bijective : ∀ x, Function.Bijective (row x)
  map : ∀ x, Fin (O x).node.b → Fin (M.fee (M.index x)).model.size → Fin (O x).node.d
  iso : ∀ x u, Readout.Iso (group M (M.index x)) (O x).node.T (map x u)

structure Points (l : Labels M) where
  place : ∀ j, Fin (K^2) → Place O (group M j)
  other : ∀ j u x, M.index x ≠ j → ∀ z, (place j u).put x z = (O x).A.one
  absent : ∀ j u x, (O x).node.b ≤ u.val → ∀ z, (place j u).put x z = (O x).A.one
  actual : ∀ x u z, Presents (O x) (singleton (O x).node.T (l.row x u) (l.map x u z))
    ((place (M.index x) (Fin.castLE (l.small x) u)).put x z)

theorem points (l : Labels M) : Nonempty (Points l) := by
  let put (x) := Classical.choose (Prepare.lift_all (O x))
  have present (x) (v) : Presents (O x) v ((O x).ψ (put x v)) :=
    ⟨_, (Classical.choose_spec (Prepare.lift_all (O x)) v).1, rfl,
      (Classical.choose_spec (Prepare.lift_all (O x)) v).2⟩
  let atPoint (j : Fin M.size) (u : Fin (K^2)) (x : Fin r)
      (z : Fin (M.fee j).model.size) : Fin (O x).m :=
    if h : M.index x = j then
      if a : u.val < (O x).node.b then
        let i := (⟨u.val, a⟩ : Fin (O x).node.b)
        (O x).ψ (put x (singleton (O x).node.T (l.row x i) (l.map x i (h ▸ z))))
      else (O x).A.one
    else (O x).A.one
  have point (j u x) : Prepare.Requested (group M j) CosetWords.Whole (O x) (atPoint j u x) := by
    by_cases h : M.index x = j
    · subst j
      by_cases a : u.val < (O x).node.b
      · let i := (⟨u.val, a⟩ : Fin (O x).node.b)
        refine .inr ⟨_, l.iso x i, l.row x i, ?_⟩
        intro z _
        simp only [atPoint, a, dite_eq_left]
        exact present _ _
      exact .inl (fun z _ => by simp [atPoint, a])
    exact .inl (fun z _ => by simp [atPoint, h])
  refine ⟨⟨fun j u => ⟨atPoint j u, point j u⟩, ?_, ?_, ?_⟩⟩
  · intro j u x ne z
    change atPoint j u x z = _
    simp [atPoint, ne]
  · intro j u x big z
    change atPoint j u x z = _
    simp [atPoint, Nat.not_lt.mpr big]
  intro x u z
  change Presents _ _ (atPoint _ (Fin.castLE (l.small x) u) x z)
  simp only [atPoint, Fin.val_castLE, u.isLt, dite_eq_left]
  exact present _ _

theorem Points.pin {l : Labels M} (p : Points l)
    (offers : ∀ j, Offers (group M j) K c) (pos : 0 < K) (x) :
    ∃ a : ExtraCalls.Pin (O x), (O x).ψ a.lift =
      (p.place (M.index x) ⟨0, Nat.pow_pos pos⟩).put x (offers (M.index x)).mark := by
  let u : Fin (O x).node.b := ⟨0, l.positive x⟩
  let q := offers (M.index x)
  let z := l.map x u q.mark
  have iso := l.iso x u
  obtain ⟨g, level, value, coord⟩ := p.actual x u q.mark
  refine ⟨⟨l.row x u, z, fun eq => q.live (iso.2 _ _ (eq.trans iso.1.one.symm)),
    ?_, g, level, ?_, ?_⟩, value⟩
  · exact (iso.1.map_mul q.mark q.mark).symm.trans
      ((congrArg _ q.square).trans iso.1.one)
  · exact (coord _).trans (ite_eq_left rfl)
  exact fun i ne => (coord i).trans (ite_eq_right ne)

end

section
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.ExtraCalls (Keys)
open SWP.ControlGate (Values Board Stock Shape Record)
open SWP.CosetReader (Wire)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
variable {n r K C e c q s t d v b B : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {l : Labels M} {J : Keys O q} {A : Fin q → Prop}
  {ref : Fin n} {S : Fin b → Fin n} {R : Dictionary 2 b}

/-! ## One fixed list of requests for all nodes of the three trees

Addresses are a model number, a coordinate, a record bit (or the
constant true gate) and an entry in the list of offered values. Reserve
one more address for the identity. Neither this numbering nor the words
it requests depend on a solution of a child. -/

structure Book (l : Labels M) (e t : Nat) where
  pts : Points l
  offers : ∀ j, Offers (group M j) K e
  bits : Fin r → Fin t → Bool

theorem book {Ξ : Degree.Family} {N E D P cut u v : Nat}
    (classify : ModelProbes.Classified Ξ N E D P cut u v)
    (inputs : ModelProbes.SimpleInputs) (pos : 0 < K)
    (l : Labels M) (bits : Fin r → Fin t → Bool) :
    ∃ a : Book l (ModelProbes.exponent E D P cut u v) t, a.bits = bits := by
  obtain ⟨p⟩ := points l
  exact ⟨⟨p, fun j => Classical.choice (of_fee classify inputs pos (M.fee j)
    (M.fit j) (Nat.le_refl _)), bits⟩, rfl⟩

def requestPower (C d e : Nat) := C + 2 + (d + 1) + e + 1

namespace Book
variable (a : Book l e t)

abbrev Address (M : Index K C O) (e t : Nat) :=
  Option (Fin M.size × Fin (K^2) × Option (Fin t) × Fin (K^e))

noncomputable def encode (M : Index K C O) (e t : Nat) := Fintype.equivFin (Address M e t)

def count (M : Index K C O) (e t : Nat) := Fintype.card (Address M e t)

theorem size (M : Index K C O) (big : 2 ≤ K) (width : t ≤ K^d) :
    count M e t ≤ K^requestPower C d e := by
  have succ (a : Nat) : K^a + 1 ≤ K^(a+1) := by
    have h : 0 < K^a := Nat.pow_pos (by omega)
    rw [Nat.pow_succ]
    exact Nat.le_trans (by omega : K^a + 1 ≤ K^a * 2) (Nat.mul_le_mul_left _ big)
  simp only [count, Address, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  apply Nat.le_trans _ (succ (C + 2 + (d + 1) + e))
  apply Nat.add_le_add_right
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_add K C, Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul M.bound (Nat.mul_le_mul (Nat.le_refl _)
    (Nat.mul_le_mul (Nat.le_trans (Nat.succ_le_succ width) (succ d)) (Nat.le_refl _)))

def gate : Option (Fin t) → Fin r → Bool
  | none => fun _ => true
  | some i => fun x => a.bits x i

def wanted : Address M e t → Values O
  | none => Prepare.blank O
  | some (j, u, k, z) => Restore.letter (a.pts.place j u) ((a.offers j).value z) (a.gate k)

noncomputable def req (i : Fin (count M e t)) : Values O := a.wanted ((encode M e t).symm i)

theorem lookup (i : Address M e t) : a.req (encode M e t i) = a.wanted i := by
  unfold req
  rw [Equiv.symm_apply_apply]

theorem unit : ∃ i, ∀ x, a.req i x = (O x).A.one :=
  ⟨encode M e t none, fun x => congrFun (a.lookup none) x⟩

noncomputable def board (J : Keys O q) (A : Fin q → Prop) (ref : Fin n) (c : Nat) :
    Board O q (count M e t) := ⟨J, A, a.req, ref, K^c⟩

theorem slot (j u k i) : ControlGate.Slot (a.board J A ref c) (a.pts.place j u)
    ((a.offers j).D i) (a.gate k) := by
  refine ⟨fun z => encode M e t (some (j, u, k, (a.offers j).index z)), ?_⟩
  intro x _ z hz
  unfold board
  simp only [a.lookup, wanted, (a.offers j).hit i z hz]
  rfl

theorem addresses (pos : 0 < K) (room : e ≤ c) (j u) :
    Restore.Addresses (a.board J A ref c) K c (a.pts.place j u) (a.offers j).probes a.bits := by
  let p := a.offers j
  let dec := p.cases
  have le := Nat.pow_le_pow_right pos room
  exact ⟨p.interval, Nat.le_trans p.price le, p.D, p.cases,
    p.data.mono le (fun _ => Nat.le_refl _), fun i => a.slot j u none i,
    fun k i => a.slot j u (some k) i⟩

theorem stock (pos : 0 < K) (room : e ≤ c) (j u) :
    Stock (a.board J A ref c) (a.pts.place j u) (a.offers j).probes a.bits :=
  ((a.addresses pos room j u).stock rfl pos l.small).2

theorem restore (pos : 0 < K) (room : e ≤ c) (width : B ≤ K^s) (read : Record J a.bits B)
    (i : Fin (count M e t)) :
    Restore.Request (a.board J A ref c) K c s (a.req i) := by
  unfold req
  rcases (encode M e t).symm i with _ | ⟨j, u, _ | k, z⟩
  · exact .inl (fun _ => rfl)
  · exact Restore.Request.always (M.fee j).model.simple (a.addresses pos room j u) width read _
  exact Restore.Request.onBit (M.fee j).model.simple (a.addresses pos room j u) width read _ k

theorem reinstall (pos : 0 < K) (room : e ≤ c) (width : B ≤ K^s) (read : Record J a.bits B) :
    RootWords.Reinstall K c s S R J A a.req :=
  fun _ _ i => a.restore pos room width read i

theorem shape (pos : 0 < K) (room : e ≤ c) (width : B ≤ K^s) (read : Record J a.bits B)
    (i : Fin (count M e t)) :
    Shape (a.board J A ref c) K c s (a.req i) := by
  rcases a.restore (A := A) (ref := ref) pos room width read i with off |
    ⟨_, _, _, _, T, Y, p, D, bit, z, _, addr, bound, literal, test, matchReq⟩
  · exact .inl (fun x _ => off x)
  obtain ⟨⟨_, _, _, _, probes⟩, stock⟩ := addr.stock rfl pos l.small
  obtain ⟨L, len, data⟩ := probes.reader
  refine .inr ⟨_, _, _, _, T, Y, p, _, D, _, z, data, len, bound, stock, literal,
    test.mono (Nat.zero_le _), ?_, ?_⟩
  · intro x _ hx
    rw [← matchReq x, Restore.letter, ite_eq_left hx]
  intro x _ hx
  rw [← matchReq x, Restore.letter, ite_eq_right hx]

theorem shapes (pos : 0 < K) (room : e ≤ c) (width : B ≤ K^s) (read : Record J a.bits B) :
    RootWords.Shapes K c s S R J A a.req :=
  fun _ _ i => a.shape pos room width read i

end Book

end

section
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.ExtraCalls (Keys Pin)
open SWP.ControlGate (Values Board Stock Part Program Record stack)
open SWP.CosetReader (Wire)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.RootCompact (Identified)
variable {n r K C e c q s t v b B L : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {l : Labels M} {J : Keys O q} {A : Fin q → Prop}
  {ref : Fin n} {S : Fin b → Fin n} {R : Dictionary 2 b} {D : Fin r → Nat} {cut : Periods.Test}

/-! ## Detecting the two branches from the fixed request list

The model and the first point determine a pin at every occupied simple
key. The corresponding control program uses one part per key, irrespective
of the number of quotient maps which occur there. -/

/-- A request restricted to just one key. -/
def piece (J : Keys O q) (f : Values O) (j : Fin q) : Values O :=
  fun x => if J.key x = j then f x else (O x).A.one

theorem stack_pieces (J : Keys O q) (f : Values O) (xs : List (Fin q)) (h : xs.Nodup) (x) :
    stack O (xs.map (piece J f)) x =
      if J.key x ∈ xs then f x else (O x).A.one := by
  induction xs with
  | nil => simp [stack, Prepare.blank]
  | cons j xs ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp h
    rw [List.map_cons, stack, Prepare.combine, ih nodup]
    by_cases a : J.key x = j
    · simp [piece, a, fresh, (O x).A.mul_one]
    simp [piece, a, (O x).A.one_mul]

theorem same_index (ids : Identified M J) {x y} (eq : J.key x = J.key y) :
    M.index x = M.index y := by
  obtain ⟨code, read⟩ := ids
  have h := (read _ _ (.inl (rfl : J.key x = J.key x))).symm.trans
    ((congrArg code eq).trans (read _ _ (.inl rfl)))
  exact Fin.ext (congrArg (@Fin.val (K^C)) (congrArg Prod.snd h))

namespace Book
variable (a : Book l e t)

/-- Every model contributes its preselected involution at point zero. -/
def marker (pos : 0 < K) : Values O :=
  fun x => (a.pts.place (M.index x) ⟨0, Nat.pow_pos pos⟩).put x (a.offers (M.index x)).mark

theorem part (pos : 0 < K) (room : e ≤ c) (width : B ≤ K^s)
    (read : Record J a.bits B) (ids : Identified M J) (y) :
    Part (a.board J A ref c) K c s (piece J (a.marker pos) (J.key y)) := by
  let j := M.index y
  let u : Fin (K^2) := ⟨0, Nat.pow_pos pos⟩
  let p := a.pts.place j u
  let z := (a.offers j).mark
  let dec := (a.offers j).cases
  obtain ⟨L, le, data⟩ := (a.offers j).data.reader
  have cost := Nat.le_trans le (Nat.pow_le_pow_right pos room)
  have st := a.stock (J := J) (A := A) (ref := ref) pos room j u
  have spell := (st.constants.on.constant data z).always
  rw [Nat.mul_one] at spell
  refine ⟨_, _, _, _, _, (a.offers j).probes, p, _, _, _, J.key y, p.constant z,
    (fun _ => z), data, cost, width, st, read, Wire.constant _ _ True, spell.mono cost,
    fun x _ v => (p.conj x z v).symm, ?_, ?_⟩
  · intro x _ eq
    have key : J.key x = J.key y := eq.1
    rw [piece, ite_eq_left key, marker, same_index ids key]
  intro x _ ne
  exact ite_eq_right (fun e => ne ⟨e, trivial⟩)

theorem program (pos : 0 < K) (room : e ≤ c) (width : B ≤ K^s)
    (read : Record J a.bits B) (ids : Identified M J) (keys : q ≤ K^c) :
    Program (a.board J A ref c) K c s c (a.marker pos) := by
  classical
  let xs := (List.finRange q).filter (fun j => decide (∃ y, J.key y = j))
  have mem (x) : J.key x ∈ xs :=
    List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨x, rfl⟩⟩
  refine ⟨xs.map (piece J (a.marker pos)), ?_, ?_, ?_⟩
  · rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _)
      (Nat.le_trans (Nat.le_of_eq List.length_finRange) keys)
  · intro z hz
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    obtain ⟨y, rfl⟩ := of_decide_eq_true (List.mem_filter.mp hj).2
    exact a.part pos room width read ids y
  intro x _
  rw [stack_pieces J _ _ (List.Nodup.filter _ (List.nodup_finRange q)), ite_eq_left (mem x)]

end Book

end

end SWP.RootRequests
