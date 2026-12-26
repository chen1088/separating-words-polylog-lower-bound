import SWP.S07OrbitRouting.Tags.FirstTagRoster

/-! # Schedule-level earlier inversion with paid-prime separation

The schedule keeps source families explicit and proves distinctness only when a fee
cannot be reused by two different slots at one schedule level.  The latter
condition is necessary: nodup of the list of slot records alone does not
rule out overlapping source lists.
-/

namespace SWP.RootSchedule

open SWP.PositiveWalk SWP SWP.Counting SWP.Section
open SWP.Schedule (Step Model)
open SWP.FirstTag (PrimeLabels)
open SWP.FirstTag.Roster (fee_equiv_unique list_nodup cross_different)
open SWP.OrbitBudget (Fee)
open SWP.OrbitPull (Eligible)
open SWP.Earlier (picked paid)
open SWP.Earlier.RootSlots (IndexedSlot items forget assigned_indexed)

variable {n : Nat} {steps : List Step} {lab : Nat → Model → Nat} {L C : Nat} {G : FinGroup n}
  {ys zs : List Fee}

/-- The two kinds of simple slot draw fees from their respective families. -/
def Sources (ys zs : List Fee) (edges : List IndexedSlot) : Prop :=
  ∀ edge ∈ edges, ∀ fee ∈ edge.source,
    match edge.mode with
    | .derived => False
    | .alt => fee ∈ ys
    | .second => fee ∈ zs

/-- A fee may recur at different levels, but two different slots at one
level cannot have overlapping sources. -/
def Fresh (edges : List IndexedSlot) : Prop :=
  ∀ edge ∈ edges, ∀ other ∈ edges, edge.level = other.level →
    ∀ fee ∈ edge.source, fee ∈ other.source → edge = other

theorem Sources.global (src : Sources ys zs edges) {edge : IndexedSlot}
    (mem : edge ∈ edges) {fee : Fee} (fm : fee ∈ edge.source) :
    fee ∈ ys ∨ fee ∈ zs := by
  have value := src edge mem fee fm
  cases edge with
  | mk level mode source =>
    cases mode with
    | derived => exact value.elim
    | alt => exact .inl value
    | second => exact .inr value

private theorem separate_prime (labels : PrimeLabels lab steps L C)
    (ls : ModelList.Lists G ys zs) {i : Nat} {x v : Fee}
    (feeElig : ∀ fee ∈ x::xs, Eligible steps i fee.model)
    (source : ∀ fee ∈ x::xs, fee ∈ ys ∨ fee ∈ zs)
    (unique : (x::xs).Nodup) (hx : L < x.degree) (hv : L < v.degree)
    (vm : v ∈ xs) (primev : p = lab i v.model) : lab i x.model ≠ p := by
  rw [primev]
  rcases ModelList.compare x.model v.model with equiv|diff
  · have same := fee_equiv_unique ls (source x (.head xs))
      (source v (.tail x vm)) equiv
    have fresh := by cases unique with | cons hn ht => exact hn
    exact (fresh v vm same).elim
  exact labels.2.1 i x.model i v.model x.degree v.degree
    (feeElig x (.head xs)) (feeElig v (.tail x vm))
    x.minimum v.minimum hx hv (.inr diff)

/-- At one level, different literal representatives cannot pay the same
prime twice. -/
theorem picked_nodup (labels : PrimeLabels lab steps L C)
    (ls : ModelList.Lists G ys zs) {i : Nat} {xs : List Fee}
    (eligible : ∀ fee ∈ xs, Eligible steps i fee.model)
    (source : ∀ fee ∈ xs, fee ∈ ys ∨ fee ∈ zs)
    (unique : xs.Nodup) :
    (picked L M (items lab i xs)).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [items,List.map_cons,picked]
    by_cases hit : L < x.degree ∧ Periods.divides (lab i x.model) M = true
    · rw [ite_eq_left hit]
      have nx : xs.Nodup := by cases unique with | cons hn ht => exact ht
      refine List.Pairwise.cons ?_ (ih (fun z hz => eligible z (.tail x hz))
        (fun z hz => source z (.tail x hz)) nx)
      intro p mem
      obtain ⟨v,vm,largev,primev,dv⟩ := Earlier.RootSlots.picked_fee (M:=M) mem
      exact separate_prime labels ls (x:=x) (v:=v)
        (fun z hz => eligible z hz) (fun z hz => source z hz)
        unique hit.1 largev vm primev
    · rw [ite_eq_right hit]
      have nx : xs.Nodup := by cases unique with | cons hn ht => exact ht
      exact ih (fun z hz => eligible z (.tail x hz))
        (fun z hz => source z (.tail x hz)) nx

/-- Recover the indexed literal fee responsible for any paid prime. -/
theorem paid_front {edges : List IndexedSlot} {p : Nat}
    (mem : p ∈ paid L M (forget lab edges)) :
    ∃ edge ∈ edges, ∃ fee ∈ edge.source,
      L < fee.degree ∧ p = lab edge.level fee.model ∧ p ∣ M := by
  induction edges with
  | nil => cases mem
  | cons edge edges ih =>
    cases edge with
    | mk level mode source =>
      cases mode with
      | derived =>
        obtain ⟨other,rm,fee,fm,large,prime,dvd⟩ := ih mem
        exact ⟨other,.tail _ rm,fee,fm,large,prime,dvd⟩
      | alt =>
        rw [forget,Earlier.RootSlots.materialize,paid] at mem
        rcases List.mem_append.mp mem with first|rest
        · obtain ⟨fee,fm,large,prime,dvd⟩ := Earlier.RootSlots.picked_fee (M:=M) first
          exact ⟨⟨level,.alt,source⟩,.head edges,fee,fm,large,prime,dvd⟩
        obtain ⟨other,rm,fee,fm,large,prime,dvd⟩ := ih rest
        exact ⟨other,.tail _ rm,fee,fm,large,prime,dvd⟩
      | second =>
        rw [forget,Earlier.RootSlots.materialize,paid] at mem
        rcases List.mem_append.mp mem with first|rest
        · obtain ⟨fee,fm,large,prime,dvd⟩ := Earlier.RootSlots.picked_fee (M:=M) first
          exact ⟨⟨level,.second,source⟩,.head edges,fee,fm,large,prime,dvd⟩
        obtain ⟨other,rm,fee,fm,large,prime,dvd⟩ := ih rest
        exact ⟨other,.tail _ rm,fee,fm,large,prime,dvd⟩

private theorem paid_separate (labels : PrimeLabels lab steps L C)
    (ls : ModelList.Lists G ys zs) {edge : IndexedSlot} {edges : List IndexedSlot}
    (eligible : ∀ other ∈ edge::edges, ∀ fee ∈ other.source,
      Eligible steps other.level fee.model)
    (source : Sources ys zs (edge::edges)) (fresh : Fresh (edge::edges))
    (nodup : (edge::edges).Nodup) {p q : Nat}
    (ph : p ∈ picked L M (items lab edge.level edge.source))
    (qt : q ∈ paid L M (forget lab edges)) : p ≠ q := by
  obtain ⟨fee,fm,large,prime,dvd⟩ := Earlier.RootSlots.picked_fee (M:=M) ph
  obtain ⟨other,om,fee',fm',large',label',dvh'⟩ := paid_front qt
  intro eq
  have valueEq : lab edge.level fee.model = lab other.level fee'.model :=
    prime.symm.trans (eq.trans label')
  have ef := eligible edge (.head edges) fee fm
  have ee := eligible other (.tail edge om) fee' fm'
  have sf := Sources.global source (.head edges) fm
  have so := Sources.global source (.tail edge om) fm'
  by_cases sameLevel : edge.level = other.level
  · rcases ModelList.compare fee.model fee'.model with equivalent|different
    · have feeEq := fee_equiv_unique ls sf so equivalent
      have sameEdge := fresh edge (.head edges) other (.tail edge om)
        sameLevel fee fm (feeEq ▸ fm')
      have absent := by cases nodup with | cons hn ht => exact hn
      exact (absent other om sameEdge).elim
    exact (labels.2.1 edge.level fee.model other.level fee'.model fee.degree fee'.degree
      ef ee fee.minimum fee'.minimum large large' (.inr different) valueEq).elim
  exact (labels.2.1 edge.level fee.model other.level fee'.model fee.degree fee'.degree
    ef ee fee.minimum fee'.minimum large large' (.inl sameLevel) valueEq).elim

/-- Paid primes are distinct across the actual schedule-level slots. -/
theorem paid_nodup (labels : PrimeLabels lab steps L C)
    (ls : ModelList.Lists G ys zs) :
    ∀ edges : List IndexedSlot,
      (∀ edge ∈ edges, ∀ fee ∈ edge.source,
        Eligible steps edge.level fee.model) →
      Sources ys zs edges →
      (∀ edge ∈ edges, edge.source.Nodup) →
      Fresh edges → edges.Nodup →
      (paid L M (forget lab edges)).Nodup := by
  intro edges eligible source sourceUnique fresh
  induction edges with
  | nil =>
    intro _
    unfold forget paid
    exact .nil
  | cons edge edges ih =>
    intro unique
    have tailEligible : ∀ other ∈ edges, ∀ fee ∈ other.source,
        Eligible steps other.level fee.model :=
      fun other om => eligible other (.tail edge om)
    have tailSource : Sources ys zs edges :=
      fun other om => source other (.tail edge om)
    have tailSources : ∀ other ∈ edges, other.source.Nodup :=
      fun other om => sourceUnique other (.tail edge om)
    have tailFresh : Fresh edges := fun other om other' om' =>
      fresh other (.tail edge om) other' (.tail edge om')
    have nextUnique : edges.Nodup := by cases unique with | cons hn ht => exact ht
    have headNodup := picked_nodup (M:=M) labels ls
      (eligible edge (.head edges))
      (fun fee fm => Sources.global source (.head edges) fm)
      (sourceUnique edge (.head edges))
    have tailNodup := ih tailEligible tailSource tailSources tailFresh nextUnique
    have combine :
        (picked L M (items lab edge.level edge.source) ++
          paid L M (forget lab edges)).Nodup := by
      refine List.nodup_append.mpr ⟨headNodup, tailNodup, ?_⟩
      intro p ph q qt eq
      exact paid_separate labels ls eligible source fresh unique ph qt eq
    cases edge with
    | mk level mode src =>
      cases mode with
      | derived => exact tailNodup
      | alt => exact combine
      | second => exact combine

/-- The custom recursive `Distinct` predicate is exactly what the earlier
price proof consumes. -/
theorem distinct_of_nodup : ∀ xs : List Nat, xs.Nodup → Earlier.Distinct xs
  | [], _ => trivial
  | p::ps, nd => by
    have absent := by cases nd with | cons hn ht => exact hn
    have tail := by cases nd with | cons hn ht => exact ht
    exact ⟨fun q hq eq => absent q hq eq.symm,distinct_of_nodup ps tail⟩

/-- Decoding only retains literal items from its input list. -/
theorem decode_back {vs : List Earlier.Item} {v : Fee}
    (mem : v ∈ Earlier.decode L M vs) : ∃ p, (v,p) ∈ vs := by
  induction vs with
  | nil => cases mem
  | cons item vs ih =>
    obtain ⟨w,p⟩ := item
    rw [Earlier.decode] at mem
    by_cases hit : L < w.degree ∧ Periods.divides p M = true
    · rw [ite_eq_left hit] at mem
      cases mem with
      | head => exact ⟨p,.head vs⟩
      | tail _ mem =>
        obtain ⟨q,hq⟩ := ih mem
        exact ⟨q,.tail _ hq⟩
    · rw [ite_eq_right hit] at mem
      obtain ⟨q,hq⟩ := ih mem
      exact ⟨q,.tail _ hq⟩

/-- Second-family slots have the order bound required by `Successive.Valid`.
No additional price premise is stored alongside the schedule. -/
theorem valid_indexed {F : Degree.Family}
    {N E D B : Nat} (classify : ModelBounds.ListInput F ModelList.Alt N E)
    (degree : Degree.DegreeInput F D) (order : Degree.OrderInput F B)
    (ls : ModelList.Lists G ys zs) :
    ∀ edges : List IndexedSlot, Sources ys zs edges →
      Successive.Valid (ModelBounds.coefficient E B D)
        ((forget lab edges).map (Earlier.read L M)) := by
  intro edges source
  induction edges with
  | nil => intro z mem; cases mem
  | cons edge edges ih =>
    have tail : Successive.Valid (ModelBounds.coefficient E B D)
        ((forget lab edges).map (Earlier.read L M)) :=
      ih (fun other om => source other (.tail edge om))
    intro z mem
    rw [forget,List.map_cons] at mem
    cases mem with
    | head =>
      cases edge with
      | mk level mode xs =>
        cases mode with
        | derived => trivial
        | alt => trivial
        | second =>
          intro v vm
          obtain ⟨p,hp⟩ := decode_back vm
          obtain ⟨original,label⟩ := Earlier.RootSlots.mem_items hp
          have inside : v ∈ zs := source ⟨level,.second,xs⟩ (.head edges) v original
          exact ModelBounds.second_order classify degree order (ls.second inside).2
    | tail _ mem => exact tail z mem

/-- Construct the complete numerical side of one earlier inversion run.
The source/freshness conditions are properties of the concrete schedule,
not semantic hypotheses about group actions. -/
theorem costs {F : Degree.Family}
    {N E D B K h s t M H : Nat} (classify : ModelBounds.ListInput F ModelList.Alt N E)
    (degree : Degree.DegreeInput F D) (order : Degree.OrderInput F B)
    (labels : PrimeLabels lab steps (DyadicCalendar.ceilLog K) C)
    (ls : ModelList.Lists G ys zs) {edges : List IndexedSlot}
    (eligible : ∀ edge ∈ edges, ∀ fee ∈ edge.source,
      Eligible steps edge.level fee.model)
    (source : Sources ys zs edges)
    (sourceUnique : ∀ edge ∈ edges, edge.source.Nodup)
    (fresh : Fresh edges) (nodup : edges.Nodup)
    (mpos : 0 < M) (first : M ≤ K^t) (hpos : 0 < H) (second : H ≤ K^h)
    (length : (forget lab edges).length ≤ s*DyadicCalendar.ceilLog K) :
    Earlier.Costs K h (ModelBounds.coefficient E B D) s t M H (forget lab edges) := by
  exact ⟨mpos,first,hpos,second,assigned_indexed labels edges eligible,
    distinct_of_nodup _ (paid_nodup (M:=M) labels ls edges eligible source sourceUnique fresh nodup),
    valid_indexed classify degree order ls edges source,length⟩

/-- The three slot records associated to one schedule round. -/
def slotRound (level : Nat) (A B : List Fee) : List IndexedSlot :=
  [⟨level,.derived,[]⟩,⟨level+1,.alt,A⟩,⟨level+2,.second,B⟩]

/-- Literal fees are cut before assigning their level-dependent primes. -/
def slotRounds (ys zs : List Fee) (K : Nat) : Nat → List IndexedSlot
  | 0 => []
  | t+1 => slotRounds ys zs K t ++
      slotRound (3*t) (ModelList.cut (ModelList.limit K (t+1)) ys)
        (ModelList.cut (ModelList.limit K (t+1)) zs)

theorem slotRound_cases {edge : IndexedSlot} {level : Nat} {A B : List Fee}
    (mem : edge ∈ slotRound level A B) :
    edge = ⟨level,.derived,[]⟩ ∨ edge = ⟨level+1,.alt,A⟩ ∨
      edge = ⟨level+2,.second,B⟩ := by
  cases mem with
  | head => exact .inl rfl
  | tail _ mem =>
    cases mem with
    | head => exact .inr (.inl rfl)
    | tail _ mem =>
      cases mem with
      | head => exact .inr (.inr rfl)
      | tail _ mem => cases mem

theorem cut_nodup {xs : List Fee} : ∀ b, xs.Nodup → (ModelList.cut b xs).Nodup := by
  intro b nd
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [ModelList.cut]
    split
    · exact .cons (fun hx => nd.notMem ((ModelList.selected _ _ _).mp hx).1) (ih nd.of_cons)
    · exact ih nd.of_cons

theorem fee_disjoint (ls : ModelList.Lists G ys zs) {x z : Fee}
    (xm : x ∈ ys) (zm : z ∈ zs) : x ≠ z := by
  intro eq
  exact cross_different ls xm zm (congrArg Fee.model eq)

theorem slotRound_nodup (level : Nat) (A B : List Fee) :
    (slotRound level A B).Nodup := by
  simp [slotRound, List.nodup_cons]
  grind

theorem slotRound_sources {A B : List Fee}
    (first : ∀ fee ∈ A, fee ∈ ys) (second : ∀ fee ∈ B, fee ∈ zs)
    (level : Nat) : Sources ys zs (slotRound level A B) := by
  intro edge mem fee fm
  rcases slotRound_cases mem with rfl|rfl|rfl
  · cases fm
  · exact first fee fm
  · exact second fee fm

theorem slotRound_fresh {A B : List Fee}
    (apart : ∀ x ∈ A, ∀ z ∈ B, x ≠ z) (level : Nat) :
    Fresh (slotRound level A B) := by
  intro edge mem other om lev fee fm fo
  rcases slotRound_cases mem with rfl|rfl|rfl
  · rcases slotRound_cases om with rfl|rfl|rfl
    · rfl
    · cases fm
    · cases fm
  · rcases slotRound_cases om with rfl|rfl|rfl
    · cases fo
    · rfl
    · exact (apart fee fm fee fo rfl).elim
  · rcases slotRound_cases om with rfl|rfl|rfl
    · cases fo
    · exact (apart fee fo fee fm rfl).elim
    · rfl

theorem slotRound_lower {edge : IndexedSlot} {level : Nat} {A B : List Fee}
    (mem : edge ∈ slotRound level A B) : level ≤ edge.level := by
  rcases slotRound_cases mem with rfl|rfl|rfl
  · exact Nat.le_refl _
  · exact Nat.le_add_right _ _
  · exact Nat.le_trans (Nat.le_add_right level 1)
      (Nat.le_add_right (level+1) 1)

theorem slotRounds_upper : ∀ t {edge : IndexedSlot},
    edge ∈ slotRounds ys zs K t → edge.level < 3*t := by
  intro t
  induction t with
  | zero => intro edge mem; cases mem
  | succ t ih =>
    intro edge mem
    rw [slotRounds] at mem
    rcases List.mem_append.mp mem with old|current
    · rw [Nat.mul_succ]
      exact Nat.lt_of_lt_of_le (ih old) (Nat.le_add_right _ _)
    · rcases slotRound_cases current with rfl|rfl|rfl
      · rw [Nat.mul_succ]
        exact Nat.lt_add_of_pos_right (by decide)
      · rw [Nat.mul_succ]
        exact Nat.add_lt_add_left (by decide) _
      · rw [Nat.mul_succ]
        exact Nat.add_lt_add_left (by decide) _

theorem slotRounds_nodup : ∀ t, (slotRounds ys zs K t).Nodup := by
  intro t
  induction t with
  | zero => exact .nil
  | succ t ih =>
    rw [slotRounds]
    refine List.nodup_append.mpr ⟨ih, slotRound_nodup _ _ _, ?_⟩
    intro edge old other current eq
    have upper := slotRounds_upper t old
    have lower := slotRound_lower current
    have same : edge.level = other.level := congrArg IndexedSlot.level eq
    rw [← same] at lower
    exact (Nat.not_lt_of_ge lower upper).elim

theorem slotRounds_fresh (ls : ModelList.Lists G ys zs) :
    ∀ t, Fresh (slotRounds ys zs K t) := by
  intro t
  induction t with
  | zero => intro edge mem; cases mem
  | succ t ih =>
    intro edge mem other om lev fee fm fo
    rw [slotRounds] at mem om
    have apart : ∀ x ∈ ModelList.cut (ModelList.limit K (t+1)) ys,
        ∀ z ∈ ModelList.cut (ModelList.limit K (t+1)) zs, x ≠ z := by
      intro x xm z zm
      exact fee_disjoint ls ((ModelList.selected _ _ _).mp xm).1
        ((ModelList.selected _ _ _).mp zm).1
    rcases List.mem_append.mp mem with old|current
    · rcases List.mem_append.mp om with old'|current'
      · exact ih edge old other old' lev fee fm fo
      · have upper := slotRounds_upper t old
        have lower := slotRound_lower current'
        rw [← lev] at lower
        exact (Nat.not_lt_of_ge lower upper).elim
    · rcases List.mem_append.mp om with old'|current'
      · have upper := slotRounds_upper t old'
        have lower := slotRound_lower current
        rw [lev] at lower
        exact (Nat.not_lt_of_ge lower upper).elim
      · exact slotRound_fresh apart _ edge current other current' lev fee fm fo

theorem cut_source {xs : List Fee} {b : Nat} {fee : Fee}
    (mem : fee ∈ ModelList.cut b xs) : fee ∈ xs :=
  ((ModelList.selected _ _ _).mp mem).1

theorem slotRounds_sources : ∀ t, Sources ys zs (slotRounds ys zs K t) := by
  intro t
  induction t with
  | zero => intro edge mem; cases mem
  | succ t ih =>
    intro edge mem fee fm
    rw [slotRounds] at mem
    rcases List.mem_append.mp mem with old|current
    · exact ih edge old fee fm
    · exact slotRound_sources (fun z hz => cut_source hz)
        (fun z hz => cut_source hz) _ edge current fee fm

theorem slotRounds_source_unique (ls : ModelList.Lists G ys zs) :
    ∀ t, ∀ edge ∈ slotRounds ys zs K t, edge.source.Nodup := by
  intro t
  induction t with
  | zero => intro edge mem; cases mem
  | succ t ih =>
    intro edge mem
    rw [slotRounds] at mem
    rcases List.mem_append.mp mem with old|current
    · exact ih edge old
    · rcases slotRound_cases current with rfl|rfl|rfl
      · exact .nil
      · exact cut_nodup _ (list_nodup ls.clean.1)
      · exact cut_nodup _ (list_nodup ls.clean.2)

/-- Indexing into an appended schedule by the old length. -/
theorem entry_at : ∀ (xs ys : List Step) (i : Nat),
    OrbitBudget.entry (xs++ys) (xs.length+i) = OrbitBudget.entry ys i
  | [],ys,i => by rw [List.nil_append,List.length_nil,Nat.zero_add]
  | x::xs,ys,i => by
    rw [List.length_cons,Nat.add_right_comm]
    change OrbitBudget.entry (xs++ys) (xs.length+i) = OrbitBudget.entry ys i
    exact entry_at xs ys i

theorem entry_prefix {steps : List Step} {i : Nat} {a : Step}
    (mem : OrbitBudget.entry steps i = some a) :
    ∀ tail, OrbitBudget.entry (steps++tail) i = some a := by
  induction steps generalizing i with
  | nil => cases mem
  | cons x xs ih =>
    intro tail
    cases i with
    | zero => exact mem
    | succ i => exact ih mem tail

theorem eligible_append {steps : List Step} {i : Nat} {D : Model}
    (eligible : Eligible steps i D) (tail : List Step) :
    Eligible (steps++tail) i D := by
  obtain ⟨xs,entry,inside⟩ := eligible
  exact ⟨xs,entry_prefix entry tail,inside⟩

theorem eligible_last_alt (A B : Nat → List Model) (t : Nat) {D : Model}
    (mem : D ∈ A (t+1)) :
    Eligible (Schedule.rounds A B (t+1)) (3*t+1) D := by
  refine ⟨A (t+1),?_,mem⟩
  have located := entry_at (Schedule.rounds A B t)
    (Schedule.round (A (t+1)) (B (t+1))) 1
  rw [Schedule.round_length] at located
  exact located

theorem eligible_last_second (A B : Nat → List Model) (t : Nat) {D : Model}
    (mem : D ∈ B (t+1)) :
    Eligible (Schedule.rounds A B (t+1)) (3*t+2) D := by
  refine ⟨B (t+1),?_,mem⟩
  have located := entry_at (Schedule.rounds A B t)
    (Schedule.round (A (t+1)) (B (t+1))) 2
  rw [Schedule.round_length] at located
  exact located

theorem slotRounds_eligible : ∀ t, ∀ edge ∈ slotRounds ys zs K t,
    ∀ fee ∈ edge.source,
      Eligible (Schedule.rounds (ModelList.list ys K) (ModelList.list zs K) t)
        edge.level fee.model := by
  intro t
  induction t with
  | zero => intro edge mem; cases mem
  | succ t ih =>
    intro edge mem fee fm
    rw [slotRounds] at mem
    rcases List.mem_append.mp mem with old|current
    · exact eligible_append (ih edge old fee fm)
        (Schedule.round (ModelList.list ys K (t+1)) (ModelList.list zs K (t+1)))
    · rcases slotRound_cases current with rfl|rfl|rfl
      · cases fm
      · have selected := (ModelList.selected _ _ _).mp fm
        have modelMem := (ModelList.listed ys K (t+1) fee.model).mpr
          ⟨fee,selected.1,selected.2,rfl⟩
        exact eligible_last_alt _ _ t modelMem
      · have selected := (ModelList.selected _ _ _).mp fm
        have modelMem := (ModelList.listed zs K (t+1) fee.model).mpr
          ⟨fee,selected.1,selected.2,rfl⟩
        exact eligible_last_second _ _ t modelMem

theorem forget_length : ∀ edges : List IndexedSlot,
    (forget lab edges).length = edges.length := by
  intro edges
  induction edges with
  | nil => rfl
  | cons edge edges ih =>
    rw [forget,List.length_cons,ih]
    rfl

theorem slotRounds_length : ∀ t, (slotRounds ys zs K t).length = 3*t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [slotRounds,List.length_append,ih,Nat.mul_succ]
    rfl

/-- The global slot list attached to `ModelList.plan`. -/
def scheduledSlots (ys zs : List Fee) (K : Nat) : List IndexedSlot :=
  slotRounds ys zs K (DyadicCalendar.rounds K)

theorem scheduled_eligible : ∀ edge ∈ scheduledSlots ys zs K, ∀ fee ∈ edge.source,
    Eligible (ModelList.plan ys zs K) edge.level fee.model := by
  exact slotRounds_eligible (DyadicCalendar.rounds K)

theorem scheduled_length (lab : Nat → Model → Nat) :
    (forget lab (scheduledSlots ys zs K)).length = (ModelList.plan ys zs K).length := by
  rw [scheduledSlots,ModelList.plan,forget_length,slotRounds_length,Schedule.round_length]

theorem scheduled_length_bound (lab : Nat → Model → Nat) :
    (forget lab (scheduledSlots ys zs K)).length ≤ 30*DyadicCalendar.ceilLog K := by
  rw [scheduled_length,ModelList.plan,Schedule.round_length]
  have bound := Nat.mul_le_mul_left 3 (DyadicCalendar.rounds_bound K)
  rw [← Nat.mul_assoc] at bound
  exact bound

/-- The complete numerical inputs of every run on the actual generated
model-list schedule. -/
theorem scheduledCosts {F : Degree.Family} {N E D B K h t M H : Nat}
    (classify : ModelBounds.ListInput F ModelList.Alt N E)
    (degree : Degree.DegreeInput F D) (order : Degree.OrderInput F B)
    (labels : PrimeLabels lab (ModelList.plan ys zs K) (DyadicCalendar.ceilLog K) C)
    (ls : ModelList.Lists G ys zs)
    (mpos : 0 < M) (first : M ≤ K^t) (hpos : 0 < H) (second : H ≤ K^h) :
    Earlier.Costs K h (ModelBounds.coefficient E B D) 30 t M H
      (forget lab (scheduledSlots ys zs K)) := by
  exact costs classify degree order labels ls scheduled_eligible
    (slotRounds_sources _) (slotRounds_source_unique ls _) (slotRounds_fresh ls _)
    (slotRounds_nodup _) mpos first hpos second (scheduled_length_bound lab)

/-- Run all numerical inversions before any orbit or tree is selected. -/
theorem scheduled_family {F : Degree.Family} {N E D B K h t m : Nat}
    {a r : Nat} {W : AltInvert.Dictionary a r}
    {P Q : Fin m → Nat}
    (classify : ModelBounds.ListInput F ModelList.Alt N E)
    (degree : Degree.DegreeInput F D) (order : Degree.OrderInput F B)
    (labels : PrimeLabels lab (ModelList.plan ys zs K) (DyadicCalendar.ceilLog K) C)
    (ls : ModelList.Lists G ys zs) (alpha : Successive.Alphabet K h W)
    (first : ∀ i, 0 < P i ∧ P i ≤ K^t) (second : ∀ i, 0 < Q i ∧ Q i ≤ K^h) :
    ∃ rs bs xs, Earlier.Family K h (ModelBounds.coefficient E B D) 30 t W
      (forget lab (scheduledSlots ys zs K)) P Q rs bs xs := by
  apply Earlier.runs alpha
  intro i
  exact scheduledCosts classify degree order labels ls
    (first i).1 (first i).2 (second i).1 (second i).2

/-- Use the actual finite `TwoLeaves` run grid.  Its first run is bounded by
the eighth power of the first tag size and its second by `(K^10)^8`. -/
theorem scheduled_family_of_runs {F : Degree.Family} {N E D B K h j m : Nat}
    {a r R : Nat} {W : AltInvert.Dictionary a r} {P Q : Fin m → Nat}
    (classify : ModelBounds.ListInput F ModelList.Alt N E)
    (degree : Degree.DegreeInput F D) (order : Degree.OrderInput F B)
    (labels : PrimeLabels lab (ModelList.plan ys zs K) (DyadicCalendar.ceilLog K) C)
    (ls : ModelList.Lists G ys zs) (alpha : Successive.Alphabet K h W)
    (runs : TwoLeaves.Runs R (K^10) P Q) (fit : R ≤ K^j) (room : 80 ≤ h) :
    ∃ rs bs xs, Earlier.Family K h (ModelBounds.coefficient E B D) 30 (j*8) W
      (forget lab (scheduledSlots ys zs K)) P Q rs bs xs := by
  apply scheduled_family classify degree order labels ls alpha
  · intro i
    have ok := (runs.ok i).1
    refine ⟨ok.1,Nat.le_trans ok.2.1 ?_⟩
    calc
      R^8 ≤ (K^j)^8 := Nat.pow_le_pow_left fit 8
      _ = K^(j*8) := (Nat.pow_mul _ _ _).symm
  · intro i
    have ok := (runs.ok i).2
    refine ⟨ok.1,Nat.le_trans ok.2.1 ?_⟩
    calc
      (K^10)^8 = K^80 := by rw [← Nat.pow_mul]
      _ ≤ K^h := Nat.pow_le_pow_right
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) alpha.big) room

/-- Entry computations used in both directions for a final round. -/
theorem entry_final_derived (A B : Nat → List Model) (t : Nat) :
    OrbitBudget.entry (Schedule.rounds A B (t+1)) (3*t) = some .derived := by
  have located := entry_at (Schedule.rounds A B t)
    (Schedule.round (A (t+1)) (B (t+1))) 0
  rw [Schedule.round_length] at located
  exact located

theorem entry_final_alt (A B : Nat → List Model) (t : Nat) :
    OrbitBudget.entry (Schedule.rounds A B (t+1)) (3*t+1) =
      some (.simple (A (t+1))) := by
  have located := entry_at (Schedule.rounds A B t)
    (Schedule.round (A (t+1)) (B (t+1))) 1
  rw [Schedule.round_length] at located
  exact located

theorem entry_final_second (A B : Nat → List Model) (t : Nat) :
    OrbitBudget.entry (Schedule.rounds A B (t+1)) (3*t+2) =
      some (.simple (B (t+1))) := by
  have located := entry_at (Schedule.rounds A B t)
    (Schedule.round (A (t+1)) (B (t+1))) 2
  rw [Schedule.round_length] at located
  exact located

theorem rounds_prefix (A B : Nat → List Model) {t n : Nat} (le : t ≤ n) :
    ∃ tail, Schedule.rounds A B n = Schedule.rounds A B t ++ tail := by
  induction n generalizing t with
  | zero =>
    have eq : t = 0 := Nat.eq_zero_of_le_zero le
    subst t
    exact ⟨[],by rw [List.append_nil]⟩
  | succ n ih =>
    by_cases same : t = n+1
    · subst t
      exact ⟨[],by rw [List.append_nil]⟩
    have prev : t ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne le same)
    obtain ⟨tail,eq⟩ := ih prev
    refine ⟨tail++Schedule.round (A (n+1)) (B (n+1)),?_⟩
    rw [Schedule.rounds,eq,List.append_assoc]

theorem eligible_at_alt {A B : Nat → List Model} {t : Nat} {D : Model}
    (tail : List Step)
    (eligible : Eligible (Schedule.rounds A B (t+1) ++ tail) (3*t+1) D) :
    D ∈ A (t+1) := by
  obtain ⟨xs,entry,inside⟩ := eligible
  rw [entry_prefix (entry_final_alt A B t) tail] at entry
  cases entry
  exact inside

theorem eligible_at_second {A B : Nat → List Model} {t : Nat} {D : Model}
    (tail : List Step)
    (eligible : Eligible (Schedule.rounds A B (t+1) ++ tail) (3*t+2) D) :
    D ∈ B (t+1) := by
  obtain ⟨xs,entry,inside⟩ := eligible
  rw [entry_prefix (entry_final_second A B t) tail] at entry
  cases entry
  exact inside

theorem not_eligible_derived {A B : Nat → List Model} {t : Nat} {D : Model}
    (tail : List Step)
    (eligible : Eligible (Schedule.rounds A B (t+1) ++ tail) (3*t) D) : False := by
  obtain ⟨xs,entry,inside⟩ := eligible
  rw [entry_prefix (entry_final_derived A B t) tail] at entry
  cases entry

/-- Materialize a `Listed` record from the same fee which produced the
scheduled model.  Exact literal equality, not merely isomorphism, is kept. -/
theorem listed_of_fee {o : Earlier.Orbit G steps} {i : Nat} {xs : List Fee}
    (level : o.level = i)
    {D : Model} (minimum : Series.Minimum D.group o.degree)
    (ell : o.ell = lab o.level D) (size : o.node.d = D.size)
    {fee : Fee} (source : fee ∈ xs) (model : fee.model = D) :
    Earlier.Listed o (items lab i xs) := by
  cases model
  have degree : fee.degree = o.degree :=
    FirstTag.Roster.minimum_unique fee.minimum minimum
  refine ⟨fee,?_,degree.symm,size⟩
  have mem := Sweep.mem_map_of source (fun f => (f,lab i f.model))
  rw [level] at ell
  rw [ell]
  exact mem

theorem alternating_match {r : Nat} {O : Fin r → Earlier.Orbit G (ModelList.plan ys zs K)}
    (ready : Catalogue.Ready lab O) {x : Fin r} {t : Nat}
    (level : (O x).level = 3*t+1) (within : t < DyadicCalendar.rounds K)
    (raw : ¬(O x).degree ≤ L → Successive.Raw W S (O x).node (O x).degree) :
    Earlier.Matches L W S (O x)
      (.alt (items lab (3*t+1) (ModelList.cut (ModelList.limit K (t+1)) ys))) := by
  by_cases small : (O x).degree ≤ L
  · exact .inl small
  apply Or.inr
  have valid := ready.valid x
  obtain ⟨_,D,p,eligible,onto,attached,ell,size,minimum,_⟩ := valid
  have current : Eligible (ModelList.plan ys zs K) (3*t+1) D := level ▸ eligible
  obtain ⟨tail,eq⟩ := rounds_prefix _ _ (Nat.succ_le_of_lt within)
  unfold ModelList.plan at current
  rw [eq] at current
  have models := eligible_at_alt tail current
  obtain ⟨fee,source,fit,model⟩ := (ModelList.listed ys K (t+1) D).mp models
  have mem : fee ∈ ModelList.cut (ModelList.limit K (t+1)) ys :=
    (ModelList.selected _ _ _).mpr ⟨source,fit⟩
  exact ⟨listed_of_fee level minimum ell size mem model,raw small⟩

theorem second_match {r : Nat} {O : Fin r → Earlier.Orbit G (ModelList.plan ys zs K)}
    (ready : Catalogue.Ready lab O) {x : Fin r} {t : Nat}
    (level : (O x).level = 3*t+2) (within : t < DyadicCalendar.rounds K) :
    Earlier.Matches L W S (O x)
      (.second (items lab (3*t+2) (ModelList.cut (ModelList.limit K (t+1)) zs))) := by
  by_cases small : (O x).degree ≤ L
  · exact .inl small
  apply Or.inr
  have valid := ready.valid x
  obtain ⟨_,D,p,eligible,onto,attached,ell,size,minimum,_⟩ := valid
  have current : Eligible (ModelList.plan ys zs K) (3*t+2) D := level ▸ eligible
  obtain ⟨tail,eq⟩ := rounds_prefix _ _ (Nat.succ_le_of_lt within)
  unfold ModelList.plan at current
  rw [eq] at current
  have models := eligible_at_second tail current
  obtain ⟨fee,source,fit,model⟩ := (ModelList.listed zs K (t+1) D).mp models
  have mem : fee ∈ ModelList.cut (ModelList.limit K (t+1)) zs :=
    (ModelList.selected _ _ _).mpr ⟨source,fit⟩
  exact listed_of_fee level minimum ell size mem model

theorem at_cons {q : Earlier.Slot → Prop} {i k : Nat} {x : Earlier.Slot}
    {xs : List Earlier.Slot} :
    Earlier.At q i k (x::xs) = if i = k then q x else Earlier.At q i (k+1) xs := rfl

theorem forget_append : ∀ xs ys : List IndexedSlot,
    forget lab (xs++ys) = forget lab xs ++ forget lab ys := by
  intro xs ys
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons _) ih

theorem at_append_left {q : Earlier.Slot → Prop} {i k : Nat} :
    ∀ {xs : List Earlier.Slot}, Earlier.At q i k xs →
      ∀ ys, Earlier.At q i k (xs++ys) := by
  intro xs
  induction xs generalizing k with
  | nil => intro bad; cases bad
  | cons x xs ih =>
    intro before ys
    rw [at_cons] at before
    change (if i = k then q x else Earlier.At q i (k+1) (xs++ys))
    by_cases same : i = k
    · rw [ite_eq_left same] at before ⊢
      exact before
    · rw [ite_eq_right same] at before ⊢
      exact ih before ys

theorem at_append_right {q : Earlier.Slot → Prop} {xs ys : List Earlier.Slot}
    {i k : Nat} (bound : k+xs.length ≤ i)
    (after : Earlier.At q i (k+xs.length) ys) :
    Earlier.At q i k (xs++ys) := by
  induction xs generalizing k with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at bound after
    exact after
  | cons x xs ih =>
    have forward : i ≠ k := by
      intro eq
      subst i
      have pos : 0 < (x::xs).length := by
        rw [List.length_cons]
        exact Nat.zero_lt_succ _
      have lt : k < k+(x::xs).length := Nat.lt_add_of_pos_right pos
      exact (Nat.lt_irrefl k (Nat.lt_of_lt_of_le lt bound)).elim
    have index : k+(x::xs).length = (k+1)+xs.length := by
      rw [List.length_cons,Nat.add_comm (List.length xs) 1,Nat.add_assoc]
    rw [List.cons_append,at_cons,ite_eq_right forward]
    rw [index] at bound after
    exact ih bound after

theorem at_materialize_head {q : Earlier.Slot → Prop} {edge : IndexedSlot}
    {edges : List IndexedSlot} (good : q (Earlier.RootSlots.materialize lab edge)) :
    Earlier.At q edge.level edge.level (forget lab (edge::edges)) := by
  rw [forget,at_cons,ite_eq_left rfl]
  exact good

theorem at_materialize_tail {q : Earlier.Slot → Prop} {edge : IndexedSlot}
    {edges : List IndexedSlot} {i k : Nat} (ne : i ≠ k)
    (after : Earlier.At q i (k+1) (forget lab edges)) :
    Earlier.At q i k (forget lab (edge::edges)) := by
  rw [forget,at_cons,ite_eq_right ne]
  exact after

theorem at_slotRound_alt {q : Earlier.Slot → Prop} {A B : List Fee} {t : Nat}
    (good : q (.alt (items lab (3*t+1) A))) :
    Earlier.At q (3*t+1) (3*t) (forget lab (slotRound (3*t) A B)) := by
  apply at_materialize_tail (i:=3*t+1) (k:=3*t)
    (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide : 0 < 1)))
  exact at_materialize_head (lab:=lab) (q:=q)
    (edge:=⟨3*t+1,.alt,A⟩) good

theorem at_slotRound_second {q : Earlier.Slot → Prop} {A B : List Fee} {t : Nat}
    (good : q (.second (items lab (3*t+2) B))) :
    Earlier.At q (3*t+2) (3*t) (forget lab (slotRound (3*t) A B)) := by
  apply at_materialize_tail (i:=3*t+2) (k:=3*t)
    (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide : 0 < 2)))
  apply at_materialize_tail (i:=3*t+2) (k:=3*t+1)
    (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide : 0 < 1)))
  exact at_materialize_head (lab:=lab) (q:=q)
    (edge:=⟨3*t+2,.second,B⟩) good

theorem at_scheduled_aux {r : Nat}
    {O : Fin r → Earlier.Orbit G (ModelList.plan ys zs K)}
    (ready : Catalogue.Ready lab O)
    (raw : ∀ x t, t < DyadicCalendar.rounds K → (O x).level = 3*t+1 →
      ¬(O x).degree ≤ L → Successive.Raw W S (O x).node (O x).degree)
    {x : Fin r} : ∀ t, t ≤ DyadicCalendar.rounds K → (O x).level < 3*t →
      Earlier.At (Earlier.Matches L W S (O x)) (O x).level 0
        (forget lab (slotRounds ys zs K t)) := by
  intro t
  induction t with
  | zero => intro within lt; exact (Nat.not_lt_zero _ lt).elim
  | succ t ih =>
    intro within lt
    rw [slotRounds,forget_append]
    by_cases old : (O x).level < 3*t
    · exact at_append_left (ih (Nat.le_trans (Nat.le_succ t) within) old) _
    have lower : 3*t ≤ (O x).level := Nat.le_of_not_gt old
    have upper : (O x).level < 3*t+3 := by
      rw [Nat.mul_succ] at lt
      exact lt
    have currentWithin : t < DyadicCalendar.rounds K :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self t) within
    have oldLength : (forget lab (slotRounds ys zs K t)).length = 3*t := by
      rw [forget_length,slotRounds_length]
    refine at_append_right (k:=0) (xs:=forget lab (slotRounds ys zs K t))
      (ys:=forget lab (slotRound (3*t)
        (ModelList.cut (ModelList.limit K (t+1)) ys)
        (ModelList.cut (ModelList.limit K (t+1)) zs))) ?_ ?_
    · rw [oldLength,Nat.zero_add]
      exact lower
    · rw [oldLength,Nat.zero_add]
      rcases Nat.eq_or_lt_of_le lower with derived|above
      · rw [← derived]
        have valid := ready.valid x
        obtain ⟨_,D,p,eligible,onto,attached,ell,size,minimum,_⟩ := valid
        have current : Eligible (ModelList.plan ys zs K) (3*t) D := by
          rw [derived]
          exact eligible
        obtain ⟨tail,eq⟩ := rounds_prefix _ _ within
        unfold ModelList.plan at current
        rw [eq] at current
        exact (not_eligible_derived tail current).elim
      have oneLower : 3*t+1 ≤ (O x).level := Nat.succ_le_of_lt above
      rcases Nat.eq_or_lt_of_le oneLower with alternate|later
      · rw [← alternate]
        exact at_slotRound_alt
          (alternating_match ready alternate.symm currentWithin
            (raw x t currentWithin alternate.symm))
      have twoLower : 3*t+2 ≤ (O x).level := Nat.succ_le_of_lt later
      have eq : (O x).level = 3*t+2 :=
        Nat.le_antisymm (Nat.le_of_lt_succ upper) twoLower
      rw [eq]
      exact at_slotRound_second (second_match ready eq currentWithin)

/-- The canonical generated slot list supplies the earlier inversion plan
when every large alternating orbit has its checked raw reader data. -/
theorem scheduled_plan {r : Nat}
    {O : Fin r → Earlier.Orbit G (ModelList.plan ys zs K)}
    (ready : Catalogue.Ready lab O)
    (raw : ∀ x t, t < DyadicCalendar.rounds K → (O x).level = 3*t+1 →
      ¬(O x).degree ≤ L → Successive.Raw W S (O x).node (O x).degree) :
    Earlier.Plan L W S O 0 (forget lab (scheduledSlots ys zs K)) := by
  intro x ge
  have lt : (O x).level < 3*DyadicCalendar.rounds K := by
    have bound : (O x).level < (ModelList.plan ys zs K).length := ready.level x
    unfold ModelList.plan at bound
    rw [Schedule.round_length] at bound
    exact bound
  exact at_scheduled_aux ready raw (DyadicCalendar.rounds K) (Nat.le_refl _) lt

end SWP.RootSchedule
