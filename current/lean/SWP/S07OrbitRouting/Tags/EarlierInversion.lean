import SWP.S07OrbitRouting.Tags.EarlierOrder

/-! # Simultaneous correctness by induction over the inversion trace -/

namespace SWP.Earlier
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step term)
open SWP.AltInvert (Dictionary)
open SWP.Successive (Run Level Row Short Ready Update)
open SWP.DyadicCalendar (ceilLog)
variable {a b c e h i j k l m n r s t u w C L K M H : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin a → Fin n} {W : Dictionary a r} {I J B : Dictionary a a} {steps : List Step}
  {zs : List Level} {rows : List (Row a)}
variable {O : Fin b → Orbit G steps} {x y z : Fin b} {xs : List (PositiveWord a)}
  {D E F : Fin b → Nat}
variable {ss : List Slot}

structure Setup (K : Nat) (o : Orbit G steps) : Prop where
  fit : o.node.b ≤ K*K
  degree : Section.Degree o.node.T o.degree
  bound : o.degree ≤ K
  outer : Outer.OuterDegreeInput o.node.T

def At (q : Slot → Prop) (i : Nat) : Nat → List Slot → Prop
  | _, [] => False
  | k, s::ss => if i = k then q s else At q i (k+1) ss

def Plan (L : Nat) (W : Dictionary a r) (S : Fin a → Fin n)
    (O : Fin b → Orbit G steps) (k : Nat) (ss : List Slot) :=
  ∀ x, k ≤ (O x).level → At (Matches L W S (O x)) (O x).level k ss

def Done (S : Fin a → Fin n) (O : Fin b → Orbit G steps) (D E : Fin b → Nat)
    (M H k : Nat) (I : Dictionary a a) :=
  ∀ x, Selected O D E M H x → (O x).level < k → (O x).good S I

theorem Plan.next {slot : Slot} (p : Plan L W S O k (slot::ss)) :
    Plan L W S O (k+1) ss := by
  intro x lt
  have q := p x (Nat.le_of_lt lt)
  rw [At,ite_eq_right (Nat.ne_of_gt lt)] at q
  exact q

theorem advance (t : Tags L S O xs D E F) (sch : Projective.Schreier) (cat : Catalogue O)
    (ready : ∀ x, Setup K (O x)) {slot : Slot} (plan : Plan L W S O k (slot::ss))
    (u : Update K L H h C W (read L M slot) I J)
    (errors : Simple (read L M slot) → ∀ i, Loops.err I i ∈ xs)
    (done : Done S O D E M H k I) : Done S O D E M H (k+1) J := by
  intro x sel le
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ le) with eq | lt
  · have matchx := plan x (Nat.le_of_eq eq.symm)
    rw [At,ite_eq_left eq] at matchx
    obtain ⟨simple,cov⟩ := Matches.covers matchx (t.pays sel).1
    have past (y) (p : Prior O y x) := done y (sel.down p) (Nat.lt_of_lt_of_eq p.lt eq)
    have r := ready x
    have ok : Ready K H (O x).degree S I (O x).node :=
      ⟨r.fit,r.degree,r.bound,r.outer,t.orders sch cat sel past (errors simple)⟩
    exact u.solves _ _ _ _ _ (term G steps (O x).level) _ _ _ _ _ _ ok cov
  exact u.preserves.success (done x sel lt)

theorem trace (t : Tags L S O xs D E F) (sch : Projective.Schreier) (cat : Catalogue O)
    (ready : ∀ x, Setup K (O x)) (run : Run K L H h C W zs I rows B)
    (which : zs = ss.map (read L M)) (plan : Plan L W S O k ss)
    (inside : ∀ w ∈ samples rows, w ∈ xs) (done : Done S O D E M H k I) :
    ∀ x, Selected O D E M H x → (O x).good S B := by
  induction run generalizing ss k with
  | nil I =>
    cases ss with
    | cons _ _ => cases which
    | nil =>
      intro x sel
      rcases Nat.lt_or_ge (O x).level k with lt | ge
      · exact done x sel lt
      exact False.elim (plan x ge)
  | @cons z zs I J rows B u run ih =>
    cases ss with
    | nil => cases which
    | cons slot ss =>
      rw [List.map_cons] at which
      obtain ⟨e,tail⟩ := List.cons.inj which
      subst z
      have next := advance t sch cat ready plan u
        (fun q i => inside _ (samples_head q i)) done
      exact ih tail plan.next (fun w hw => inside w (samples_tail _ hw)) next

section
open SWP.Successive (blank limit Alphabet Valid)

/-! ## A numerical run, fixed before any test on the point group -/

structure Costs (K h C s t M H : Nat) (ss : List Slot) : Prop where
  pos : 0 < M
  first : M ≤ K^t
  point : 0 < H
  second : H ≤ K^h
  prime : Assigned (ceilLog K) ss
  distinct : Distinct (paid (ceilLog K) M ss)
  priced : Valid C (ss.map (read (ceilLog K) M))
  length : ss.length ≤ s*ceilLog K

structure Certificate (K h C s t M H : Nat) (W : Dictionary a r) (ss : List Slot)
    (rows : List (Row a)) (B : Dictionary a a) : Prop where
  history : Run K (ceilLog K) H h C W (ss.map (read (ceilLog K) M)) (blank a) rows B
  length : rows.length = ss.length
  cost : Short B (limit K h C s (t+t))
  before : ∀ row ∈ rows, Short row.2.1 (limit K h C s (t+t))
  after : ∀ row ∈ rows, Short row.2.2 (limit K h C s (t+t))
  count : (samples rows).length ≤ ss.length * a

theorem inversion (alpha : Alphabet K h W) (costs : Costs K h C s t M H ss) :
    ∃ rows B, Certificate K h C s t M H W ss rows B := by
  have size := Nat.le_trans costs.first (Successive.scale_le (DyadicCalendar.ceilLog_spec K).1 t)
  have fees := budget costs.prime costs.distinct costs.pos size
  have len : (ss.map (read (ceilLog K) M)).length ≤ s*ceilLog K := by
    rw [List.length_map]
    exact costs.length
  obtain ⟨rows,B,p,eq,last,all⟩ :=
    Successive.successive alpha costs.point costs.second costs.priced len fees
  have count := congrArg List.length eq
  rw [List.length_map,List.length_map] at count
  exact ⟨rows,B,p,count,last,fun r m => (all r m).1,fun r m => (all r m).2.1,
    Nat.le_trans (samples_length _) (Nat.le_of_eq (congrArg (· * a) count))⟩

/-- Success uses only membership of this run's errors in the common
list. All tags may therefore be formed after all runs have been fixed. -/
theorem Certificate.correct (p : Certificate K h C s t M H W ss rows B)
    (inside : ∀ w ∈ samples rows, w ∈ xs) (sch : Projective.Schreier) (cat : Catalogue O)
    (ready : ∀ x, Setup K (O x)) (plan : Plan (ceilLog K) W S O 0 ss)
    (tags : Tags (ceilLog K) S O xs D E F) (y : Fin b) (one : D y ∣ M) (two : E y ∣ H)
    (x : Fin b) (earlier : Prior O x y) : (O x).good S B :=
  trace tags sch cat ready p.history rfl plan inside
    (fun _ _ lt => (Nat.not_lt_zero _ lt).elim) x ⟨y,earlier,one,two⟩

theorem gather {α : Type} (g : Fin k → List α) (le : ∀ i, (g i).length ≤ u) :
    ∃ l : List α, l.length ≤ k * u ∧ (∀ i, ∀ z ∈ g i, z ∈ l) ∧
      (∀ z ∈ l, ∃ i, z ∈ g i) := by
  induction k with
  | zero =>
    exact ⟨[],Nat.zero_le _,fun i => Fin.elim0 i,fun _ h => nomatch h⟩
  | succ k ih =>
    obtain ⟨l,len,inc,out⟩ := ih (fun i => g i.castSucc) (fun i => le _)
    refine ⟨l ++ g (Fin.last k),?_,?_,?_⟩
    · rw [List.length_append,Nat.succ_mul]
      exact Nat.add_le_add len (le _)
    · intro i z mem
      rcases Coord.split i with rfl | ⟨j,rfl⟩
      · exact Sampling.mem_append_right _ mem
      exact Sampling.mem_append_left (inc j z mem) _
    intro z mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨i,hi⟩ := out z h
      exact ⟨i.castSucc,hi⟩
    exact ⟨Fin.last k,h⟩

end

section
open SWP.Successive (blank limit Alphabet Valid)
variable {A Q : Fin k → Nat} {rs : Fin k → List (Row a)} {bs : Fin k → Dictionary a a}

/-! ## Lemma 7.6, numerical runs invert all strict prerequisites simultaneously -/

structure Family (K h C s t : Nat) (W : Dictionary a r) (ss : List Slot)
    (A Q : Fin k → Nat) (rs : Fin k → List (Row a)) (bs : Fin k → Dictionary a a)
    (xs : List (PositiveWord a)) : Prop where
  run : ∀ i, Certificate K h C s t (A i) (Q i) W ss (rs i) (bs i)
  count : xs.length ≤ k * (ss.length * a)
  inside : ∀ i, ∀ w ∈ samples (rs i), w ∈ xs
  only : ∀ w ∈ xs, ∃ i, w ∈ samples (rs i)

/-- All final dictionaries and all sampled error words are chosen
before the group, the orbit catalogue, and either tag. The index may
enumerate any finite rectangle of permitted run parameters. -/
theorem runs (alpha : Alphabet K h W) (costs : ∀ i, Costs K h C s t (A i) (Q i) ss) :
    ∃ rs bs xs, Family K h C s t W ss A Q rs bs xs := by
  obtain ⟨c,ok⟩ := CosetWords.finite_selection
    (fun i (p : List (Row a) × Dictionary a a) => Certificate K h C s t (A i) (Q i) W ss p.1 p.2)
    (fun i => by
      obtain ⟨rows,B,h⟩ := inversion alpha (costs i)
      exact ⟨(rows,B),h⟩)
  obtain ⟨xs,le,inside,only⟩ := gather (fun i => samples (c i).1) (fun i => (ok i).count)
  exact ⟨fun i => (c i).1,fun i => (c i).2,xs,ok,le,inside,only⟩

theorem Family.earlier (p : Family K h C s t W ss A Q rs bs xs)
    (sch : Projective.Schreier) (cat : Catalogue O)
    (ready : ∀ x, Setup K (O x)) (plan : Plan (ceilLog K) W S O 0 ss)
    (tags : Tags (ceilLog K) S O xs D E F) (i) (y)
    (one : D y ∣ A i) (two : E y ∣ Q i) (x) (pr : Prior O x y) :
    (O x).good S (bs i) :=
  (p.run i).correct (p.inside i) sch cat ready plan tags y one two x pr

end

end SWP.Earlier
