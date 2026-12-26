import SWP.S08OrbitComparisons.Branches.EraseRatio

/-! # Boolean tests with one script for the entire family -/

namespace SWP.Erase
open SWP.TailRead
open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.Boundary (Stops Read)
open SWP.CosetReader (Wire)
variable {a b c d e f h k l m n p q r s t u v C L M N R : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {A : Action G d} {Y : Fin a → Fin m} {z : Fin n} {ι Ω Θ : Type}
  {I : Ω → ι → Bool} {i j : Int} {x y : Fin d} {P : PositiveWord b} {w : PositiveWord c}
open SWP.AltInvert (Dictionary)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps}
open SWP.Prepare (combine)
open SWP.ControlGate (Board Place)
variable {Γ : Board O q N} {D : Gain.Pair l N}
variable {R₀ : Plan Γ S U Θ l}
variable {letters : Θ → Dictionary b c} {B₀ : PositiveWord b} {s₀ : Stops w}
variable {F : Ω → Boundary.Table d a}
variable {R₁ : Plan Γ S U Θ w.length} {place : Place O T}
variable {Ξ : Θ × Fin r → OrbitData c d T Y}
variable {P₀ P₁ : Θ × Fin r → Prop} {F₀ : Θ × Fin r → Fin m} {I₀ : Θ × Fin r → ι → Bool}
open SWP.ControlGate (inverted transport Confined)

theorem Masks.mono (a : Masks R₀ place Y L P₀) (b : L ≤ M) :
    Masks R₀ place Y M P₀ := fun i => (a i).mono b

theorem Masks.congr (a : Masks R₀ place Y L P₀)
    (iff : ∀ θ x, Γ.top x → (P₀ (θ,x) ↔ P₁ (θ,x))) : Masks R₀ place Y L P₁ := by
  intro i
  obtain ⟨v,w,h⟩ := a i
  refine ⟨_,w,?_⟩
  intro θ x top
  rcases h θ x top with ⟨p,e⟩|⟨p,e⟩
  · exact .inl ⟨(iff θ x top).mp p,e⟩
  exact .inr ⟨fun a => p ((iff θ x top).mpr a),e⟩

theorem Masks.neg (a : Masks R₀ place Y L P₀) (c : Masks R₀ place Y M Always) :
    Masks R₀ place Y (M+L) (fun ω => ¬P₀ ω) := by
  intro i
  obtain ⟨v,w,h⟩ := a i
  obtain ⟨u,s,q⟩ := c i
  refine ⟨_,join s (invert w),?_⟩
  intro θ x top
  have d := ((q θ x top).resolve_right (fun b => b.1 trivial)).2
  dsimp only at d ⊢
  rcases h θ x top with ⟨p,e⟩|⟨p,e⟩
  · exact .inr ⟨fun t => t p,by rw [combine,inverted,d,e,(O x).A.mul_inv]⟩
  exact .inl ⟨p,by rw [combine,inverted,d,e,inv_one,(O x).A.mul_one]⟩

theorem Masks.both (a : Masks R₀ place Y L P₀) (b : Masks R₀ place Y L P₁)
    (data : Mixed.Data T Y C) : Masks R₀ place Y (4*L) (fun ω => P₀ ω ∧ P₁ ω) := by
  intro i
  obtain ⟨j,k,r⟩ := data.comm i
  obtain ⟨v,w,h⟩ := a j
  obtain ⟨u,s,q⟩ := b k
  rw [show 4*L = L+L+L+L by rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,Nat.one_mul]]
  refine ⟨fun θ => ControlGate.bracket O (v θ) (u θ),join (conj w s) (invert s),?_⟩
  intro θ x top
  dsimp only
  rcases h θ x top with ⟨p,e⟩|⟨p,e⟩ <;> rcases q θ x top with ⟨t,d⟩|⟨t,d⟩
  · exact .inl ⟨⟨p,t⟩,by rw [ControlGate.bracket,e,d,← place.bracket,r]⟩
  · exact .inr ⟨fun y => t y.2,by rw [ControlGate.bracket,d,Mixed.right_zero]⟩
  · exact .inr ⟨fun y => p y.1,by rw [ControlGate.bracket,e,Mixed.left_zero]⟩
  exact .inr ⟨fun y => p y.1,by rw [ControlGate.bracket,e,Mixed.left_zero]⟩

theorem Masks.either (a : Masks R₀ place Y L P₀) (b : Masks R₀ place Y L P₁)
    (data : Mixed.Data T Y C) (c : Masks R₀ place Y L Always) :
    Masks R₀ place Y (9*L) (fun ω => P₀ ω ∨ P₁ ω) := by
  have e : L+4*(L+L) = 9*L := by
    rw [← Nat.two_mul,← Nat.mul_assoc,Nat.add_comm]
    exact (Nat.succ_mul 8 L).symm
  rw [← e]
  apply (((a.neg c).both (b.neg c) data).neg c).congr
  intro θ x top
  obtain ⟨i,_⟩ := data.unit
  constructor
  · intro n
    rcases (a i).cases θ top with yes | no
    · exact .inl yes
    exact .inr (((b i).cases θ top).elim id (fun k => (n ⟨no,k⟩).elim))
  exact fun h z => h.elim z.1 z.2

section
open SWP.ControlGate (price room deeper branches raise)
open SWP.CosetReader (Formula)
open SWP.SimultaneousLinear (ClassWidth)

/-! ## From finite Boolean wires to common scripts -/

def Signals (R : Plan Γ S U Θ l) (p : Place O T) (Y : Fin a → Fin m) (L : Nat)
    (I : Θ × Fin r → ι → Bool) := ∀ i, Masks R p Y L (fun x => I x i = true)

theorem evaluate (data : Mixed.Data T Y C) (c : Masks R₀ place Y L Always)
    (bits : Signals R₀ place Y L I₀) (b : Formula ι) :
    Masks R₀ place Y (price L b.depth) (fun x => b.eval (I₀ x)) := by
  induction b with
  | bit i => exact (bits i).mono (room _ _)
  | fixed v =>
    cases v with
    | true => exact (c.mono (room _ _)).congr (fun _ _ _ => ⟨fun _ => rfl,fun _ => trivial⟩)
    | false =>
      intro i
      exact ⟨_,idle _ _,fun _ _ _ => .inr ⟨fun h => Bool.noConfusion h,rfl⟩⟩
  | neg b ih =>
    apply (ih.neg (c.mono (room _ _))).mono
    rw [← Nat.two_mul]
    exact deeper _ _ (by decide)
  | both b d left right =>
    obtain ⟨a,e⟩ := branches b.depth d.depth
    exact (((left.mono (raise a _)).both (right.mono (raise e _)) data).mono
      (deeper _ _ (by decide)))
  | either b d left right =>
    obtain ⟨a,e⟩ := branches b.depth d.depth
    exact (((left.mono (raise a _)).either (right.mono (raise e _)) data
      (c.mono (room _ _))).mono (deeper _ _ (by decide)))

theorem compile (data : Mixed.Data T Y C) (c : Masks R₀ place Y L Always)
    (bits : Signals R₀ place Y L I₀) (test : Wire I₀ h P₀) :
    Masks R₀ place Y (price L h) P₀ := by
  obtain ⟨f,le,e⟩ := test
  exact ((evaluate data c bits f).mono (raise le _)).congr (fun θ x _ => e (θ,x))

theorem constants {letters : Θ → Dictionary b c} (a : Situated R₁ letters s₀ B₀)
    (ne : w ≠ [])
    (stock : ∀ i, ControlGate.Supplied Γ (place.constant (Y i))) :
    Masks R₁ place Y 1 Always := by
  intro i
  have v := present a (stock i) ne (u:=[]) ⟨w,rfl⟩ 0
  refine ⟨_,v,?_⟩
  intro θ x top
  refine .inl ⟨trivial,?_⟩
  change conjugate _ ((O x).ψ (G.mul G.one G.one)) _ = _
  rw [G.one_mul,(O x).node.action.one,conjugate_one]
  rfl

/-! ## Reading a mixed word on a common mask -/

def Turns (R : Plan Γ S U Θ l) (place : Place O T) (Y : Fin a → Fin m)
    (L : Nat) (P : Θ × Fin r → Prop) (F : Θ × Fin r → Fin m) :=
  ∀ i, Gives R place L P (fun ω => conjugate T (F ω) (Y i))

theorem letter (c : Masks R₀ place Y L P₀) (t : Turns R₀ place Y L P₀ F₀)
    (a : Mixed.Letter a) :
    Gives R₀ place L P₀ (fun ω => Mixed.readLetter T Y (F₀ ω) a) := by
  obtain ⟨i,z,d⟩ := a
  cases z <;> cases d
  · exact (c i).inv
  · exact c i
  · exact (t i).inv
  · exact t i

theorem mixed (c : Masks R₀ place Y L P₀) (t : Turns R₀ place Y L P₀ F₀)
    (data : Mixed.Data T Y C) (w : Mixed.Word a) :
    Gives R₀ place (w.length*L) P₀ (fun ω => Mixed.eval T Y (F₀ ω) w) := by
  induction w with
  | nil =>
    obtain ⟨i,_⟩ := data.unit
    exact (c i).zero _
  | cons a w ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (letter c t a).mul ih

theorem read (c : Masks R₀ place Y L P₀) (t : Turns R₀ place Y L P₀ F₀)
    (data : Mixed.Data T Y C) : Gives R₀ place (C*L) P₀ F₀ := by
  obtain ⟨w,le,reads⟩ := data.reads
  exact ((mixed c t data w).mono (Nat.mul_le_mul_right _ le)).same (fun _ _ => reads _)

def Observe (R : Plan Γ S U Θ l) (place : Place O T) (M : Nat)
    (F : Θ × Fin r → Fin m) :=
  ∃ v, R.Written M v ∧ ∀ θ, Confined Γ place (v θ) (fun x => F (θ,x))

theorem Observe.turns (a : Observe R₀ place M F₀) (c : Masks R₀ place Y L P₀) :
    Turns R₀ place Y (M+L+M) P₀ F₀ := by
  intro i
  obtain ⟨v,w,h⟩ := a
  obtain ⟨u,s,q⟩ := c i
  refine ⟨_,conj w s,?_⟩
  intro θ x top
  dsimp only
  rcases q θ x top with ⟨p,e⟩|⟨p,e⟩
  · exact .inl ⟨p,by rw [transport,e]; exact h θ x top _⟩
  exact .inr ⟨p,by rw [transport,e,conjugate_identity]⟩

/-! ## Turning raw boundary observations into Boolean signals -/

def cost (C v k : Nat) := TwoEnds.lookupCost C v k * 3

theorem Observe.test (obs : Observe R₀ place 1 F₀) (c : Masks R₀ place Y 1 Always)
    (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C) (ore : Mixed.Ore T)
    (width : ClassWidth v) (fit : a ≤ 2^k)
    (mem : ∀ ω, ∃ j, Y j = F₀ ω) (y) :
    Masks R₀ place Y (cost C v k) (fun ω => F₀ ω = Y y) := by
  intro i
  obtain ⟨w,le,yes,no⟩ := TwoEnds.lookup simple data ore width fit y (Y i)
  have h := (mixed (c.mono (by decide : 1 ≤ 3)) (obs.turns c) data w).mono
    (Nat.mul_le_mul_right 3 le)
  obtain ⟨z,s,e⟩ := h
  refine ⟨_,s,?_⟩
  intro θ x top
  have d := ((e θ x top).resolve_right (fun bad => bad.1 trivial)).2
  dsimp only at d ⊢
  by_cases eq : F₀ (θ,x) = Y y
  · exact .inl ⟨eq,by rw [d,eq,yes]⟩
  obtain ⟨j,t⟩ := mem (θ,x)
  exact .inr ⟨eq,by rw [d,← t,no j (fun e => eq (t.symm.trans e)),place.one]⟩

abbrev Port (w : PositiveWord c) (d a : Nat) := Int × Pin w a d

def frame (Ξ : Θ × Fin r → OrbitData c d T Y) (s : Stops w) (i : Int)
    (t : Fin (w.length+1)) (ω) :=
  atFrame (Ξ ω) w i (TwoEnds.trace s t)

def input (Ξ : Θ × Fin r → OrbitData c d T Y) (s : Stops w) (ω) (p : Port w d a) :=
  decide ((frame Ξ s p.1 p.2.1 ω).read T Y p.2.2.1 p.2.2.2.1 = Y p.2.2.2.2)

theorem pulses (r : Readings w R₁ place Ξ) (s : Stops w) (c : Masks R₁ place Y 1 Always)
    (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C) (ore : Mixed.Ore T)
    (width : ClassWidth v) (fit : a ≤ 2^k) :
    Signals R₁ place Y (cost C v k) (input Ξ s) := by
  rintro ⟨i,t,j,z,y⟩
  have a : Observe R₁ place 1 (fun ω => (frame Ξ s i t ω).read T Y j z) :=
    r i _ (TwoEnds.valid s t) j z
  exact (a.test c simple data ore width fit
    (fun _ => TwoEnds.reading_mem data _ _ _) y).congr
      (fun _ _ _ => ⟨decide_eq_true,of_decide_eq_true⟩)

theorem raw (Ξ : Θ × Fin r → OrbitData c d T Y) (s : Stops w)
    {u : PositiveWord c} (pre : TwoEnds.Prefix u w) (i) :
    Read (input Ξ s) 0 T Y (fun ω => atFrame (Ξ ω) w i u) := by
  obtain ⟨t,rfl⟩ := TwoEnds.listed s pre
  intro j z y
  exact (Wire.bit (input Ξ s) (i,t,j,z,y)).congr
    (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩)

/-! ## Disjoint alternatives including empty and rejected tables -/

theorem Gives.merge (a : Gives R₀ place L P₀ F₀) (b : Gives R₀ place M P₁ F₀)
    (dis : ∀ ω, P₀ ω → ¬P₁ ω) :
    Gives R₀ place (L+M) (fun ω => P₀ ω ∨ P₁ ω) F₀ := by
  obtain ⟨v,w,h⟩ := a
  obtain ⟨u,s,q⟩ := b
  refine ⟨_,join w s,?_⟩
  intro θ x top
  dsimp only
  rcases h θ x top with ⟨p,e⟩|⟨p,e⟩ <;> rcases q θ x top with ⟨t,d⟩|⟨t,d⟩
  · exact (dis _ p t).elim
  · exact .inl ⟨.inl p,by rw [combine,e,d,(O x).A.mul_one]⟩
  · exact .inl ⟨.inr t,by rw [combine,e,d,(O x).A.one_mul]⟩
  exact .inr ⟨fun h => h.elim p t,by rw [combine,e,d,(O x).A.one_mul]⟩

theorem select {D : Fin p → Θ × Fin r → Prop} (a : ∀ i, Gives R₀ place L (D i) F₀)
    (dis : ∀ ω i j, D i ω → D j ω → i = j) (all : ∀ ω, (∃ i, D i ω) ↔ P₀ ω) :
    Gives R₀ place (p*L) P₀ F₀ := by
  have partials (k) (le : k ≤ p) :
      Gives R₀ place (k*L) (fun ω => ∃ i : Fin p, i.val < k ∧ D i ω) F₀ := by
    induction k with
    | zero =>
      exact ⟨_,idle _ _,fun _ _ _ => .inr
        ⟨fun ⟨_,lt,_⟩ => Nat.not_lt_zero _ lt,rfl⟩⟩
    | succ k ih =>
      let j : Fin p := ⟨k,le⟩
      have sep (ω) (h : ∃ i : Fin p, i.val < k ∧ D i ω) (hj : D j ω) : False := by
        obtain ⟨i,lt,hi⟩ := h
        exact Nat.ne_of_lt lt (congrArg Fin.val (dis ω i j hi hj))
      rw [Nat.succ_mul]
      apply ((ih (Nat.le_trans (Nat.le_succ _) le)).merge (a j) sep).change _ (fun _ _ => rfl)
      intro ω
      constructor
      · rintro (⟨i,lt,h⟩|h)
        · exact ⟨i,Nat.lt_succ_of_lt lt,h⟩
        exact ⟨j,Nat.lt_succ_self _,h⟩
      rintro ⟨i,lt,h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with e|l
      · have f : i = j := Fin.ext e
        rw [f] at h
        exact .inr h
      exact .inl ⟨i,l,h⟩
  apply (partials p (Nat.le_refl _)).change _ (fun _ _ => rfl)
  intro ω
  exact Iff.trans ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩⟩ (all ω)

theorem turns_from_tests (data : Mixed.Data T Y C)
    (masks : ∀ i j, Masks R₀ place Y L
      (fun ω => P₀ ω ∧ conjugate T (F₀ ω) (Y i) = Y j)) :
    Turns R₀ place Y (a*L) P₀ F₀ := by
  intro i
  apply select (D:=fun j ω => P₀ ω ∧ conjugate T (F₀ ω) (Y i) = Y j)
  · exact fun j => (masks i j j).same (fun _ h => h.2.symm)
  · exact fun _ j k x y => data.distinct j k (x.2.symm.trans y.2)
  intro ω
  obtain ⟨j,h⟩ := data.normal (F₀ ω) i
  exact ⟨fun ⟨_,p,_⟩ => p,fun p => ⟨j,p,h.symm⟩⟩

end

end SWP.Erase
