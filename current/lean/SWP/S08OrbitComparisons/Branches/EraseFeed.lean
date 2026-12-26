import SWP.S08OrbitComparisons.Branches.EraseSix

/-! # Power cost independent of the proposed tail length -/

namespace SWP.Erase
open SWP.TailRead
open SWP.PositiveWalk SWP.Counting
open SWP.Affine (gp)
open SWP.Boundary (Stops Known)
open SWP.CosetReader (Wire)
variable {a b c d e f h k l m n p q r s t u v C H L M N Q R : Nat} {G : FinGroup n}
  {T : FinGroup m} {S : Fin b → Fin n} {Y : Fin a → Fin m} {g z : Fin n} {ι Ω Θ : Type}
  {I : Ω → ι → Bool} {i j : Int} {x : Fin d} {P : PositiveWord b} {w : PositiveWord c}
open SWP.AltInvert (Dictionary)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps}
open SWP.ControlGate (Board Place Values)
open SWP.Interval (power)
variable {Γ : Board O q N} {D : Gain.Pair l N}
variable {R₀ : Plan Γ S U Θ l}
variable {B₀ : PositiveWord b}
variable {X : Ω → OrbitData c d T Y}
variable {place : Place O T}
variable {P₀ : Θ × Fin r → Prop} {F₀ F₁ : Θ × Fin r → Fin m} {I₀ : Θ × Fin r → ι → Bool}
open SWP.ControlGate (price)
open SWP.CosetReader (Formula)
open SWP.SimultaneousLinear (ClassWidth)
variable {D : World d T Y p} {E : Θ × Fin r → World d T Y p} {w₃ : PositiveWord 3}
open SWP.Boundary (Frame Table)
variable {F₂ : Ω → Frame d a}

theorem Masks.word (b : Masks R₀ place Y L P₀) (data : Mixed.Data T Y C)
    (w : PositiveWord a) : Gives R₀ place (w.length*L) P₀ (fun _ => evalPositive T Y w) := by
  induction w with
  | nil =>
    obtain ⟨i,_⟩ := data.unit
    exact (b i).zero _
  | cons i w ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (b i).mul ih

theorem Masks.literal (b : Masks R₀ place Y L P₀) (data : Mixed.Data T Y C) (z) :
    Gives R₀ place (C*L) P₀ (fun _ => z) := by
  obtain ⟨w,l,rfl⟩ := data.spell z
  exact (b.word data w).mono (Nat.mul_le_mul_right _ l)

theorem Gives.assign (u : Gives R₀ place M P₀ F₀) (b : Masks R₀ place Y L P₀)
    (data : Mixed.Data T Y C) (i : Fin (m+1)) :
    Gives R₀ place (M+C*L) P₀ (fun ω => Alt.assign (F₀ ω) i) := by
  rcases Coord.split i with rfl | ⟨j,rfl⟩
  · exact (u.mono (Nat.le_add_right _ _)).same (fun _ _ => (Interval.last _ _).symm)
  exact ((b.literal data j).mono (Nat.le_add_left _ _)).same
    (fun _ _ => (Interval.earlier id _ _).symm)

theorem Gives.plain (u : Gives R₀ place M P₀ F₀) (b : Masks R₀ place Y L P₀)
    (data : Mixed.Data T Y C) (w : Alt.Plain m) :
    Gives R₀ place (w.length*(M+C*L)) P₀ (fun ω => Alt.value T (F₀ ω) w) := by
  induction w with
  | nil => exact u.zero _
  | cons t w ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    obtain ⟨i,e⟩ := t
    cases e with
    | false => exact (u.assign b data i).inv.mul ih
    | true => exact (u.assign b data i).mul ih

theorem Gives.power (u : Gives R₀ place M P₀ F₀) (b : Masks R₀ place Y L P₀)
    (data : Mixed.Data T Y C) (p : ClassicalPowers.Uniform T Q) (k) :
    Gives R₀ place (Q*(M+C*L)) P₀ (fun ω => gp T (F₀ ω) k) := by
  obtain ⟨w,h⟩ := p
  obtain ⟨le,e⟩ := h (.ofNat k)
  exact ((u.plain b data _).mono (Nat.mul_le_mul_right _ le)).same (fun _ _ => e _)

def longCost (C Q L M H : Nat) :=
  Q*((H+M)+C*L)+H+Q*(M+C*L)

theorem powers {F₂ : Θ × Fin r → Fin m} (b : Masks R₀ place Y L P₀)
    (data : Mixed.Data T Y C) (p : ClassicalPowers.Uniform T Q)
    (a : Gives R₀ place H P₀ F₀) (t : Gives R₀ place H P₀ F₁)
    (z : Gives R₀ place M P₀ F₂) (k) :
    Gives R₀ place (longCost C Q L M H) P₀
      (fun ω => sandwich T (T.mul (F₀ ω) (F₂ ω)) (F₂ ω) (F₁ ω) k) :=
  ((((a.mul z).power b data p k).mul t).mul (z.power b data p k).inv)

section

/-! ## Projecting an ordered product along the actual changing tour -/

namespace World
variable (X : World d T Y p)

def prefixRatio (w t u v) :=
  X.project (conjugate X.D.G (travel X w t u) (delta X.D.G X.D.S v))

def atSlot (w t u) :=
  X.project (conjugate X.D.G (travel X w t u) X.invChange)

def diffAt (w j) := X.project (tail X.D.G (X.ref w) (X.path w) j)

theorem append (w t u i) :
    travel X w t (u++[i]) = X.D.G.mul (travel X w t u) (X.D.S i) := by
  unfold travel path
  rw [word_eval_append,show evalPositive X.D.G X.D.S [i] = X.D.S i from X.D.G.mul_one _,
    X.D.G.mul_assoc]

theorem empty (w t u) : X.prefixRatio w t u [] = T.one := by
  rw [prefixRatio,delta,evalPositive,evalPositive,equal,conjugate_identity,X.point.one]

theorem cons (w t u i v) :
    X.prefixRatio w t u (i::v) = T.mul
      (if i = left then X.atSlot w t u else T.one) (X.prefixRatio w t (u++[i]) v) := by
  have mem : X.H (ratio X.D.G (base (X.D.S plain) X.D.S i) (X.D.S i)) := by
    rw [slot_value]
    by_cases e : i = left
    · rw [ite_eq_left e]; exact X.change
    rw [ite_eq_right e]; exact X.point.group.1
  unfold prefixRatio
  rw [next,X.point.mul _ _ ((X.normal _ _).mpr mem)
    ((X.normal _ _).mpr (X.point.delta_mem X.change v)),slot_value,X.append]
  by_cases e : i = left
  · rw [ite_eq_left e,ite_eq_left e]; rfl
  rw [ite_eq_right e,ite_eq_right e,conjugate_identity,X.point.one]

theorem diff_zero (w) : X.diffAt w 0 = T.one := by
  rw [diffAt,tail,gp,gp,equal,X.point.one]

theorem diff_step (w t) :
    X.diffAt w (t+1) = T.mul (X.diffAt w t) (X.prefixRatio w t [] w) := by
  have mem : X.H (ratio X.D.G (X.ref w) (X.path w)) := X.point.delta_mem X.change w
  rw [diffAt,advance,X.point.mul _ _ (X.point.tail_mem mem t) ((X.normal _ _).mpr mem),
    prefixRatio,travel,show X.path [] = X.D.G.one from rfl,X.D.G.mul_one]
  rfl

theorem project_answer (w n) :
    X.project (X.targetValue w n) = T.mul (X.project X.startChange) (X.diffAt w n) :=
  X.point.mul _ _ (X.point.first_mem X.change _)
    (X.point.tail_mem (X.point.delta_mem X.change w) n)

theorem project_power {w n l} (ex : Exponent T s) (ret : X.hit w l)
    (e : n = l*s*k+t) :
    X.diffAt w n = sandwich T (T.mul (X.diffAt w (l*s)) (Entry X w s l))
      (Entry X w s l) (X.diffAt w t) k := by
  have m := X.point.delta_mem X.change w
  exact (X.point.reduce (X.point.tail_mem m _) (X.point.tail_mem m _)
    (X.returns ex ret) e).2

end World

end

/-! ## Spelling both short products with a shared signed script -/

def Offered (R : Plan Γ S U Θ l) (place : Place O T) (w : PositiveWord 3)
    (E : Θ × Fin r → World d T Y p) (P : Θ × Fin r → Prop) (L : Nat) :=
  ∀ t u, TwoEnds.Prefix u w → Gives R place L P (fun ω => (E ω).atSlot w t u)

theorem Offered.part (b : Offered R₀ place w₃ E P₀ L)
    (t) {u v} (eq : w₃ = u++v) :
    Gives R₀ place (v.length*L) P₀ (fun ω => (E ω).prefixRatio w₃ t u v) := by
  induction v generalizing u with
  | nil =>
    exact ((b t _ ⟨_,eq⟩).zero _).same (fun ω _ => ((E ω).empty _ _ _).symm)
  | cons i v ih =>
    have a := b t u ⟨_,eq⟩
    have c := ih (u:=u++[i]) (by rw [Transport.assoc]; exact eq)
    have first : Gives R₀ place L P₀ (fun ω =>
        if i = left then (E ω).atSlot w₃ t u else T.one) := by
      by_cases h : i = left
      · exact a.same (fun _ _ => (ite_eq_left h).symm)
      exact (a.zero _).same (fun _ _ => (ite_eq_right h).symm)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (first.mul c).same (fun ω _ => ((E ω).cons _ _ _ _ _).symm)

theorem Offered.product (b : Offered R₀ place w₃ E P₀ L) (t) :
    Gives R₀ place (t*(w₃.length*L)) P₀ (fun ω => (E ω).diffAt w₃ t) := by
  induction t with
  | zero =>
    exact ((b 0 [] ⟨w₃,rfl⟩).zero _).same (fun ω _ => ((E ω).diff_zero _).symm)
  | succ t ih =>
    rw [Nat.succ_mul]
    exact (ih.mul (b.part t (u:=[]) (v:=w₃) rfl)).same
      (fun ω _ => ((E ω).diff_step w₃ t).symm)

structure Parts (R : Plan Γ S U Θ l) (place : Place O T) (Y : Fin a → Fin m)
    (w : PositiveWord 3) (E : Θ × Fin r → World d T Y p) (L M s : Nat)
    (j : Fin d) : Prop where
  mask : Masks R place Y L (fun ω => (E ω).period w j)
  first : Gives R place M (fun ω => (E ω).period w j)
    (fun ω => (E ω).project (E ω).startChange)
  beta : Gives R place M (fun ω => (E ω).period w j)
    (fun ω => Entry (E ω) w s (j.val+1))
  slots : Offered R place w E (fun ω => (E ω).period w j) M

def charge (C Q L M d s len : Nat) :=
  M+longCost C Q L M (d*s*(len*M))

theorem Parts.answer {j : Fin d} (b : Parts R₀ place Y w₃ E L M s j)
    (data : Mixed.Data T Y C) (powers : ClassicalPowers.Uniform T Q)
    (ex : Exponent T s) (pos : 0 < s) (n) :
    Gives R₀ place (charge C Q L M d s w₃.length) (fun ω => (E ω).period w₃ j)
      (fun ω => (E ω).project ((E ω).targetValue w₃ n)) := by
  obtain ⟨q,t,e,lt⟩ := Affine.remainder (Nat.mul_pos (Nat.succ_pos j.val) pos) n
  have le := Nat.mul_le_mul_right s j.isLt
  have h := Erase.powers b.mask data powers
    ((b.slots.product _).mono (Nat.mul_le_mul_right _ le))
    ((b.slots.product t).mono (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt lt) le))) b.beta q
  apply (b.first.mul h).same
  intro ω valid
  rw [(E ω).project_answer,(E ω).project_power ex (w:=w₃) (l:=j.val+1) valid.2.1 e]

/-! ## Assembling the selected answer without consulting the left choice -/

def pointCost (C Q a L h k d s len : Nat) :=
  let price := price L (levels h k+1)
  d*charge C Q price (unitCost C a price) d s len

theorem parts (data : Mixed.Data T Y C) (c : Masks R₀ place Y L Always)
    (sig : Signals R₀ place Y L I₀) (ex : Exponent T s)
    (obs : Views I₀ h E w₃) (mv : Moves I₀ h E) (sz : d ≤ 2^k) (few : a ≤ 2^k)
    (j : Fin d) :
    Parts R₀ place Y w₃ E (price L (levels h k+1))
      (unitCost C a (price L (levels h k+1))) s j := by
  have test := (obs.period sz j).mono (fits h k).2.1
  have pad := test.mono (Nat.le_succ _)
  have home : Seen I₀ h E (fun ω => (E ω).D.G.one) := obs.copy 0
  have opening := (mv.opening home sz few).under test (fits h k).2.2.1
  refine ⟨compile data c sig pad,table data c sig pad opening,
    table data c sig pad (obs.beta ex sz j),?_⟩
  intro t u pre
  exact table data c sig pad ((mv.slot (obs t u pre) sz few).under test (fits h k).2.2.2)

theorem point (data : Mixed.Data T Y C) (c : Masks R₀ place Y L Always)
    (sig : Signals R₀ place Y L I₀) (ex : Exponent T s) (pos : 0 < s)
    (pow : ClassicalPowers.Uniform T Q)
    (obs : Views I₀ h E w₃) (mv : Moves I₀ h E) (sz : d ≤ 2^k) (few : a ≤ 2^k) (n) :
    R₀.Written (pointCost C Q a L h k d s w₃.length)
      (fun θ x => place.put x ((E (θ,x)).project ((E (θ,x)).targetValue w₃ n))) := by
  have b : Gives R₀ place (pointCost C Q a L h k d s w₃.length) Always
      (fun ω => (E ω).project ((E ω).targetValue w₃ n)) := by
    apply select (D:=fun j ω => (E ω).period w₃ j)
    · exact fun j => (parts data c sig ex obs mv sz few j).answer data pow ex pos n
    · exact fun ω => (E ω).unique _
    exact fun ω => ⟨fun _ => trivial,fun _ => (E ω).has_period w₃⟩
  obtain ⟨v,w,h⟩ := b
  exact rewrite_values w (fun θ x top => ((h θ x top).resolve_right
    (fun bad => bad.1 trivial)).2)

section
variable {ι' Ω' : Type} {P₂ : Ω → Prop} {I' : Ω' → ι' → Bool} {D₂ : Ω → Boundary.Table d a}
variable {s₃ : Stops w₃} {R₃ : Plan Γ S U Θ w₃.length} {record : Fin r → ι → Bool}
variable {a₃ : Θ → Dictionary b 3}

/-! ## Combining stored end readings with the new virtual tour -/

def rename (f : ι → ι') : Formula ι → Formula ι'
  | .bit i => .bit (f i)
  | .fixed b => .fixed b
  | .neg a => .neg (rename f a)
  | .both a b => .both (rename f a) (rename f b)
  | .either a b => .either (rename f a) (rename f b)

theorem relabel (f : ι → ι') (g : Ω' → Ω) (e : ∀ x i, I' x (f i) = I (g x) i)
    (w : Wire I h P₂) : Wire I' h (fun x => P₂ (g x)) := by
  obtain ⟨b,s,t⟩ := w
  have len : (rename f b).depth = b.depth := by
    clear t s
    induction b with
    | bit | fixed => rfl
    | neg a ih => rw [rename,Formula.depth,ih]; rfl
    | both a b u v | either a b u v => rw [rename,Formula.depth,u,v]; rfl
  refine ⟨rename f b,len ▸ s,?_⟩
  intro x
  apply Iff.trans _ (t _)
  clear t s len
  induction b with
  | bit i => rw [rename,Formula.eval,e]; exact Iff.rfl
  | fixed => exact Iff.rfl
  | neg a ih => exact not_congr ih
  | both a b u v => exact and_congr u v
  | either a b u v => exact or_congr u v

theorem relabel_table (f : ι → ι') (g : Ω' → Ω)
    (e : ∀ x i, I' x (f i) = I (g x) i) (w : Known I h D₂) :
    Known I' h (fun x => D₂ (g x)) :=
  ⟨fun _ _ => relabel f g e (w.point _ _),fun _ _ _ => relabel f g e (w.turn _ _ _)⟩

def feed (E : Θ × Fin r → World d T Y p) (s : Stops w₃) (record : Fin r → ι → Bool)
    (ω : Θ × Fin r) : Sum ι (Port w₃ d a) → Bool
  | .inl j => record ω.2 j
  | .inr j => input (fun x => (E x).D) s ω j

theorem stored (ok : Situated R₃ a₃ s₃ B₀) (ne : w₃ ≠ [])
    (stock : ControlGate.Stock Γ place Y record) :
    Signals R₃ place Y 1 (fun x : Θ × Fin r => record x.2) := by
  intro i j
  have b := present ok (stock.record i j) ne (u:=[]) ⟨w₃,rfl⟩ 0
  refine ⟨_,b,?_⟩
  intro θ x top
  have h (v : Values O) : readAt G O S a₃ w₃ v 0 [] θ x = v x := by
    change conjugate _ ((O x).ψ (G.mul G.one G.one)) _ = _
    rw [G.one_mul,(O x).node.action.one,conjugate_one]
  rw [h]
  by_cases e : record x i = true
  · exact .inl ⟨e,ite_eq_left e⟩
  exact .inr ⟨e,ite_eq_right e⟩

theorem signals (ok : Situated R₃ a₃ s₃ B₀) (ne : w₃ ≠ [])
    (stock : ControlGate.Stock Γ place Y record) (obs : Readings w₃ R₃ place (fun x => (E x).D))
    (simple : SimpleQuotients.NonabelianSimple T) (data : Mixed.Data T Y C) (ore : Mixed.Ore T)
    (width : ClassWidth v) (fit : a ≤ 2^k) :
    Signals R₃ place Y (1+cost C v k) (feed E s₃ record) := by
  intro i
  cases i with
  | inl j => exact (stored ok ne stock j).mono (Nat.le_add_right _ _)
  | inr j =>
    exact (pulses obs s₃ (constants ok ne stock.full) simple data ore width fit j).mono
      (Nat.le_add_left _ _)

end

end SWP.Erase
