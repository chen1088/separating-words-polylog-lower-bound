import SWP.S08OrbitComparisons.Branches.EraseFeed

/-! # Deriving all views and moves from the stored and virtual boundary inputs -/

namespace SWP.Erase
open SWP.TailRead
open SWP.PositiveWalk SWP.Counting
open SWP.Affine (gp)
open SWP.Boundary (Stops Read Known)
open SWP.Transport (Universal)
open SWP.CosetReader (Wire)
open SWP.DyadicCalendar (ceilLog)

section
variable {a b c d e f h k l m n p q r s t u v C K H L N Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {Y : Fin a → Fin m} {g z : Fin n} {ι Ω Θ : Type} {i j : Int} {x y : Fin d}
  {P Z : PositiveWord b} {w : PositiveWord c}
open SWP.AltInvert (Dictionary expand)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.WordMerge (copies)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps} {J : PositiveWord b}
open SWP.ControlGate (Board Place Values)
open SWP.Interval (power)
variable {Γ : Board O q N} {D : Gain.Pair l N}
variable {v₀ : Θ → Values O}
variable {B₀ : PositiveWord b}
variable {X : Ω → OrbitData c d T Y} {F : Ω → Boundary.Table d a}
variable {place : Place O T}
variable {W : Fin c → Fin n}
open SWP.ControlGate (price)
open SWP.SimultaneousLinear (ClassWidth)
open SWP.Outer (Covers)
variable {D : World d T Y p} {E : Θ × Fin r → World d T Y p} {w₃ : PositiveWord 3}
open SWP.Boundary (Table)
variable {ι' Ω' : Type} {I' : Ω' → ι' → Bool}
variable {s₃ : Stops w₃} {R₃ : Plan Γ S U Θ w₃.length} {record : Fin r → ι → Bool}
variable {a₃ : Θ → Dictionary b 3}

def height (h k : Nat) := (h+Boundary.depth 0 k)+k+1

def Spacer (E : Θ × Fin r → World d T Y p) (record : Fin r → ι → Bool) (h : Nat) :=
  Known (fun ω : Θ × Fin r => record ω.2) h (fun ω => (E ω).D.book.table (E ω).K) ∧
    Known (fun ω : Θ × Fin r => record ω.2) h
      (fun ω => (E ω).D.book.table ((E ω).D.G.inv (E ω).K))

theorem sources (E : Θ × Fin r → World d T Y p) (s : Stops w₃)
    (univ : Universal K w₃) (le : d ≤ K) (sz : d ≤ 2^k) (few : a ≤ 2^k)
    (short : w₃.length ≤ 2^k) (simple : SimpleQuotients.NonabelianSimple T)
    (data : Mixed.Data T Y C) (sp : Spacer E record h) :
    Views (feed E s record) (height h k) E w₃ ∧ Moves (feed E s record) (height h k) E := by
  let F := feed E s record
  let X := fun ω => (E ω).D
  have convert (j) (ω) : F ω (.inr j) = input X s ω j := rfl
  have cv {P : Θ × Fin r → Prop} (f : Wire (input X s) 0 P) : Wire F 0 P :=
    relabel (.inr) id (fun ω j => convert j ω) f
  have raw' (t) u (pre : TwoEnds.Prefix u w₃) :
      Read F 0 T Y (fun ω => atFrame (X ω) w₃ t u) :=
    fun i z y => cv (raw X s pre t _ _ _)
  have zero (u) (pre : TwoEnds.Prefix u w₃) :
      Read F 0 T Y (fun ω => (X ω).view u) := by
    intro i z y
    exact (raw' 0 _ pre i z y).congr (fun ω => by dsimp only; rw [initial])
  obtain ⟨_,live⟩ := Boundary.live simple data
  have f (i) := TailRead.decode (X:=X) s univ le
    (fun t => (zero _ (TwoEnds.stops s t).1).visible live data.distinct few sz)
    (fun t => (zero _ (TwoEnds.stops s t).2).visible live data.distinct few sz)
    few short i
  have lo : Boundary.see 0 k ≤ Boundary.depth 0 k := by
    unfold Boundary.depth Boundary.forward
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
      (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)))
  constructor
  · apply views
    intro t u b
    have m := Nat.le_trans lo (Nat.le_add_left _ h)
    exact enlarge ((raw' _ _ b).visible live data.distinct few sz)
      (Nat.le_trans m (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)))
  have fix (j) (ω : Θ × Fin r) : F ω (.inl j) = record ω.2 j := rfl
  have base := Nat.le_add_left (Boundary.depth 0 k) h
  have a := relabel_table (I':=F) (.inl) id (fun ω j => fix j ω) sp.1
  have b := relabel_table (I':=F) (.inl) id (fun ω j => fix j ω) sp.2
  exact moves (fun i =>
    ⟨(f i).mono (Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)) base),
      (TailRead.invert i (f i) sz).mono base⟩)
    (a.mono (Nat.le_add_right _ _)) (b.mono (Nat.le_add_right _ _)) sz

end

section
variable {a b c d e f h k l m n p q r s t u v C K H L N Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {Y : Fin a → Fin m} {g z : Fin n} {ι Ω Θ : Type} {i j : Int} {x y : Fin d}
  {P Z : PositiveWord b} {w : PositiveWord c}
open SWP.AltInvert (Dictionary expand)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.WordMerge (copies)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps} {J : PositiveWord b}
open SWP.ControlGate (Board Place Values)
open SWP.Interval (power)
variable {Γ : Board O q N} {D : Gain.Pair l N}
variable {v₀ : Θ → Values O}
variable {B₀ : PositiveWord b}
variable {X : Ω → OrbitData c d T Y} {F : Ω → Boundary.Table d a}
variable {place : Place O T}
variable {W : Fin c → Fin n}
open SWP.ControlGate (price)
open SWP.SimultaneousLinear (ClassWidth)
open SWP.Outer (Covers)
variable {D : World d T Y p} {E : Θ × Fin r → World d T Y p} {w₃ : PositiveWord 3}
open SWP.Boundary (Table)
variable {ι' Ω' : Type} {I' : Ω' → ι' → Bool}
variable {s₃ : Stops w₃} {R₃ : Plan Γ S U Θ w₃.length} {record : Fin r → ι → Bool}
variable {a₃ : Θ → Dictionary b 3}
open Gate (Bound)

/-! ## Logarithmic depth and polynomial cost of a point -/

structure Small (K b h : Nat) : Prop where
  le : h ≤ b*ceilLog K

theorem Small.add (p : Small K c h) (q : Small K b k) :
    Small K (c+b) (h+k) :=
  ⟨by rw [Nat.add_mul]; exact Nat.add_le_add p.le q.le⟩

theorem Small.succ (p : Small K b h) (big : 2 ≤ K) : Small K (b+1) (h+1) :=
  p.add ⟨by rw [Nat.one_mul]; exact DyadicCalendar.ceilLog_positive big⟩

def deeperPower (z b : Nat) := z+1+b+1+b

def runPower (z b : Nat) : Nat → Nat
  | 0 => z
  | l+1 => deeperPower (runPower z b l) b

theorem Small.more (p : Small K c h) (q : Small K b k) (big : 2 ≤ K) :
    Small K (deeperPower c b) (Erase.more h k) :=
  (((p.succ big).add q).succ big).add q

theorem Small.run (p : Small K c h) (q : Small K b k) (big : 2 ≤ K) (t) :
    Small K (runPower c b t) (depth h k t) := by
  induction t with
  | zero => exact p
  | succ t ih => exact ih.more q big

def scale (z : Nat) :=
  deeperPower (runPower (z+5*(z+1)+z+1) z 6) z+1+1

theorem logarithmic (big : 2 ≤ K) (w : Small K t h) (b : Small K t k) :
    Small K (scale t) (levels (height h k) k+1) := by
  have a : Small K (5*(t+1)) (Boundary.depth 0 k) := by
    constructor
    rw [Boundary.depth_eq,Nat.zero_add,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (b.succ big).le
  have e := (((w.add a).add b).succ big).run b big 6
  exact ((e.more b big).succ big).succ big

def sensorPower (e t : Nat) := 0+TwoEnds.basePower e e t+1
def tablePower (e t : Nat) := 8*scale t+sensorPower e t
def entryPower (e t : Nat) := tablePower e t + (e+tablePower e t) + 1
def unitPower (e t : Nat) := e+entryPower e t

def amount (C v h k : Nat) := price (1+cost C v k) (levels (height h k) k+1)

theorem amount_bound (big : 2 ≤ K) (c : C ≤ K^e) (v₀ : v ≤ K^e)
    (w : Small K t h) (b : Small K t k) :
    Bound K (tablePower e t) (amount C v h k) := by
  have one : Bound K 0 1 := ⟨Nat.le_refl _⟩
  have u : Bound K (sensorPower e t) (1+cost C v k) :=
    one.plus (TwoEnds.base_bound big c v₀ b.le) big
  exact ⟨ControlGate.price_poly big (logarithmic big w b).le u.le⟩

theorem unit_bound (big : 2 ≤ K) (c : C ≤ K^e) (few : a ≤ K^e)
    (l : Bound K (tablePower e t) L) :
    Bound K (unitPower e t) (unitCost C a L) :=
  (show Bound K e C from ⟨c⟩).prod (l.plus ((show Bound K e a from ⟨few⟩).prod l) big)

/-! ## A common polynomial allowance independent of every exponent -/

def shortPower (e t : Nat) := e+e+(e+unitPower e t)
def firstPower (e t : Nat) :=
  e+(shortPower e t+unitPower e t+1+(e+tablePower e t)+1)
def lastPower (e t : Nat) := e+(unitPower e t+(e+tablePower e t)+1)
def totalPower (e t : Nat) :=
  e+(unitPower e t+(firstPower e t+shortPower e t+1+lastPower e t+1)+1)

theorem polynomial (big : 2 ≤ K) (c : C ≤ K^e) (width : v ≤ K^e)
    (few : a ≤ K^e) (q : Q ≤ K^e) (pts : d ≤ K^e) (outer : s ≤ K^e)
    (len : l ≤ K^e) (w : Small K t h) (b : Small K t k) :
    pointCost C Q a (1+cost C v k) (height h k) k d s l ≤ K^(totalPower e t) := by
  have table := amount_bound big c width w b
  have u := unit_bound big c few table
  have pts : Bound K e d := ⟨pts⟩
  have out : Bound K e s := ⟨outer⟩
  have len : Bound K e l := ⟨len⟩
  have pow : Bound K e Q := ⟨q⟩
  have cs := (show Bound K e C from ⟨c⟩).prod table
  have short := (pts.prod out).prod (len.prod u)
  have b₁ := pow.prod ((short.plus u big).plus cs big)
  have b₂ := pow.prod (u.plus cs big)
  exact (pts.prod (u.plus ((b₁.plus short big).plus b₂ big) big)).le

def slice (E : Θ × Fin r → World d T Y p) (place : Place O T) (w : PositiveWord 3)
    (n : Nat) (θ : Θ) : Values O :=
  fun x => place.put x ((E (θ,x)).project ((E (θ,x)).targetValue w n))

structure Inputs (Γ : Board O q N) (S : Fin b → Fin n) (a₃ : Θ → Dictionary b 3)
    (place : Place O T) (Y : Fin a → Fin m) (E : Θ × Fin r → World d T Y p)
    (w : PositiveWord 3) (K e t : Nat) : Prop where
  ready : ∃ C v Q k h z, ∃ J : Fin z → Fin m → Fin m,
    Covers T J ∧ Mixed.Data T Y C ∧ Mixed.Ore T ∧ ClassWidth v ∧ ClassicalPowers.Uniform T Q ∧
    TailRead.Source Γ S a₃ place (fun ω => (E ω).D) ∧
    d ≤ K ∧ d ≤ 2^k ∧ a ≤ 2^k ∧ w.length ≤ 2^k ∧
    C ≤ K^e ∧ v ≤ K^e ∧ a ≤ K^e ∧ Q ≤ K^e ∧ d ≤ K^e ∧ z ≤ K^e ∧
    Small K t h ∧ Small K t k ∧
    ∃ ι : Type, ∃ record : Fin r → ι → Bool,
      ControlGate.Stock Γ place Y record ∧ Spacer E record h

theorem Inputs.spell (ready : Inputs Γ S a₃ place Y E w₃ K e t)
    (big : 2 ≤ K) (fit : w₃.length ≤ K^e) (univ : Universal K w₃)
    (ok : Situated R₃ a₃ s₃ B₀) (simple : SimpleQuotients.NonabelianSimple T) (n) :
    R₃.Written (K^(totalPower e t)) (slice E place w₃ n) := by
  obtain ⟨C,v,Q,k,h,z,J,cover,data,ore,width,pow,source,le,sz,few,short,
    c,cl,alpha,q,pts,b,wh,wk,ι,record,stock,sp⟩ := ready.ready
  obtain ⟨s,pos,small,ex⟩ := exponent cover
  have ne := nonempty univ (Nat.lt_of_lt_of_le (by decide : 0 < 2) big) left
  have obs := readings ok source ne
  have sig := signals ok ne stock obs simple data ore width few
  obtain ⟨seen,mv⟩ := sources E s₃ univ le sz few short simple data sp
  have full := (constants ok ne stock.full).mono (Nat.le_add_right 1 (cost C v k))
  exact shorter (point data full sig ex pos pow seen mv sz few n)
    (polynomial big c cl alpha q pts (Nat.le_trans small b) fit wh wk)

end

section
variable {a b c d e f h k l m n p q r s t u v C K H L N Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {Y : Fin a → Fin m} {g z : Fin n} {ι Ω Θ : Type} {i j : Int} {x y : Fin d}
  {P : PositiveWord b} {w : PositiveWord c}
open SWP.AltInvert (Dictionary expand)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.WordMerge (copies)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps} {J : PositiveWord b}
open SWP.ControlGate (Board Place Values)
open SWP.Interval (power)
variable {Γ : Board O q N} {D : Gain.Pair l N}
variable {v₀ : Θ → Values O}
variable {B₀ : PositiveWord b}
variable {X : Ω → OrbitData c d T Y} {F : Ω → Boundary.Table d a}
variable {place : Place O T}
variable {W : Fin c → Fin n}
open SWP.ControlGate (price)
open SWP.SimultaneousLinear (ClassWidth)
open SWP.Outer (Covers)
variable {D : World d T Y p} {E : Θ × Fin r → World d T Y p} {w₃ : PositiveWord 3}
open SWP.Boundary (Table)
variable {ι' Ω' : Type} {I' : Ω' → ι' → Bool}
variable {s₃ : Stops w₃} {R₃ : Plan Γ S U Θ w₃.length} {record : Fin r → ι → Bool}
variable {a₃ : Θ → Dictionary b 3}
open Gate (Bound)
open SWP.Schedule (term)
variable {K₀ : PositiveWord b}

/-! ## Evaluating the two ground tours and transporting their correction -/

def values (G : FinGroup n) (S : Fin b → Fin n) (a : Dictionary b 3) (i) :=
  evalPositive G S (a i)

def plainLetters (a : Dictionary b 3) (i : Fin 3) := if i = left then a plain else a i

def initialWord (a : Dictionary b 3) (K : PositiveWord b) := (a left ++ K) ++ a plain

def reference (a : Dictionary b 3) (K : PositiveWord b) (w : PositiveWord 3) (l) :=
  initialWord (plainLetters a) K ++ copies (expand (plainLetters a) w) l

def Z (G : FinGroup n) (S : Fin b → Fin n) (a : Dictionary b 3)
    (K : PositiveWord b) (w : PositiveWord 3) (l) :=
  correction G (evalPositive G S (a left)) (evalPositive G S K)
    (evalPositive G S (a plain)) (evalPositive G S (expand (plainLetters a) w))
    (evalPositive G S (expand a w)) l

theorem actual (G : FinGroup n) (S : Fin b → Fin n) (a : Dictionary b 3) (K w l) :
    G.mul (evalPositive G S (initialWord a K))
        (G.mul (Z G S a K w l) (evalPositive G S (copies (expand a w) l))) =
      evalPositive G S (reference a K w l) := by
  rw [reference,word_eval_append,Prepare.value,Prepare.value,initialWord,
    initialWord,word_eval_append,word_eval_append,word_eval_append,word_eval_append]
  exact erase G _ _ _ _ _ _

theorem projection {X : World d T Y p} {a : Dictionary b 3} {φ : Fin n → Fin X.D.n}
    (hom : KernelTests.Hom G X.D.G φ) (spacer : φ (evalPositive G S K₀) = X.K)
    (go : ∀ i, φ (evalPositive G S (a i)) = X.D.S i) (w l) :
    φ (Z G S a K₀ w l) = X.targetValue w l := by
  have other (i) : φ (evalPositive G S (plainLetters a i)) =
      base (X.D.S plain) X.D.S i := by
    unfold plainLetters base
    by_cases h : i = left
    · rw [ite_eq_left h,ite_eq_left h,go]
    rw [ite_eq_right h,ite_eq_right h,go]
  have power (g k) : φ (gp G g k) = gp X.D.G (φ g) k :=
    hom_power hom g (.ofNat k)
  unfold Z correction first init tail ratio
  rw [hom _ _,hom _ _,hom.inv,hom _ _,hom _ _,go,spacer,go,hom _ _,hom _ _,go,spacer,
    hom _ _,hom.inv,power,power,maps hom _ other,maps hom _ go]
  rfl

theorem global_mem (o : Orbit G steps) {a : Dictionary b 3}
    (h : term G steps o.level (undo G (evalPositive G S (a left))
      (evalPositive G S (a plain)))) (K w l) :
    term G steps o.level (Z G S a K w l) := by
  let H := term G steps o.level
  have norm := Schedule.term_normal G steps o.level
  have p : Point G H G id := by
    refine ⟨norm.group,?_,fun _ _ _ _ => rfl⟩
    intro g x
    refine ⟨fun e => ?_,norm.stable _ trivial _⟩
    have e' := norm.stable (G.inv g) trivial _ e
    rw [← conjugate_mul,G.inv_mul,conjugate_one] at e'
    exact e'
  have on : KernelTests.Hom G G id := fun _ _ => rfl
  have other (i) : id (evalPositive G S (plainLetters a i)) =
      base (values G S a plain) (values G S a) i := by
    unfold plainLetters base
    by_cases e : i = left
    · rw [ite_eq_left e,ite_eq_left e]; rfl
    rw [ite_eq_right e,ite_eq_right e]; rfl
  have v : evalPositive G S (expand (plainLetters a) w) =
      evalPositive G (base (values G S a plain) (values G S a)) w := maps on _ other w
  have u : evalPositive G S (expand a w) = evalPositive G (values G S a) w :=
    maps on _ (fun _ => rfl) w
  unfold Z correction
  rw [v,u]
  exact p.group.2.1 _ _ (p.first_mem h _) (p.tail_mem
    (p.delta_mem (W:=values G S a) h w) l)

end

end SWP.Erase
