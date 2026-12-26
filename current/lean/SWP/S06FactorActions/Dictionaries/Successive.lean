import SWP.S06FactorActions.Dictionaries.SuccessiveOuter

/-! # The coverage and point-order conditions at a single level -/

namespace SWP.Successive
open SWP.PositiveWalk SWP.Section
open SWP.Support (Action)
open SWP.AltInvert (Dictionary val Small)
open SWP.AltLoops (Preserves reading)
open SWP.OrbitPull (Node)
open SWP.OrbitBudget (Fee)
open SWP.WordMerge (Succeeds)
open SWP.DyadicCalendar (ceilLog ceilLog_spec)
variable {n m a b c d f l r Q K u v h j t q s e w L M C B : Nat} {G : FinGroup n} {T : FinGroup m}
  {P : FinGroup f} {S : Fin a → Fin n} {H : Fin n → Prop} {F : Action G b} {A : Action T d}
  {x y : Fin n} {ψ : Fin n → Fin m} {θ : Fin n → Fin f} {W : Dictionary a r} {I J : Dictionary a a}
set_option exponentiation.threshold 1000

set_option genInjectivity false in
inductive Level where
  | derived
  | alt (V : List Fee)
  | second (V : List Fee)

def Level.fee : Level → Nat
  | .derived => 0
  | .alt V => price V
  | .second V => price V

def Level.valid (C : Nat) : Level → Prop
  | .second V => Priced C V
  | .derived => True
  | .alt _ => True

def cost (h C L j : Nat) := clock h * L + loopCost h L j + secondCost C j

def Raw (W : Dictionary a r) (S : Fin a → Fin n) (p : Node G H T ψ P θ) (d : Nat) :=
  10 ≤ d ∧ CosetWords.SignedGenerates G S ∧
    ∃ l, ∃ A : Action p.T d, ∃ Y : Fin l → Fin p.d, Pure.Alternating A ∧
      Cycles.Listing A Y ∧ Triples.Raw p.F p.σ (val G S W) p.T Y

def Covered (L : Nat) (W : Dictionary a r) (S : Fin a → Fin n)
    (p : Node G H T ψ P θ) (d : Nat) : Level → Prop
  | .derived => False
  | .alt V => d ≤ L ∨ (Included V d p.d ∧ Raw W S p d)
  | .second V => d ≤ L ∨ Included V d p.d

def Solves (K L M : Nat) (W : Dictionary a r) (z : Level) (I J : Dictionary a a) :=
  ∀ n m f d (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H] (T : FinGroup m)
    (ψ : Fin n → Fin m) (P : FinGroup f) (θ : Fin n → Fin f) (S : Fin a → Fin n)
    (p : Node G H T ψ P θ), Ready K M d S I p → Covered L W S p d z →
      Succeeds T (reading ψ S) J

structure Update (K L M h C : Nat) (W : Dictionary a r) (z : Level)
    (I J : Dictionary a a) : Prop where
  preserves : Preserves I J
  solves : Solves K L M W z I J
  short : ∀ u, Short I u → Short J (u + cost h C L z.fee)

theorem Short.mono (a : Short I u) (le : u ≤ v) : Short I v :=
  fun i => Nat.le_trans (a i) (Nat.pow_le_pow_right (by decide) le)

theorem derived (K L M h C) (W : Dictionary a r) (I : Dictionary a a) :
    Update K L M h C W .derived I I :=
  ⟨refl I,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ no => False.elim no,
    fun _ len => len.mono (Nat.le_add_right _ _)⟩

theorem second (bits : K ≤ 2^L) (time : Timing L M c h) {V : List Fee} (valid : Priced C V)
    (W : Dictionary a r) (I : Dictionary a a) :
    Update K L M h C W (.second V) I (raise (orders V) (raise (base L M c) I)) := by
  have prior := preserves (orders_pos V) (raise (base L M c) I)
  refine ⟨trans (preserves time.pos I) prior,?_,?_⟩
  · intro n m f d G H inst T ψ P θ S p ok covered
    rcases covered with tiny|⟨v,hv,_,size⟩
    · exact prior.success (ok.killed bits time tiny)
    intro i
    change error T (reading ψ S) (raise _ _) i = T.one
    rw [← project p.action,value _ _ _ (orders_pos V)]
    exact listed p (ok.errors bits time i) (size.symm ▸ order_mem hv)
  intro u len
  have h := raised (orders_pos V) (orders_bound valid) (raised time.pos time.price len)
  apply h.mono
  rw [cost,← Nat.add_assoc,← Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.le_add_right _ _) _

/-! ## The alternating and second-family rules extend previously correct inverses -/

structure Alphabet (K h : Nat) (W : Dictionary a r) : Prop where
  big : 2 ≤ K
  letters : a ≤ K^h
  words : r ≤ K^h
  embedded : Small W 1

theorem alternating (bits : K ≤ 2^L) (time : Timing L M c h) (alpha : Alphabet K h W)
    (C) (V : List Fee) (I : Dictionary a a) :
    ∃ J, Update K L M h C W (.alt V) I J := by
  let B := raise (base L M c) I
  obtain ⟨Q,bound,priceQ,full⟩ := ceiling K (price V)
  have covered {d m} (fit : d ≤ K) (inside : Included V d m) : d ≤ Q := by
    obtain ⟨z,hz,e,_⟩ := inside
    exact full d fit (e.symm ▸ price_mem hz)
  by_cases big : 10 ≤ Q
  · obtain ⟨J,keep,solve,length⟩ := AltLoops.correction big bound alpha.letters alpha.words W B
    refine ⟨J,trans (preserves time.pos I) keep,?_,?_⟩
    · intro n m f d G H inst T ψ P θ S p ok h
      rcases h with tiny|⟨inc,large,gen,l,A,Y,alt,list,raw⟩
      · exact keep.success (ok.killed bits time tiny)
      exact solve n m f G H T ψ P θ S p
        ⟨ok.fit,gen,ok.errors bits time,d,l,A,Y,large,covered ok.bound inc,alt,list,raw⟩
    intro u len i
    have small := length 1 _ alpha.embedded (raised time.pos time.price len).small
    have le := Nat.le_trans (Nat.succ_le_succ (small i))
      (loop_bound alpha.big bits alpha.letters priceQ _)
    apply Nat.le_trans le
    apply Nat.pow_le_pow_right (by decide)
    rw [cost,← Nat.add_assoc,← Nat.add_assoc]
    exact Nat.le_add_right _ _
  refine ⟨B,preserves time.pos I,?_,?_⟩
  · intro n m f d G H inst T ψ P θ S p ok h
    rcases h with tiny|⟨inc,large,_⟩
    · exact ok.killed bits time tiny
    exact False.elim (big (Nat.le_trans large (covered ok.bound inc)))
  intro u len
  exact (raised time.pos time.price len).mono (Nat.add_le_add_left
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) u)

theorem advance (bits : K ≤ 2^L) (time : Timing L M c h) (alpha : Alphabet K h W)
    (z : Level) (valid : Level.valid C z) (I : Dictionary a a) :
    ∃ J, Update K L M h C W z I J := by
  cases z with
  | derived => exact ⟨I,derived K L M h C W I⟩
  | alt V => exact alternating bits time alpha C V I
  | second V => exact ⟨_,second bits time valid W I⟩

section

/-! ## A single schedule of positive candidates chosen before every evaluation -/

abbrev Row (a : Nat) := Level × Dictionary a a × Dictionary a a

set_option genInjectivity false in
inductive Run (K L M h C : Nat) (W : Dictionary a r) :
    List Level → Dictionary a a → List (Row a) → Dictionary a a → Prop where
  | nil (I : Dictionary a a) : Run K L M h C W [] I [] I
  | cons {z : Level} {zs : List Level} {I J : Dictionary a a} {rows : List (Row a)} {B : Dictionary a a} : Update K L M h C W z I J →
    Run K L M h C W zs J rows B → Run K L M h C W (z::zs) I ((z,I,J)::rows) B

def Valid (C : Nat) (zs : List Level) := ∀ z ∈ zs, Level.valid C z

def total (h C L : Nat) : List Level → Nat
  | [] => 0
  | z::zs => cost h C L z.fee + total h C L zs

variable {zs : List Level} {rows : List (Row a)} {B : Dictionary a a}

theorem schedule (bits : K ≤ 2^L) (time : Timing L M c h) (alpha : Alphabet K h W)
    (valid : Valid C zs) (I : Dictionary a a) :
    ∃ rows B, Run K L M h C W zs I rows B := by
  induction zs generalizing I with
  | nil => exact ⟨[],I,.nil I⟩
  | cons z zs ih =>
    obtain ⟨J,u⟩ := advance bits time alpha z (valid z (.head _)) I
    obtain ⟨rows,B,run⟩ := ih (fun w m => valid w (.tail _ m)) J
    exact ⟨_,_,.cons u run⟩

theorem Run.correct (p : Run K L M h C W zs I rows B) :
    rows.map Prod.fst = zs ∧ Preserves I B ∧
    ∀ row ∈ rows, Update K L M h C W row.1 row.2.1 row.2.2 ∧ Preserves row.2.2 B := by
  induction p with
  | nil J => exact ⟨rfl,refl J,fun _ m => nomatch m⟩
  | @cons z zs I J rows B u p ih =>
    refine ⟨congrArg (List.cons z) ih.1,trans u.preserves ih.2.1,?_⟩
    intro row mem
    cases mem with
    | head => exact ⟨u,ih.2.1⟩
    | tail _ m => exact ih.2.2 _ m

theorem Run.success (p : Run K L M h C W zs I rows B) (row) (m : row ∈ rows) :
    Solves K L M W row.1 row.2.1 B := by
  obtain ⟨upd,keep⟩ := p.correct.2.2 row m
  intro n m f d G H inst T ψ P θ S node ok cov
  exact keep.success (upd.solves n m f d G H T ψ P θ S node ok cov)

theorem Run.lengths (p : Run K L M h C W zs I rows B) (s : Short I u) :
    Short B (u + total h C L zs) ∧ ∀ row ∈ rows,
      Short row.2.1 (u + total h C L zs) ∧ Short row.2.2 (u + total h C L zs) := by
  induction p generalizing u with
  | nil J => exact ⟨s,fun _ m => nomatch m⟩
  | @cons z zs I J rows B upd p ih =>
    have step := upd.short u s
    obtain ⟨endLen,all⟩ := ih step
    rw [total,← Nat.add_assoc]
    refine ⟨endLen,?_⟩
    intro row mem
    cases mem with
    | head =>
      exact ⟨s.mono (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
        step.mono (Nat.le_add_right _ _)⟩
    | tail _ m => exact all _ m

end

/-! ## Charging the whole schedule to its length and degree sum -/

def sum : List Level → Nat
  | [] => 0
  | z::zs => z.fee + sum zs

def rate (h : Nat) := clock h + (weight h+2)
def budget (h C L q j : Nat) := rate h * L * q + factor h * (L*j) + secondCost C j

theorem swap (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
  rw [← Nat.add_assoc,Nat.add_right_comm a b c,Nat.add_assoc]

theorem combine (h C L x y q : Nat) :
    cost h C L x + budget h C L q y ≤ budget h C L (q+1) (x+y) := by
  rw [cost,loopCost,← Nat.add_assoc,← Nat.add_mul]
  change rate h * L + _ + _ + _ ≤ _
  rw [budget,budget,Nat.mul_succ,Nat.mul_add L,Nat.mul_add (factor h),
    Nat.add_comm (rate h * L * q) (rate h * L),swap (_+_) (secondCost C x),
    swap (rate h * L) (factor h * (L*x))]
  apply Nat.add_le_add_left
  rw [secondCost,secondCost,secondCost,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (square x y)

theorem sum_cost (h C L) (zs : List Level) :
    total h C L zs ≤ budget h C L zs.length (sum zs) := by
  induction zs with
  | nil => exact Nat.zero_le _
  | cons z zs ih => exact Nat.le_trans (Nat.add_le_add_left ih _) (combine _ _ _ _ _ _)

def coeff (h C s t : Nat) := rate h * s + factor h * t + C*2*(t*t)

theorem quadratic (h C) (steps : q ≤ s*L) (fees : j ≤ t*L) :
    budget h C L q j ≤ coeff h C s t * (L*L) := by
  rw [budget,coeff,Nat.add_mul,Nat.add_mul,secondCost]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · rw [Label.swap (rate h) s L L]
      exact Nat.mul_le_mul_left _ steps
    rw [Nat.mul_assoc (factor h),← Nat.mul_assoc t,Nat.mul_comm t L,
      Nat.mul_assoc L]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fees)
  rw [Nat.mul_assoc (C*2),Label.swap t t L L]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul fees fees)

theorem total_cost (h C) {zs : List Level} (steps : zs.length ≤ s*L) (fees : sum zs ≤ t*L) :
    total h C L zs ≤ coeff h C s t * (L*L) :=
  Nat.le_trans (sum_cost _ _ _ _) (quadratic _ _ steps fees)

/-! ## Proposition 6.28, successive inversion with a quadratic logarithmic price -/

def blank (a : Nat) : Dictionary a a := fun _ => []

def limit (K h C s t : Nat) := coeff h C s t * (ceilLog K * ceilLog K)

def Procedure (K M h C s t : Nat) (W : Dictionary a r) (zs : List Level) :=
  ∃ rows B, Run K (ceilLog K) M h C W zs (blank a) rows B ∧
    rows.map Prod.fst = zs ∧ Short B (limit K h C s t) ∧
    ∀ row ∈ rows, Short row.2.1 (limit K h C s t) ∧ Short row.2.2 (limit K h C s t) ∧
      Preserves row.2.1 row.2.2 ∧ Preserves row.2.2 B ∧
      Solves K (ceilLog K) M W row.1 row.2.1 row.2.2 ∧
      Solves K (ceilLog K) M W row.1 row.2.1 B

/-- The history is fixed by the numerical lists and enlarged alphabet.
No condition on any evaluated point order is needed for the construction
or for the length bound. Each success conclusion tests the incoming error. -/
theorem successive (alpha : Alphabet K h W) (pm : 0 < M) (size : M ≤ K^h)
    {zs : List Level} (valid : Valid C zs) (steps : zs.length ≤ s*ceilLog K)
    (fees : sum zs ≤ t*ceilLog K) : Procedure K M h C s t W zs := by
  have bits := (ceilLog_spec K).1
  obtain ⟨c,time⟩ := timing pm (Nat.le_trans size (scale_le bits h))
  obtain ⟨rows,B,run⟩ := schedule bits time alpha valid (blank a)
  have init : Short (blank a) 0 := fun _ => Nat.le_refl 1
  obtain ⟨last,all⟩ := run.lengths init
  have price : 0 + total h C (ceilLog K) zs ≤ limit K h C s t := by
    rw [Nat.zero_add]
    exact total_cost _ _ steps fees
  refine ⟨rows,B,run,run.correct.1,last.mono price,?_⟩
  intro row mem
  obtain ⟨upd,keep⟩ := run.correct.2.2 row mem
  obtain ⟨before,after⟩ := all row mem
  exact ⟨before.mono price,after.mono price,upd.preserves,keep,upd.solves,run.success row mem⟩

end SWP.Successive
