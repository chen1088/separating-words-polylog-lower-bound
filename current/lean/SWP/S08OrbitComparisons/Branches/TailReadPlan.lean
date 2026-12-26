import SWP.S08OrbitComparisons.Branches.Trials

/-! # One fixed pattern of choices for every left change -/

namespace SWP.TailRead
open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.EdgeRead (target target_mul)
open SWP.Affine (gp gp_mul)
open SWP.Boundary (Stops)
variable {a b c d e f h k l m n p q r s t u v B K L M N R : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {A : Action G d} {Y : Fin a → Fin m} {g z : Fin n} {Θ : Type} {i j : Int}
  {x y : Fin d} {P V Z : PositiveWord b} {w : PositiveWord c}
open SWP.AltInvert (Dictionary expand)
open SWP.ExtraCalls (Variant Balanced diff)
open SWP.LastTree (Top Response)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (Mobile compareAt virtual)
open SWP.WordMerge (copies)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps}
  {req : Fin N → ∀ x, Fin (O x).m}
open SWP.Prepare (Block combine blank atTime Script Token sign)
open SWP.ControlGate (Board Values)
open SWP.Interval (move power)
open SWP.Extract (pack)
variable {Γ : Board O q N} {D : Gain.Pair l N}

section

set_option genInjectivity false in
structure Plan (Γ : Board O q N) (S : Fin b → Fin n) (U : Dictionary 2 b)
    (Θ : Type) (l : Nat) where
  index : Gain.Pair l N
  ref : Θ → PositiveWord b
  go : Θ → Fin l → Fin n
  put : Θ → Fin (l*N) → PositiveWord b
  actual : ∀ θ i, Variant U (put θ i) (ref θ) ∧
    Response Γ.Z Γ.A (Top Γ.Z Γ.A) (TwoEnds.rows O Γ.req index (go θ) i)
      (diff G S (put θ i) (ref θ))

abbrev Pattern (l N : Nat) := List (Option (Fin (l*N)))

namespace Plan
variable (R : Plan Γ S U Θ l)

def board (θ) :=
  ControlGate.context S Γ.Z Γ.A (TwoEnds.rows O Γ.req R.index (R.go θ)) (R.ref θ) Γ.span

def fill (θ : Θ) : Pattern l N → PositiveWord b
  | [] => []
  | none :: w => R.ref θ ++ fill θ w
  | some i :: w => R.put θ i ++ fill θ w

theorem add (θ) (w u : Pattern l N) :
    R.fill θ (w++u) = R.fill θ w ++ R.fill θ u := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change R.fill θ (i::(w++u)) = _
    cases i <;> rw [fill,ih,fill,Transport.assoc]

theorem keep (θ) (u : Pattern l N) :
    ExtraCalls.Balanced (R.fill θ u) (copies (R.ref θ) u.length) := by
  induction u with
  | nil => exact fun _ => rfl
  | cons i u ih =>
    rw [List.length_cons,Trials.head]
    cases i with
    | none => exact Prepare.join (fun _ => rfl) ih
    | some i => exact Prepare.join (R.actual θ i).1.1 ih

theorem request (θ) (u : Fin (l*N)) (i : Int) :
    Block Γ.Z Γ.A S (R.ref θ) i 1 (R.fill θ [some u])
      (virtual O (R.board θ).ref i ((R.board θ).req u)) := by
  have a := R.actual θ u
  rw [fill,fill,Transport.tail]
  exact ⟨a.1.1,Prepare.shifted_response a.2 _ _⟩

def Works (i : Int) (t : Nat) (w : Pattern l N) (want : Θ → Values O) :=
  w.length = t ∧ ∀ θ, Block Γ.Z Γ.A S (R.ref θ) i t (R.fill θ w) (want θ)

end Plan

variable {R₀ : Plan Γ S U Θ l} {w₀ w₁ : Pattern l N} {v₀ v₁ : Θ → Values O}

theorem Plan.Works.join (a : R₀.Works i t w₀ v₀) (b : R₀.Works (move i t) s w₁ v₁) :
    R₀.Works i (t+s) (w₀++w₁) (fun θ => combine O (v₀ θ) (v₁ θ)) := by
  refine ⟨by rw [List.length_append,a.1,b.1],?_⟩
  intro θ
  rw [Plan.add]
  exact (a.2 θ).seq (b.2 θ)

theorem Plan.Works.same (a : R₀.Works i t w₀ v₀)
    (e : ∀ θ x, Γ.top x → v₀ θ x = v₁ θ x) : R₀.Works i t w₀ v₁ :=
  ⟨a.1,fun θ => (a.2 θ).map (e θ)⟩

end

section
variable {R₀ : Plan Γ S U Θ l} {w₀ w₁ : Pattern l N} {v₀ v₁ : Θ → Values O}

/-! ## Sliding a probe to any virtual time uniformly in the unknown word -/

namespace Plan
variable (R : Plan Γ S U Θ l)

theorem single (i : Int) (u : Fin (l*N)) :
    R.Works i 1 [some u] (fun θ => virtual O (R.board θ).ref i ((R.board θ).req u)) :=
  ⟨rfl,fun θ => R.request θ u i⟩

theorem rest (i : Int) (t : Nat) :
    ∃ w, R.Works i t w (fun _ => blank O) := by
  induction t with
  | zero => exact ⟨[],rfl,fun θ => Prepare.idle _ _ _ _ _ _⟩
  | succ t ih =>
    obtain ⟨w,a⟩ := ih
    have b : R.Works (move i t) 1 [none] (fun _ => blank O) := by
      refine ⟨rfl,?_⟩
      intro θ
      rw [fill,fill,Transport.tail]
      exact Prepare.idle _ _ _ _ _ 1
    exact ⟨_,(a.join b).same (fun _ x _ => (O x).A.one_mul _)⟩

theorem sequence (i : Int) (addr : Fin m → Fin (l*N)) (w : Fin h → Fin m) :
    ∃ p, R.Works i h p (fun θ =>
      Prepare.asked O (R.board θ).req addr (R.board θ).ref i h w) := by
  induction h with
  | zero => exact R.rest _ _
  | succ h ih =>
    obtain ⟨p,a⟩ := ih (fun j => w j.castSucc)
    exact ⟨_,a.join (R.single (move i h) (addr (w (Fin.last _))))⟩

theorem shifted (a : Fin l) (u : Fin N) (mob : Mobile Γ.Z Γ.A Γ.req Γ.span u)
    (i j : Int) (s : Bool) :
    ∃ w, R.Works i Γ.span w (fun θ x => sign (O x).A s
      (virtual O (R.board θ).ref j ((R.board θ).req (pack a u)) x)) := by
  obtain ⟨m,T,D,K,f,z,grp,hz,rfl,spell,views⟩ := mob
  obtain ⟨w,_,answer⟩ := Prepare.common spell (Nat.le_refl _) i j _ (Prepare.sign_mem grp hz s)
  obtain ⟨v,t⟩ := R.sequence i (fun y => pack a (f y)) w
  refine ⟨v,t.same ?_⟩
  intro θ x top
  obtain ⟨X,rep⟩ := views x top
  let g := R.go θ a
  let Y := TwoEnds.rotate X ((O x).ψ g)
  let r := fun y => (R.board θ).req (pack a (f y)) x
  have p : Prepare.Coordinates Y r D := by
    intro y h
    change TwoEnds.rows O Γ.req R.index (R.go θ) (pack a (f y)) x = _
    have b : Γ.req (f y) x = X.entry y := rep _ h
    rw [TwoEnds.row,TwoEnds.moved,b]
    rfl
  change Prepare.run (O x).A ((O x).ψ (R.board θ).ref) r i Γ.span w =
    sign (O x).A s (atTime (O x).A ((O x).ψ (R.board θ).ref) j (r z))
  rw [answer Y r p,Prepare.signed_entry,Prepare.at_sign,← p z hz]

end Plan

end

section
variable {R₀ : Plan Γ S U Θ l} {w₀ w₁ : Pattern l N} {v₀ v₁ : Θ → Values O}

/-! ## A uniform script becomes one positive pattern at every sufficient length -/

namespace Plan
variable (R : Plan Γ S U Θ l)

def Valid (w : Script (l*N)) := ∀ t ∈ w, Mobile Γ.Z Γ.A Γ.req Γ.span (R.index.right t.1)

def answer (w : Script (l*N)) (θ) :=
  Prepare.answer O (R.board θ).req (R.board θ).ref w

theorem emit (t : Token (l*N)) (a : Mobile Γ.Z Γ.A Γ.req Γ.span (R.index.right t.1)) (i) :
    ∃ w, R.Works i Γ.span w (fun θ x =>
      Prepare.instruction (O x).A ((O x).ψ (R.board θ).ref)
        (fun u => (R.board θ).req u x) t) := by
  obtain ⟨w,h⟩ := R.shifted (R.index.left t.1) _ a i t.2.1 t.2.2
  rw [R.index.recover] at h
  exact ⟨w,h⟩

theorem play {w : Script (l*N)} (ok : R.Valid w) (i) :
    ∃ u, R.Works i (w.length*Γ.span) u (R.answer w) := by
  induction w generalizing i with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact R.rest i 0
  | cons t w ih =>
    obtain ⟨p,a⟩ := R.emit t (ok t (.head _)) i
    obtain ⟨q,b⟩ := ih (fun u h => ok u (.tail _ h)) (move i Γ.span)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact ⟨_,a.join b⟩

def Written (L : Nat) (v : Θ → Values O) :=
  ∃ w, R.Valid w ∧ w.length ≤ L ∧ ∀ θ x, Γ.top x → R.answer w θ x = v θ x

def Realized (t : Nat) (v : Θ → Values O) :=
  ∃ w : Pattern l N, w.length = t ∧ ∀ θ,
    ExtraCalls.Balanced (R.fill θ w) (copies (R.ref θ) t) ∧
    Response Γ.Z Γ.A (Top Γ.Z Γ.A) (v θ)
      (diff G S (R.fill θ w) (copies (R.ref θ) t))

end Plan

theorem Plan.Written.realize (h : R₀.Written L v₀) (le : L*Γ.span ≤ t) :
    R₀.Realized t v₀ := by
  obtain ⟨w,ok,len,e⟩ := h
  obtain ⟨p,a⟩ := R₀.play ok 0
  obtain ⟨m,rfl⟩ := SWP.gap (Nat.le_trans (Nat.mul_le_mul_right _ len) le)
  obtain ⟨u,b⟩ := R₀.rest (move 0 (w.length*Γ.span)) m
  have answer : R₀.Works 0 _ (p++u) v₀ := (a.join b).same (fun θ x top =>
    ((O x).A.mul_one _).trans (e θ x top))
  refine ⟨_,answer.1,?_⟩
  intro θ
  have z := (answer.2 θ).reads
  rw [Prepare.changeAt,Prepare.atTime,show power G _ 0 = G.one from rfl,conjugate_one] at z
  exact ⟨(answer.2 θ).balance,z⟩

end

section
variable {R₀ : Plan Γ S U Θ l} {w₀ w₁ : Pattern l N} {v₀ v₁ : Θ → Values O}
variable {letters : Θ → Dictionary b c} {B₀ : PositiveWord b}

/-! ## Turning a right probe into a reading at the end of a symbol -/

def After (s : Stops w) (t) := s.left t ++ [s.label t]

def PlaceAt (s : Stops w) (letters : Θ → Dictionary b c) (G : FinGroup n)
    (S : Fin b → Fin n) (θ) (i) :=
  evalPositive G S (expand (letters θ) (After s i))

theorem endpoint (P V Z : PositiveWord b) (G : FinGroup n) (S : Fin b → Fin n) :
    diff G S (P++Z) (V++Z) =
      conjugate G (evalPositive G S V) (compareAt G S P V .right) := by
  rw [TwoEnds.tail,TwoEnds.reverse_change]

theorem cancel (P V Z : PositiveWord b) (G : FinGroup n) (S : Fin b → Fin n) :
    compareAt G S (Z++P) (Z++V) .right = compareAt G S P V .right :=
  TwoEnds.right G S Z [] P V

/-- Every letter has the same suffix B. Replacing B by another word uses
    the same right probe for every value of the unknown parameter. -/
def Ends (letters : Θ → Dictionary b c) (B : PositiveWord b) :=
  ∀ θ i, ∃ v, letters θ i = v++B

theorem reserved (a : Ends letters B₀) (s : Stops w) (i) (θ : Θ) :
    ∃ left right : PositiveWord b,
      expand (letters θ) w = (left++B₀)++right ∧
      expand (letters θ) (After s i) = left++B₀ := by
  obtain ⟨z,h⟩ := s.actual i
  have e : w = After s i ++ z := by rw [After,Transport.assoc]; exact h
  obtain ⟨v,b⟩ := a θ (s.label i)
  have eq : expand (letters θ) (After s i) = (expand (letters θ) (s.left i) ++ v) ++ B₀ := by
    rw [After,Prepare.expand_add,expand,expand,Transport.tail,b,Transport.assoc]
  exact ⟨_,expand (letters θ) z,
    (congrArg (expand (letters θ)) e).trans ((Prepare.expand_add _ _ _).trans
      (congrArg (fun x => x ++ expand (letters θ) z) eq)),eq⟩

def plug (P V Z : PositiveWord b) := (P ++ V) ++ Z

theorem slot {i : Fin N} (r : Response Γ.Z Γ.A (Top Γ.Z Γ.A) (Γ.req i)
    (compareAt G S V B₀ .right)) (v : Variant U V B₀) (P Z) :
    Variant U (plug P V Z) (plug P B₀ Z) ∧
      Response Γ.Z Γ.A (Top Γ.Z Γ.A)
        (TwoEnds.moved O (evalPositive G S (P++B₀)) (Γ.req i))
        (diff G S (plug P V Z) (plug P B₀ Z)) := by
  refine ⟨Prepare.distinct (TwoEnds.prepend P v) (fun _ => rfl),?_⟩
  rw [plug,plug,endpoint,cancel]
  exact TwoEnds.conjugated r _

/-! ## Using the same right variant in every row of a finite family -/

def Situated (R : Plan Γ S U Θ w.length) (letters : Θ → Dictionary b c)
    (s : Stops w) (B₀ : PositiveWord b) :=
  (∀ θ, R.ref θ = expand (letters θ) w) ∧
  (∀ θ i, R.go θ i = PlaceAt s letters G S θ i) ∧
  ∃ v : Fin N → PositiveWord b, (∀ i, Variant U (v i) B₀ ∧
    Response Γ.Z Γ.A (Top Γ.Z Γ.A) (Γ.req i) (compareAt G S (v i) B₀ .right)) ∧
  ∀ θ i, ∃ a z, R.ref θ = plug a B₀ z ∧ expand (letters θ) (After s i) = a++B₀ ∧
    ∀ j, R.put θ (pack i j) = plug a (v j) z

theorem make {letters : Fin M → Dictionary b c}
    (ends : Ends letters B₀) (s : Stops w)
    (supply : TwoEnds.Served S U Γ.Z Γ.A Γ.req B₀ false) :
    ∃ R : Plan Γ S U (Fin M) w.length, Situated R letters s B₀ := by
  obtain ⟨D⟩ := Gain.pairs w.length N
  obtain ⟨v,ok⟩ := CosetWords.finite_selection (fun j V =>
    Variant U V B₀ ∧ Response Γ.Z Γ.A (Top Γ.Z Γ.A) (Γ.req j)
      (compareAt G S V B₀ .right)) supply
  let works (θ : Fin M) (i : Fin w.length) (z : PositiveWord b × PositiveWord b) :=
    expand (letters θ) w = plug z.1 B₀ z.2 ∧ expand (letters θ) (After s i) = z.1++B₀
  obtain ⟨ab,h⟩ := CosetWords.finite_selection
    (fun θ (z : Fin w.length → PositiveWord b × PositiveWord b) => ∀ i, works θ i (z i))
    (fun θ => CosetWords.finite_selection (works θ) (by
      intro i
      obtain ⟨a,b,e,g⟩ := reserved ends s i θ
      exact ⟨(a,b),e,g⟩))
  let put := fun θ j => plug (ab θ (D.left j)).1 (v (D.right j)) (ab θ (D.left j)).2
  have actual (θ j) : Variant U (put θ j) (expand (letters θ) w) ∧
      Response Γ.Z Γ.A (Top Γ.Z Γ.A) (TwoEnds.rows O Γ.req D (PlaceAt s letters G S θ) j)
        (diff G S (put θ j) (expand (letters θ) w)) := by
    obtain ⟨e,a⟩ := h θ (D.left j)
    rw [TwoEnds.rows,PlaceAt,e,a]
    exact slot (ok _).2 (ok _).1 _ _
  let R : Plan Γ S U (Fin M) w.length :=
    ⟨D,fun θ => expand (letters θ) w,PlaceAt s letters G S,put,actual⟩
  refine ⟨R,fun _ => rfl,fun _ _ => rfl,v,ok,?_⟩
  intro θ i
  refine ⟨_,_,(h θ i).1,(h θ i).2,?_⟩
  intro j
  change put θ (pack i j) = _
  rw [show put θ (pack i j) = plug (ab θ (D.left (pack i j))).1
    (v (D.right (pack i j))) (ab θ (D.left (pack i j))).2 from rfl,D.fst,D.snd]

end

section
variable {R₀ : Plan Γ S U Θ l} {w₀ w₁ : Pattern l N} {v₀ v₁ : Θ → Values O}
variable {letters : Θ → Dictionary b c} {B₀ : PositiveWord b}
open Periods (Coprime)
open Trials (pos)

/-! ## Recovering the point destination of a coprime power edge -/

theorem difference (n m k : Nat) : n+k-(m+k) = n-m := by
  induction k with
  | zero => rfl
  | succ k ih => exact (Nat.succ_sub_succ_eq_sub _ _).trans ih

theorem residue (pl : 1 < l) (pp : 0 < p) (co : Coprime p l) :
    ∃ j, 0 < j ∧ j ≤ l ∧ ∃ q, p*j = l*q+1 := by
  obtain ⟨f,ok⟩ := CosetWords.finite_selection
    (fun (i v : Fin l) => ∃ q, p*(i.val+1) = l*q + v.val) (by
      intro i
      obtain ⟨q,r,e,lt⟩ := Affine.remainder (Nat.le_of_lt pl) (p*(i.val+1))
      exact ⟨⟨r,lt⟩,q,e⟩)
  have inj (a b : Fin l) (lt : a.val < b.val) (e : f a = f b) : False := by
    obtain ⟨x,u⟩ := ok a
    obtain ⟨y,v⟩ := ok b
    have h : l ∣ p*(b.val-a.val) := by
      rw [← Nat.succ_sub_succ_eq_sub b.val a.val,Nat.mul_sub,
        show p*b.val.succ = _ from v,show p*a.val.succ = _ from u,e,difference]
      exact Periods.dvd_sub ⟨_,rfl⟩ ⟨_,rfl⟩
    have d := Periods.dvd_cancel_left pp
      (Periods.coprime_product pp (Nat.le_of_lt pl) co ⟨_,rfl⟩ h)
    have pos : 0 < b.val-a.val := by
      apply Nat.pos_of_ne_zero
      intro bad
      have e := Nat.sub_add_cancel (Nat.le_of_lt lt)
      rw [bad,Nat.zero_add] at e
      exact Nat.ne_of_lt lt e
    exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.sub_le b.val a.val) b.isLt)
      (Nat.le_of_dvd pos d)
  have on : ∀ i j, f i = f j → i = j := by
    intro i j e
    rcases Nat.lt_trichotomy i.val j.val with a|a|a
    · exact (inj i j a e).elim
    · exact Fin.ext a
    exact (inj j i a e.symm).elim
  obtain ⟨j,h⟩ := Natural.onto_of_inj on ⟨1,pl⟩
  obtain ⟨q,e⟩ := ok j
  rw [h] at e
  exact ⟨_,Nat.succ_pos _,j.isLt,q,e⟩

theorem destination (pp : 0 < p) (pl : 0 < l) (le : l ≤ d)
    (co : Coprime p l) (cycle : pos A g x l = x) :
    ∃ j, 0 < j ∧ j ≤ d ∧ pos A (gp G g p) x j = target A g x := by
  rcases Nat.eq_or_lt_of_le pl with one|big
  · rw [← show 1 = l from one,Trials.step,Trials.start] at cycle
    refine ⟨1,Nat.le_refl _,Nat.le_trans pl le,?_⟩
    rw [Trials.step,Trials.start,cycle]
    exact Trials.repeat_fix cycle _
  obtain ⟨j,h,k,q,e⟩ := residue big pp co
  refine ⟨j,h,Nat.le_trans k le,?_⟩
  change target A (gp G (gp G g p) j) x = _
  rw [← gp_mul,e,gp,target_mul,gp_mul]
  exact congrArg (target A g) (Trials.repeat_fix cycle _)

def Destinations (A : Action G d) (g : Fin n) (p : Nat) :=
  ∀ x, ∃ j, 0 < j ∧ j ≤ d ∧ pos A (gp G g p) x j = target A g x

theorem destinations (pp : 0 < p) (h : ∀ x, ∃ l, 0 < l ∧ l ≤ d ∧
    Coprime p l ∧ pos A g x l = x) : Destinations A g p := by
  intro i
  obtain ⟨l,a,b,c,e⟩ := h i
  exact destination pp a b c e

end

end SWP.TailRead
