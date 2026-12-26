import SWP.S08OrbitComparisons.Branches.EraseSmall

/-! # Aggregating point scripts across distinct models -/

namespace SWP.Erase
open SWP.TailRead
open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.Boundary (Stops)
open SWP.Transport (Universal)
variable {a b c d e f h l m n p q r t u B K H N R : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {A : Action G d} {Y : Fin a → Fin m} {g z : Fin n} {Θ : Type} {i : Int}
  {x y : Fin d} {P V : PositiveWord b} {w : PositiveWord c}
open SWP.AltInvert (Dictionary expand)
open SWP.ExtraCalls (Variant Balanced diff)
open SWP.LastTree (Top Response)
open SWP.Earlier (Orbit)
open SWP.Schedule (Step)
open SWP.Prepare (copiesFor)
open SWP.WordMerge (copies)
variable {U : Dictionary 2 b} {steps : List Step} {O : Fin r → Orbit G steps}
open SWP.Prepare (combine blank)
open SWP.ControlGate (Board Place Values)
variable {Γ : Board O q N} {D : Gain.Pair l N}
variable {B₀ : PositiveWord b}
variable {place : Place O T}
variable {π : Fin n → Fin m}
variable {D : World d T Y p} {E : Θ × Fin r → World d T Y p} {w₃ : PositiveWord 3}
variable {s₃ : Stops w₃} {R₃ : Plan Γ S U Θ w₃.length}
variable {a₃ : Θ → Dictionary b 3}
open Gate (Bound)
open SWP.Schedule (term)
variable {K₀ : PositiveWord b}

abbrev Component (O : Fin r → Orbit G steps) (Θ : Type) := Θ → Fin n → Values O

def Layout (Γ : Board O q N) (a : Θ → Dictionary b 3) (S : Fin b → Fin n)
    (K₀ : PositiveWord b) (E : Θ × Fin r → World d T Y p)
    (place : Place O T) (f : Component O Θ) :=
  ∀ θ x, Γ.top x →
    (∀ g, f θ g x = (O x).A.one) ∧ (∀ y, place.put x y = (O x).A.one) ∨
    ∃ φ : Fin n → Fin (E (θ,x)).D.n, KernelTests.Hom G (E (θ,x)).D.G φ ∧
      φ (evalPositive G S K₀) = (E (θ,x)).K ∧
      (∀ i, φ (evalPositive G S (a θ i)) = (E (θ,x)).D.S i) ∧
      ∀ g, term G steps (O x).level g → place.put x ((E (θ,x)).project (φ g)) = f θ g x

def Piece (Γ : Board O q N) (S : Fin b → Fin n) (a : Θ → Dictionary b 3)
    (w : PositiveWord 3) (K₀ : PositiveWord b) (K e t : Nat) (f : Component O Θ) :=
  ∃ m d p b', ∃ T : FinGroup m, ∃ Y : Fin b' → Fin m, ∃ E : Θ × Fin r → World d T Y p,
    ∃ place : Place O T, SimpleQuotients.NonabelianSimple T ∧
      Inputs Γ S a place Y E w K e t ∧ Layout Γ a S K₀ E place f

def Inside (Γ : Board O q N) (S : Fin b → Fin n) (a : Θ → Dictionary b 3) :=
  ∀ θ x, Γ.top x → term G steps (O x).level
    (undo G (evalPositive G S (a θ left)) (evalPositive G S (a θ plain)))

def stack (O : Fin r → Orbit G steps) (θ : Θ) (g : Fin n) :
    List (Component O Θ) → Values O
  | [] => blank O
  | f::fs => combine O (f θ g) (stack O θ g fs)

def CoversBase (Γ : Board O q N) (fs : List (Component O Θ)) :=
  ∀ θ g x, Γ.top x → term G steps (O x).level g → stack O θ g fs x = (O x).ψ g

theorem Piece.script {f : Component O Θ} (a : Piece Γ S a₃ w₃ K₀ K e t f)
    (inside : Inside Γ S a₃) (big : 2 ≤ K) (fit : w₃.length ≤ K^e)
    (univ : Universal K w₃) (ok : Situated R₃ a₃ s₃ B₀) (l) :
    R₃.Written (K^(totalPower e t)) (fun θ => f θ (Z G S (a₃ θ) K₀ w₃ l)) := by
  obtain ⟨m,d,p,b,T,Y,E,place,simple,inputs,layout⟩ := a
  apply rewrite_values (inputs.spell big fit univ ok simple l)
  intro θ x top
  rcases layout θ x top with ⟨f,off⟩|⟨φ,hom,sp,go,h⟩
  · exact (off _).trans (f _).symm
  exact (congrArg (fun z => place.put x ((E (θ,x)).project z)) (projection hom sp go w₃ l).symm).trans
    (h _ (global_mem (O x) (inside θ x top) _ _ _))

theorem many {fs : List (Component O Θ)}
    (listed : ∀ f ∈ fs, Piece Γ S a₃ w₃ K₀ K e t f)
    (inside : Inside Γ S a₃) (big : 2 ≤ K) (fit : w₃.length ≤ K^e)
    (univ : Universal K w₃) (ok : Situated R₃ a₃ s₃ B₀) (l) :
    R₃.Written (fs.length*K^(totalPower e t))
      (fun θ => stack O θ (Z G S (a₃ θ) K₀ w₃ l) fs) := by
  induction fs with
  | nil => exact idle _ _
  | cons f fs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact join ((listed f (.head _)).script inside big fit univ ok l)
      (ih (fun z hz => listed z (.tail _ hz)))

section
open SWP.Prepare (Presents Tuple)
variable {fs : List (Component O Θ)}

/-! ## Pointwise criterion for a list of components to cover the base -/

def restrict (o : Orbit G steps) (g : Fin n) (mask : Fin o.node.b → Bool) : Tuple o :=
  fun i => if mask i then o.node.π i g else o.node.T.one

def Partition (O : Fin r → Orbit G steps) (θ : Θ) (x : Fin r) :
    List (Component O Θ) → (Fin (O x).node.b → Bool) → Prop
  | [],rest => ∀ i, rest i = false
  | f::fs,rest => ∃ on off : Fin (O x).node.b → Bool,
    (∀ i, rest i = (on i || off i)) ∧ (∀ i, on i = true → off i = false) ∧
    (∀ g, term G steps (O x).level g → Presents (O x) (restrict (O x) g on) (f θ g x)) ∧
    Partition O θ x fs off

theorem partition {x : Fin r} {θ : Θ} {g} {mask : Fin (O x).node.b → Bool}
    (p : Partition O θ x fs mask) (hg : term G steps (O x).level g) :
    Presents (O x) (restrict (O x) g mask) (stack O θ g fs x) := by
  induction fs generalizing mask with
  | nil =>
    refine ⟨G.one,(O x).node.coord.normal.group.1,(O x).node.action.one,?_⟩
    intro i
    have e : mask i = false := p i
    rw [restrict,e]
    exact Section.Hom.one ((O x).node.coord.onto i).mul (O x).node.coord.normal.group
  | cons f fs ih =>
    obtain ⟨on,off,cover,apart,yes,no⟩ := p
    obtain ⟨a,ha,e,at'⟩ := (yes g hg).mul (ih no)
    refine ⟨a,ha,e,?_⟩
    intro i
    rw [at']
    dsimp only [restrict]
    rw [cover]
    by_cases b : on i = true
    · rw [b,apart i b]
      exact (O x).node.T.mul_one _
    have c : on i = false := by cases e : on i with
      | false => rfl
      | true => exact (b e).elim
    rw [c]
    exact (O x).node.T.one_mul _

theorem cover (h : ∀ θ x, Γ.top x → Partition O θ x fs (fun _ => true)) :
    CoversBase Γ fs := by
  intro θ g x top hg
  have b : Presents (O x) (restrict (O x) g (fun _ => true)) ((O x).ψ g) :=
    ⟨g,hg,rfl,fun _ => rfl⟩
  exact ((partition (h θ x top) hg).equivalent b).mpr (fun _ => rfl)

/-! ## A single positive pattern restoring the reference in every selected orbit -/

def count (K e t H : Nat) := copiesFor H (K^(e+totalPower e t))
def pricePower (e t : Nat) := e+totalPower e t+e+1

theorem count_bound (big : 2 ≤ K) (span : H ≤ K^e) (t) :
    1 ≤ count K e t H ∧ count K e t H ≤ K^(pricePower e t) :=
  Prepare.pay big span (Nat.le_refl _)

def segment (R : Plan Γ S U Θ w₃.length) (a : Θ → Dictionary b 3)
    (K : PositiveWord b) (u : Pattern w₃.length N) (θ) :=
  initialWord (a θ) K ++ R.fill θ u

theorem restored (o : Orbit G steps) {a : Dictionary b 3} {K : PositiveWord b} {V}
    (d : o.ψ (diff G S V (copies (expand a w₃) l)) = o.ψ (Z G S a K w₃ l)) :
    o.ψ (evalPositive G S (initialWord a K ++ V)) =
      o.ψ (evalPositive G S (reference a K w₃ l)) := by
  have eq := congrArg (fun g => o.A.mul g (o.ψ (evalPositive G S
    (copies (expand a w₃) l)))) d
  rw [← o.node.action.map_mul,diff,G.mul_assoc,G.inv_mul,G.mul_one] at eq
  rw [word_eval_append,← actual,o.node.action.map_mul,o.node.action.map_mul _ (G.mul _ _),
    o.node.action.map_mul (Z _ _ _ _ _ _),eq]

def Solved (w : PositiveWord 3) (R : Plan Γ S U Θ w.length)
    (a : Θ → Dictionary b 3) (K₀ : PositiveWord b) (l : Nat) :=
  ∃ u : Pattern w.length N, u.length = l ∧ ∀ θ,
    ExtraCalls.Balanced (R.fill θ u) (copies (expand (a θ) w) l) ∧
    Response Γ.Z Γ.A (Top Γ.Z Γ.A)
      (fun x => (O x).ψ (Z G S (a θ) K₀ w l))
      (diff G S (R.fill θ u) (copies (expand (a θ) w) l)) ∧
    ∀ x, Γ.top x → (O x).ψ (evalPositive G S (segment (w₃:=w) R a K₀ u θ)) =
      (O x).ψ (evalPositive G S (reference (a θ) K₀ w l))

theorem solve (big : 2 ≤ K) (fit : w₃.length ≤ K^e) (univ : Universal K w₃)
    (ok : Situated R₃ a₃ s₃ B₀) (inside : Inside Γ S a₃)
    (few : fs.length ≤ K^e) (listed : ∀ f ∈ fs, Piece Γ S a₃ w₃ K₀ K e t f)
    (all : CoversBase Γ fs)
    (large : K^(e+totalPower e t)*Γ.span ≤ l) : Solved w₃ R₃ a₃ K₀ l := by
  have h := many listed inside big fit univ ok l
  have size : fs.length*K^(totalPower e t) ≤ K^(e+totalPower e t) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ few
  have answer : R₃.Written (K^(e+totalPower e t)) (fun θ x =>
      (O x).ψ (Z G S (a₃ θ) K₀ w₃ l)) :=
    rewrite_values (shorter h size) (fun θ x top =>
      all θ _ x top (global_mem (O x) (inside θ x top) _ _ _))
  obtain ⟨u,len,e⟩ := answer.realize large
  refine ⟨u,len,?_⟩
  intro θ
  obtain ⟨b,r⟩ := e θ
  rw [ok.1] at b r
  exact ⟨b,r,fun x top => restored (O x) (r.selected x top)⟩

/-! ## Balanced segments retain distinct left choices -/

theorem balance_words {a b₁ : Dictionary b 3}
    (h : ∀ i, ExtraCalls.Balanced (a i) (b₁ i)) (w) :
    ExtraCalls.Balanced (expand a w) (expand b₁ w) := by
  induction w with
  | nil => exact fun _ => rfl
  | cons i w ih => exact Prepare.join (h i) ih

theorem balance_copies (h : ExtraCalls.Balanced P V) (l) :
    ExtraCalls.Balanced (copies P l) (copies V l) := by
  induction l with
  | zero => exact fun _ => rfl
  | succ l ih => rw [Trials.head,Trials.head]; exact Prepare.join h ih

theorem balance_tail (ok : Situated R₃ a₃ s₃ B₀) (θ) (u : Pattern w₃.length N)
    (h : ExtraCalls.Balanced (a₃ θ left) (a₃ θ plain)) :
    ExtraCalls.Balanced (R₃.fill θ u) (copies (expand (plainLetters (a₃ θ)) w₃) u.length) := by
  have eq (i) : ExtraCalls.Balanced (a₃ θ i) (plainLetters (a₃ θ) i) := by
    unfold plainLetters
    by_cases e : i = left
    · rw [ite_eq_left e,e]; exact h
    rw [ite_eq_right e]; exact fun _ => rfl
  have b := R₃.keep θ u
  rw [ok.1] at b
  exact fun i => (b i).trans (balance_copies (balance_words eq _) _ i)

theorem balance (ok : Situated R₃ a₃ s₃ B₀) (θ) (u : Pattern w₃.length N)
    (h : ExtraCalls.Balanced (a₃ θ left) (a₃ θ plain)) (K) :
    ExtraCalls.Balanced (segment (w₃:=w₃) R₃ a₃ K u θ) (reference (a₃ θ) K w₃ u.length) :=
  Prepare.join (Prepare.join (Prepare.join h (fun _ => rfl)) (fun _ => rfl))
    (balance_tail ok θ u h)

theorem distinct (ok : Situated R₃ a₃ s₃ B₀) (θ) (u : Pattern w₃.length N)
    (h : Variant U (a₃ θ left) (a₃ θ plain)) (K) :
    Variant U (segment (w₃:=w₃) R₃ a₃ K u θ) (reference (a₃ θ) K w₃ u.length) :=
  Prepare.distinct (Prepare.distinct (Prepare.distinct h (fun _ => rfl)) (fun _ => rfl))
    (balance_tail ok θ u h.1)

theorem same_word {a b₁ : Dictionary b 3} (e : ∀ i, a i = b₁ i) (w) :
    expand a w = expand b₁ w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [expand,expand,e,ih]

theorem fixed (A : Θ → PositiveWord b) (B V p) (θ θ') (w l) :
    reference (alphabet A B V p θ) V w l = reference (alphabet A B V p θ') V w l := by
  have eq (i) : plainLetters (alphabet A B V p θ) i = plainLetters (alphabet A B V p θ') i := by
    by_cases e : i = left
    · rw [e]; rfl
    unfold plainLetters
    rw [ite_eq_right e,ite_eq_right e,alphabet,alphabet,ite_eq_right e,ite_eq_right e]
  unfold reference initialWord
  rw [eq,eq,same_word eq]

/-! ## Positive segment length and total expansion -/

def wordPower (e t : Nat) := e+e+1+e+1+(pricePower e t+(e+e))+1

theorem reference_length {a : Dictionary b 3} (big : 2 ≤ K) (fit : w₃.length ≤ K^e)
    (sz : AltInvert.Small a (K^e)) (len : V.length ≤ K^e) (span : H ≤ K^e) (t) :
    (reference a V w₃ (count K e t H)).length ≤ K^(wordPower e t) := by
  have small : AltInvert.Small (plainLetters a) (K^e) := by
    intro i
    unfold plainLetters
    by_cases e : i = left
    · rw [ite_eq_left e]; exact sz _
    rw [ite_eq_right e]; exact sz _
  have ax : Bound K e (plainLetters a left).length := ⟨small _⟩
  have middle : Bound K e V.length := ⟨len⟩
  have z : Bound K e (plainLetters a plain).length := ⟨small _⟩
  have first := (ax.plus middle big).plus z big
  have d : Bound K (e+e) (expand (plainLetters a) w₃).length := by
    constructor
    rw [Nat.pow_add]
    exact Nat.le_trans (AltInvert.expand_length small _) (Nat.mul_le_mul_right _ fit)
  have num : Bound K (pricePower e t) (count K e t H) := ⟨(count_bound big span t).2⟩
  rw [reference,initialWord,List.length_append,List.length_append,
    List.length_append,WordMerge.copies_length]
  exact (first.plus (num.prod d) big).le

theorem size (ok : Situated R₃ a₃ s₃ B₀) (θ) (u : Pattern w₃.length N)
    (h : ExtraCalls.Balanced (a₃ θ left) (a₃ θ plain))
    (big : 2 ≤ K) (fit : w₃.length ≤ K^e)
    (sz : AltInvert.Small (a₃ θ) (K^e)) (len : V.length ≤ K^e)
    (span : Γ.span ≤ K^e) (length : u.length = count K e t Γ.span) :
    (segment (w₃:=w₃) R₃ a₃ V u θ).length ≤ K^(wordPower e t) := by
  rw [(balance ok θ u h V).length,length]
  exact reference_length big fit sz len span _

end

end SWP.Erase
