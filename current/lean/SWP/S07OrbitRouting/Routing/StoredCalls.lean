import SWP.S06FactorActions.Reduction.BinaryExpansion

/-! # Pair a positive letter and its saved inverse at entry to the third tree -/

namespace SWP.Stored
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step Model)
open SWP.Earlier (Orbit)
open SWP.WordMerge (count weight)
open SWP.AltInvert (Dictionary Small expand val)
open SWP.ExtraCalls (Keys Balanced Variant diff)
open SWP.LastTree (Family Top Response Solution Refinement)
open SWP.ControlGate (Values)
open SWP.DyadicCalendar (ceilLog)
open SWP.Periods (Tree)
variable {a b c d e f h i j l m n p q r s t u v w B C K L M N Q : Nat} {G : FinGroup n}
  {steps : List Step} {O : Fin r → Orbit G steps} {o : Orbit G steps} {gen : Fin 2 → Fin n}
  {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q} {A : Fin q → Prop}
  {R : Dictionary 2 b} {I D : Dictionary b b} {P V W X : PositiveWord b} {req : Fin N → Values O}
  {α β : Fin b} {tr : Tree}
open SWP.ExtraCalls (either)
variable {F : Fin r → Nat}
open SWP.Successive (Short)
variable {Z : Keys O Q} {X₀ : Refinement J Z F (K^10)} {A₃ : Fin Q → Prop}
open SWP.RootWords (Cost star Done limit initial factor budget)
open SWP.Extract (pack)
open SWP.Gain (Pair)
variable {code : Pair b 2} {x y : Fin (b*2)} {W₀ : PositiveWord (b*2)}

def lo : Fin 2 := ⟨0,by decide⟩
def hi : Fin 2 := ⟨1,by decide⟩

theorem apart : hi ≠ lo := fun h => Nat.noConfusion (congrArg Fin.val h)

theorem bit (z : Fin 2) : z = lo ∨ z = hi := by
  cases z with
  | mk n l =>
    cases n with
    | zero => exact .inl rfl
    | succ n =>
      cases n with
      | zero => exact .inr rfl
      | succ n => exact (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ
          (Nat.lt_of_succ_lt_succ l))).elim

def turn (z : Fin 2) := if z = lo then hi else lo

theorem turn_turn (z : Fin 2) : turn (turn z) = z := by
  rcases bit z with rfl|rfl
  · rw [turn,turn,ite_eq_left rfl,ite_eq_right apart]
  rw [turn,turn,ite_eq_right apart,ite_eq_left rfl]

def twin (code : Pair b 2) (x) := pack (code.left x) (turn (code.right x))

def partner (code : Pair b 2) : Dictionary (b*2) (b*2) := fun x => [twin code x]

theorem twin_twin (code : Pair b 2) (x) : twin code (twin code x) = x := by
  rw [twin,twin,code.fst,code.snd,turn_turn,code.recover]

def write (b : Nat) : Dictionary (b*2) b := fun i => [pack i lo]

def read (code : Pair b 2) (I : Dictionary b b) : Dictionary b (b*2) :=
  fun x => if code.right x = lo then [code.left x] else I (code.left x)

theorem read_lo (code : Pair b 2) (I : Dictionary b b) (i) :
    read code I (pack i lo) = [i] := by
  rw [read,code.snd,code.fst,ite_eq_left rfl]

theorem read_hi (code : Pair b 2) (I : Dictionary b b) (i) :
    read code I (pack i hi) = I i := by
  rw [read,code.snd,code.fst,ite_eq_right apart]

theorem small (code : Pair b 2) (short : Short I w) : Small (read code I) (2^w) := by
  intro x
  unfold read
  rcases Decidable.em (code.right x = lo) with yes|no
  · rw [ite_eq_left yes]
    exact Nat.pow_pos (by decide : 0 < 2)
  rw [ite_eq_right no]
  exact short.small _

theorem write_small (b) : Small (write b) 1 := fun _ => Nat.le_refl 1

theorem unit (code : Pair b 2) (P) : Cost (partner code) P P.length := by
  have a : Small (partner code) 1 := fun _ => Nat.le_refl _
  have l := AltInvert.expand_length a P
  rw [Nat.mul_one] at l
  exact ⟨Nat.le_refl _,l⟩

/-! ## Reversing a stored block twice returns the original word -/

theorem star_cons (code : Pair b 2) (x) (P) :
    star (partner code) (x::P) = star (partner code) P ++ [twin code x] := by
  rw [RootWords.star,Transport.rev,Prepare.expand_add]
  rfl

theorem involution (code : Pair b 2) (P : PositiveWord (b*2)) :
    star (partner code) (star (partner code) P) = P := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [star_cons,RootWords.star_add,star_cons,twin_twin,ih]
    rfl

theorem equal_length (code : Pair b 2) (P : PositiveWord (b*2)) :
    (star (partner code) P).length = P.length := by
  apply Nat.le_antisymm (unit _ _).star
  have h := (unit code (star (partner code) P)).star
  rw [involution] at h
  exact h

theorem stored_pair (code : Pair b 2) (h : Short I w)
    (l : W₀.length ≤ L) :
    (expand (read code I) W₀).length ≤ L*2^w ∧
    (expand (read code I) (star (partner code) W₀)).length ≤ L*2^w := by
  constructor
  · exact Nat.le_trans (AltInvert.expand_length (small code h) _) (Nat.mul_le_mul_right _ l)
  apply Nat.le_trans (AltInvert.expand_length (small code h) _)
  rw [equal_length]
  exact Nat.mul_le_mul_right _ l

/-! ## Evaluation of stored inverses on the fixed earlier actions -/

def letters (G : FinGroup n) (S : Fin b → Fin n) (code : Pair b 2)
    (I : Dictionary b b) := val G S (read code I)

theorem old (code : Pair b 2) (I : Dictionary b b) (S : Fin b → Fin n) (G : FinGroup n) (i) :
    letters G S code I (pack i lo) = S i := by
  rw [letters,val,read_lo,evalPositive,evalPositive,G.mul_one]

theorem inverse (code : Pair b 2) (ok : o.good S I) (i) :
    o.ψ (letters G S code I (pack i hi)) = o.A.inv (o.ψ (S i)) := by
  rw [letters,val,read_hi,AltLoops.evaluate o.node.action]
  exact (inv_eq_of_mul_eq_one o.A (ok i)).symm

theorem exchange (code : Pair b 2) (ok : o.good S I) (x) :
    o.ψ (letters G S code I (twin code x)) = o.A.inv (o.ψ (letters G S code I x)) := by
  obtain ⟨i,j,e⟩ := Gain.decode x
  rw [← e,twin,code.fst,code.snd]
  rcases bit j with rfl|rfl
  · rw [turn,ite_eq_left rfl,inverse code ok,old]
  rw [turn,ite_eq_right apart,old,inverse code ok,inv_inv]

theorem paired (code : Pair b 2) (ok : o.good S I) :
    o.good (letters G S code I) (partner code) := by
  intro x
  change o.A.mul (o.ψ (letters G S code I x))
    (evalPositive o.A (fun y => o.ψ (letters G S code I y)) [twin code x]) = o.A.one
  rw [evalPositive,evalPositive,o.A.mul_one,exchange code ok,o.A.mul_inv]

theorem companion (code : Pair b 2) (ok : o.good S I) (W) :
    o.ψ (evalPositive G S (expand (read code I) (star (partner code) W))) =
      o.A.inv (o.ψ (evalPositive G S (expand (read code I) W))) := by
  rw [AltInvert.evaluate,AltInvert.evaluate]
  exact RootWords.star_eval (paired code ok) _

/-! ## Preservation of balance, binary distinctness and responses under decoding -/

def binary (R : Dictionary 2 b) (D : Dictionary b a) : Dictionary 2 a :=
  fun i => expand R (D i)

theorem composed (R : Dictionary 2 b) (D : Dictionary b a) (W : PositiveWord a) :
    expand R (expand D W) = expand (binary R D) W := by
  induction W with
  | nil => rfl
  | cons x W ih => rw [expand,Prepare.expand_add,ih];rfl

theorem balance {P V : PositiveWord a} (D : Dictionary b a) (eq : ExtraCalls.Balanced P V) :
    ExtraCalls.Balanced (expand D P) (expand D V) := by
  intro i
  unfold count
  rw [LeafWords.expand_weight,LeafWords.expand_weight,eq.weight]

theorem decode_variant {P V : PositiveWord a} {D : Dictionary b a}
    (ok : Variant (binary R D) P V) : Variant R (expand D P) (expand D V) := by
  refine ⟨balance _ ok.1,?_⟩
  rw [composed,composed]
  exact ok.2

theorem evaluation {P V : PositiveWord a} (D : Dictionary b a) (G : FinGroup n) (S : Fin b → Fin n) :
    diff G S (expand D P) (expand D V) = diff G (val G S D) P V := by
  rw [diff,AltInvert.evaluate,AltInvert.evaluate]
  rfl

theorem read_write (code : Pair b 2) (I : Dictionary b b) (P) :
    expand (read code I) (expand (write b) P) = P := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    change expand (read code I) (pack i lo :: expand (write b) P) = _
    rw [expand,read_lo,ih]
    rfl

theorem encode_variant (code : Pair b 2) (I : Dictionary b b) (p : Variant R P V) :
    Variant (binary R (read code I)) (expand (write b) P) (expand (write b) V) := by
  refine ⟨balance _ p.1,?_⟩
  rw [← composed,← composed,read_write,read_write]
  exact p.2

theorem encode_solution (code : Pair b 2) (I : Dictionary b b) (sol : Solution S R J A req V) :
    Solution (letters G S code I) (binary R (read code I)) J A req (expand (write b) V) := by
  intro i
  obtain ⟨P,ok,h⟩ := sol i
  refine ⟨_,encode_variant code I ok,?_⟩
  rw [letters,← evaluation,read_write,read_write]
  exact h

section
open SWP.RootWords (Levels Entry Frame OrdinaryWork Shapes EarlierKeys Saved plainPower)

/-! ## One decoding cost for a reference, every variant and their companions -/

def HasMate (S : Fin b → Fin n) (J : Keys O q) (A : Fin q → Prop)
    (P : PositiveWord b) (L : Nat) :=
  P.length ≤ L ∧ ∃ V : PositiveWord b, V.length ≤ L ∧
    ∀ x, EarlierKeys J A x → (O x).ψ (evalPositive G S V) =
      (O x).A.inv ((O x).ψ (evalPositive G S P))

theorem has_mate (code : Pair b 2) (keep : Saved S I J A) (short : Short I w)
    (l : W₀.length ≤ L) :
    HasMate S J A (expand (read code I) W₀) (L*2^w) := by
  obtain ⟨a,d⟩ := stored_pair code short l
  exact ⟨a,_,d,fun x earlier => companion code (keep x earlier) _⟩

def Complete (S : Fin b → Fin n) (R : Dictionary 2 b) (J : Keys O q) (A : Fin q → Prop)
    (Z : Keys O Q) (C : Fin Q → Prop) (req : Fin N → Values O) (L : Nat) :=
  ∃ V, HasMate S J A V L ∧ ∀ i, ∃ P, Variant R P V ∧ HasMate S J A P L ∧
    Response Z C (Top Z C) (req i) (diff G S P V)

theorem Complete.solution (p : Complete S R J A Z A₃ req L) :
    ∃ V, V.length ≤ L ∧ Solution S R Z A₃ req V := by
  obtain ⟨V,a,h⟩ := p
  refine ⟨V,a.1,?_⟩
  intro i
  obtain ⟨P,d,_,v⟩ := h i
  exact ⟨P,d,v⟩

theorem decode (keep : Saved S I J A) (short : Short I w)
    (p : Done (letters G S code I) (binary R (read code I)) (partner code) Z A₃ req L) :
    Complete S R J A Z A₃ req (L*2^w) := by
  obtain ⟨V,l,a⟩ := p
  refine ⟨_,has_mate code keep short l.plain,?_⟩
  intro i
  obtain ⟨P,d,g⟩ := a i
  have e := (l.transfer d.1).plain
  exact ⟨_,decode_variant d,has_mate code keep short e,by rw [evaluation];exact g⟩

theorem code_price (K h w u e d) :
    budget K (limit K (plainPower h w u + 1)) e d * 2^(w*(ceilLog K*ceilLog K)) =
      budget K (limit K (initial h w u)) e d := by
  rw [initial,RootWords.limit_add K (plainPower h w u+1) w]
  unfold budget
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm ((K^e)^d)]
  rfl

/-! ## Prepare positive terminal words without expanding inverse companions -/

theorem encode (code : Pair b 2) (I : Dictionary b b)
    (l : V.length ≤ L) (a : Solution S R J A req V) :
    Done (letters G S code I) (binary R (read code I)) (partner code) J A req L := by
  have le := AltInvert.expand_length (write_small b) V
  rw [Nat.mul_one] at le
  exact ⟨_,(unit code _).mono (Nat.le_trans le l),encode_solution code I a⟩

theorem leaf (code : Pair b 2) (f : Frame K s v gen lab O req)
    (rounds : steps.length = 3*DyadicCalendar.rounds K) (few : b ≤ K^h)
    (apart : LeafWords.Apart R α β) (fam : Family J A)
    (data : (∃ z, A z) → Levels K u S J A req ∧
      ∃ D t M, LastTree.Result K h w d S J A F I D t M) :
    Done (letters G S code I) (binary R (read code I)) (partner code) J A req
      (limit K (plainPower h w u+1)) := by
  rcases either fam.cases with yes|no
  · obtain ⟨⟨pol,B,p,base,valid⟩,D,t,M,result⟩ := data yes
    obtain ⟨V,l,a⟩ := LeafWords.leaf f.big rounds p f.sch f.cat fam f.ore valid
      (LeafWords.actual result) result.length apart (RootWords.alphabet f.big few) base
    exact encode code I (Nat.le_trans l (RootWords.limit_mono (Nat.le_succ _) K)) a
  exact encode (V:=[α,β]) code I (RootWords.two f.big _)
    (RootWords.empty apart (fun z a => no ⟨z,a⟩))

structure Program (K c s h w u : Nat) (S : Fin b → Fin n) (R : Dictionary 2 b)
    (I : Dictionary b b) (code : Pair b 2) (X : Refinement J Z F (K^10))
    (A : Fin q → Prop) (req : Fin N → Values O) (tr : Tree) : Prop where
  keys : Q ≤ K^s
  entry : Entry K h w S J A tr I F Z X
  levels : ∀ d C, Family Z C → LastTree.Reach Z X.color tr (X.Back A) C d →
    (∃ z, C z) → Levels K u S Z C req
  work : OrdinaryWork K c s (letters G S code I) (binary R (read code I)) (partner code)
    Z X.color req (limit K (plainPower h w u+1)) tr (X.Back A)
  refine : Shapes K c s S R Z (X.Back A) req

theorem Program.run (p : Program K c s h w u S R I code X₀ A req tr)
    (f : Frame K s v gen lab O req) (fam : Family J A)
    (rounds : steps.length = 3*DyadicCalendar.rounds K) (few : b ≤ K^h)
    (apart : LeafWords.Apart R α β) :
    Complete S R J A Z (X₀.Back A) req
      (budget K (limit K (initial h w u)) (factor c s v) tr.depth) := by
  rw [← code_price]
  apply decode (code:=code) p.entry.saved p.entry.short
  apply p.work.run f p.keys (fam.back X₀) (Nat.le_refl _)
  intro d C a path
  exact leaf (d:=d) (F:=F) code f rounds few apart a
    (fun m => ⟨p.levels _ _ a path m,p.entry.inv _ _ path⟩)

end

end SWP.Stored
