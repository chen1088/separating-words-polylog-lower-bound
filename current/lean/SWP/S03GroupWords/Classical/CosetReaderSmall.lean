import SWP.S05SimpleGroups.SignatureDot
import SWP.S03GroupWords.Classical.SimultaneousLinear

/-! # Boolean formulas on input bits with fan-in two -/

namespace SWP.CosetReader
open SWP.PositiveWalk
variable {a b c d e f h i j k l m n p q r t u v : Nat} {α β γ Ω ι : Type} {I : Ω → ι → Bool}
  {P Q : Ω → Prop}

set_option genInjectivity false in
inductive Formula (ι : Type) where
  | bit (i : ι)
  | fixed (b : Bool)
  | neg (p : Formula ι)
  | both (p q : Formula ι)
  | either (p q : Formula ι)

def Formula.depth : Formula ι → Nat
  | .bit _ | .fixed _ => 0
  | .neg p => p.depth + 1
  | .both p q | .either p q => max p.depth q.depth + 1

def Formula.eval (x : ι → Bool) : Formula ι → Prop
  | .bit i => x i = true
  | .fixed b => b = true
  | .neg p => ¬p.eval x
  | .both p q => p.eval x ∧ q.eval x
  | .either p q => p.eval x ∨ q.eval x

def Wire (I : Ω → ι → Bool) (h : Nat) (P : Ω → Prop) :=
  ∃ c : Formula ι, c.depth ≤ h ∧ ∀ x, c.eval (I x) ↔ P x

theorem Wire.congr (p : Wire I h P) (e : ∀ x, P x ↔ Q x) : Wire I h Q := by
  obtain ⟨c,b,f⟩ := p
  exact ⟨c,b,fun x => (f x).trans (e x)⟩

theorem Wire.mono (p : Wire I h P) (b : h ≤ k) : Wire I k P := by
  obtain ⟨c,a,e⟩ := p
  exact ⟨c,Nat.le_trans a b,e⟩

theorem Wire.neg (p : Wire I h P) : Wire I (h+1) (fun x => ¬P x) := by
  obtain ⟨c,b,e⟩ := p
  exact ⟨.neg c,Nat.succ_le_succ b,fun x =>
    ⟨fun f z => f ((e x).mpr z),fun f z => f ((e x).mp z)⟩⟩

theorem max_le (a : i ≤ h) (b : j ≤ h) : max i j ≤ h := by
  rw [Nat.max_def]
  by_cases p : i ≤ j
  · rw [ite_eq_left p]; exact b
  rw [ite_eq_right p]; exact a

theorem Wire.both (p : Wire I h P) (q : Wire I h Q) : Wire I (h+1) (fun x => P x ∧ Q x) := by
  obtain ⟨c,b,e⟩ := p
  obtain ⟨d,l,f⟩ := q
  exact ⟨.both c d,Nat.succ_le_succ (max_le b l),fun x =>
    ⟨fun z => ⟨(e x).mp z.1,(f x).mp z.2⟩,fun z => ⟨(e x).mpr z.1,(f x).mpr z.2⟩⟩⟩

theorem Wire.either (p : Wire I h P) (q : Wire I h Q) : Wire I (h+1) (fun x => P x ∨ Q x) := by
  obtain ⟨c,b,e⟩ := p
  obtain ⟨d,l,f⟩ := q
  exact ⟨.either c d,Nat.succ_le_succ (max_le b l),fun x =>
    ⟨fun z => Or.imp (e x).mp (f x).mp z,fun z => Or.imp (e x).mpr (f x).mpr z⟩⟩

theorem Wire.constant (I : Ω → ι → Bool) (h : Nat) (D : Prop) [Decidable D] :
    Wire I h (fun _ => D) := by
  by_cases p : D
  · exact ⟨.fixed true,Nat.zero_le _,fun _ => ⟨fun _ => p,fun _ => rfl⟩⟩
  exact ⟨.fixed false,Nat.zero_le _,fun _ =>
    ⟨fun e => (Bool.noConfusion (show false = true from e)),fun d => (p d).elim⟩⟩

theorem Wire.bit (I : Ω → ι → Bool) (i) : Wire I 0 (fun x => I x i = true) :=
  ⟨.bit i,Nat.le_refl _,fun _ => Iff.rfl⟩

section
variable {F : α → Ω → Prop}

/-! ## Balanced quantification over finite lists -/

theorem all_list (p : ∀ i, Wire I h (F i)) (xs : List α) (fit : xs.length ≤ 2^k) :
    Wire I (h+k) (fun x => ∀ i ∈ xs, F i x) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil =>
      exact (Wire.constant I h True).congr (fun _ =>
        ⟨fun _ _ a => (nomatch a),fun _ => trivial⟩)
    | cons i xs =>
      cases xs with
      | cons j ys => exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ fit)).elim
      | nil =>
        apply (p i).congr
        intro x
        constructor
        · intro e j hj
          cases hj with
          | head => exact e
          | tail _ a => cases a
        exact fun f => f i (.head _)
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two] at fit
    obtain ⟨ys,zs,rfl,le,ri⟩ := Signature.halve xs fit
    apply ((ih ys le).both (ih zs ri)).congr
    intro x
    constructor
    · intro both i hi
      exact (List.mem_append.mp hi).elim (both.1 i) (both.2 i)
    exact fun f => ⟨fun i a => f i (Sampling.mem_append_left a _),
      fun i a => f i (Sampling.mem_append_right _ a)⟩

theorem any_list (p : ∀ i, Wire I h (F i)) (xs : List α) (fit : xs.length ≤ 2^k) :
    Wire I (h+k) (fun x => ∃ i ∈ xs, F i x) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil =>
      apply (Wire.constant I h False).congr
      intro x
      exact ⟨False.elim,fun ⟨_,e,_⟩ => (nomatch e)⟩
    | cons i xs =>
      cases xs with
      | cons j ys => exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ fit)).elim
      | nil =>
        apply (p i).congr
        intro x
        constructor
        · exact fun z => ⟨i,.head _,z⟩
        rintro ⟨j,hj,a⟩
        cases hj with
        | head => exact a
        | tail _ h => cases h
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two] at fit
    obtain ⟨ys,zs,rfl,le,ri⟩ := Signature.halve xs fit
    apply ((ih ys le).either (ih zs ri)).congr
    intro x
    constructor
    · rintro (⟨i,h,e⟩|⟨i,h,e⟩)
      · exact ⟨i,Sampling.mem_append_left h _,e⟩
      exact ⟨i,Sampling.mem_append_right _ h,e⟩
    rintro ⟨i,h,e⟩
    exact (List.mem_append.mp h).imp (fun a => ⟨i,a,e⟩) (fun b => ⟨i,b,e⟩)

theorem all {F : Fin a → Ω → Prop} (fit : a ≤ 2^k) (p : ∀ i, Wire I h (F i)) :
    Wire I (h+k) (fun x => ∀ i, F i x) := by
  have le : (Catalog.points a).length ≤ 2^k := by rw [catalog_points_length]; exact fit
  exact (all_list p _ le).congr (fun _ => ⟨fun f i => f i (Catalog.point i),fun f i _ => f i⟩)

theorem any {F : Fin a → Ω → Prop} (fit : a ≤ 2^k) (p : ∀ i, Wire I h (F i)) :
    Wire I (h+k) (fun x => ∃ i, F i x) := by
  have le : (Catalog.points a).length ≤ 2^k := by rw [catalog_points_length]; exact fit
  exact (any_list p _ le).congr (fun _ => ⟨fun ⟨i,_,a⟩ => ⟨i,a⟩,
    fun ⟨i,a⟩ => ⟨i,Catalog.point i,a⟩⟩)

end

section

/-! ## Looking up predicates on a bounded list of possible values -/

def Cover (d : Nat) (f : Ω → α) :=
  ∃ g : Fin d → α, ∀ x, ∃ i, g i = f x

def Value (I : Ω → ι → Bool) (h : Nat) (f : Ω → α) :=
  ∀ z, Wire I h (fun x => f x = z)

/-- Every output bit can be requested independently. -/
def Lookup (I : Ω → ι → Bool) (h : Nat) (f : Ω → α) :=
  ∀ P : α → Prop, DecidablePred P → Wire I h (fun x => P (f x))

variable {F : Ω → α} {H : Ω → β}

theorem fin_cover (f : Ω → Fin d) : Cover d f := ⟨id,fun x => ⟨f x,rfl⟩⟩

theorem Value.congr (p : Value I h F) {G : Ω → α} (e : ∀ x, F x = G x) : Value I h G := by
  intro z
  exact (p z).congr (fun x => ⟨fun f => (e x).symm.trans f,fun f => (e x).trans f⟩)

theorem Value.mono (p : Value I h F) (le : h ≤ k) : Value I k F :=
  fun z => (p z).mono le

theorem Value.const [DecidableEq α] (I : Ω → ι → Bool) (h) (z : α) :
    Value I h (fun _ => z) := fun t => Wire.constant I _ (z = t)

theorem Lookup.mono (p : Lookup I h F) (le : h ≤ k) : Lookup I k F :=
  fun P d => (p P d).mono le

theorem Lookup.congr (p : Lookup I h F) {G : Ω → α} (e : ∀ x, F x = G x) : Lookup I h G := by
  intro P d
  exact (p P d).congr (fun x => by rw [e x])

theorem Lookup.map (p : Lookup I h F) (g : α → β) :
    Lookup I h (fun x => g (F x)) := fun P d => p (fun z => P (g z)) (fun z => d (g z))

theorem Lookup.value [DecidableEq α] (p : Lookup I h F) : Value I h F :=
  fun z => p (fun x => x = z) (fun _ => decEq _ _)

theorem Lookup.bit (p : Lookup I h F) (g : α → Bool) :
    Wire I h (fun x => g (F x) = true) := p (fun z => g z = true) (fun _ => decEq _ _)

theorem Lookup.attach (a : Value I h F) (b : Lookup I h H)
    (cover : Cover d F) (fit : d ≤ 2^k) :
    Lookup I (h+1+k) (fun x => (F x,H x)) := by
  obtain ⟨g,e⟩ := cover
  intro D dec
  have q (i) := b (fun z => D (g i,z)) (fun z => dec _)
  apply (any fit (fun i => (a (g i)).both (q i))).congr
  intro x
  constructor
  · rintro ⟨i,f,p⟩
    change D (F x,H x)
    rw [f]
    exact p
  intro p
  obtain ⟨i,f⟩ := e x
  exact ⟨i,f.symm,by rw [f]; exact p⟩

theorem Value.lookup (a : Value I h F) (cover : Cover d F) (fit : d ≤ 2^k) :
    Lookup I (h+1+k) F := by
  have b : Lookup I h (fun _ : Ω => ()) := fun P d => @Wire.constant _ _ I h (P ()) (d ())
  exact (Lookup.attach a b cover fit).map Prod.fst

theorem Value.binary (a : Value I h F) (b : Value I h H)
    (c : Cover d F) (e : Cover m H) (fit : d ≤ 2^k) (le : m ≤ 2^l)
    (g : α → β → γ) : Lookup I (h+1+l+1+k) (fun x => g (F x) (H x)) :=
  (Lookup.attach (a.mono (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)))
    (b.lookup e le) c fit).map (fun p => g p.1 p.2)

end

section
open SWP.Pairing
open SWP.Rank (Rows diff tr)
open SWP.Restriction (Bound)
open SWP.SimultaneousLinear (Alphabet Factors pack unpack record read_record)
variable {R : Type} [Field R] {M : Fin n → Mat R r} {label : R → Fin q} {G : FinGroup n}
  {T : FinGroup m} {π : Fin n → Fin m}

/-! ## Counting small changes by rectangular matrices padded with zeros -/

abbrev Shape (R : Type) (k r : Nat) := Rows R k r × Rows R k r

def Matches (D : Mat R r) (p : Shape R k r) :=
  ∀ i j, diff D i j = dot (tr p.1 i) (tr p.2 j)

theorem pad {D : Mat R r} {p : Shape R k r} (h : Matches D p) (d) :
    ∃ z : Shape R (k+d) r, Matches D z := by
  induction d with
  | zero => exact ⟨p,h⟩
  | succ d ih =>
    obtain ⟨⟨x,y⟩,e⟩ := ih
    refine ⟨(Rank.addRow (Rank.zeros R r) x,Rank.addRow (Rank.zeros R r) y),?_⟩
    intro i j
    rw [Rank.dot_head]
    change diff D i j = (0:R)*0 + dot (tr x i) (tr y j)
    rw [zero_mul,zero_add]
    exact e i j

theorem shape {D : Mat R r} (h : Bound D k) : ∃ z : Shape R k r, Matches D z := by
  obtain ⟨b,le,⟨B⟩⟩ := h
  obtain ⟨d,rfl⟩ := SWP.gap le
  exact pad (p:=(tr B.out,B.coord)) B.factor d

theorem bound_cases [DecidableEq R] (D : Mat R r) (k) : Bound D k ∨ ¬Bound D k := by
  obtain ⟨b,_,⟨B⟩⟩ := Rank.rank_exists D
  by_cases le : b ≤ k
  · exact .inl ⟨b,le,⟨B⟩⟩
  refine .inr ?_
  rintro ⟨j,a,⟨C⟩⟩
  exact le (Nat.le_trans (B.compare C) a)

theorem shape_codes [DecidableEq R] (alpha : Alphabet R q label)
    (faith : Factors M id) (k) :
    ∃ C : Fin n → Fin ((q^r)^k*(q^r)^k),
      ∀ x y, Bound (M x) k → Bound (M y) k → C x = C y → x = y := by
  have a (x) : ∃ z : Shape R k r, Bound (M x) k → Matches (M x) z := by
    rcases bound_cases (M x) k with h|no
    · obtain ⟨z,p⟩ := shape h
      exact ⟨z,fun _ => p⟩
    exact ⟨(fun _ _ => 0,fun _ _ => 0),fun p => (no p).elim⟩
  obtain ⟨f,e⟩ := CosetWords.finite_selection _ a
  refine ⟨fun x => pack (record label (f x).1) (record label (f x).2),?_⟩
  intro x y hx hy eq
  have p := read_record alpha (unpack eq).1
  have t := read_record alpha (unpack eq).2
  exact faith _ _ (SimultaneousLinear.same_change (fun i j => (e x hx i j).trans
    ((dot_congr (fun l => p l i) (fun l => t l j)).trans (e y hy i j).symm)))

theorem representatives {P : Fin n → Prop} (zero : Fin n) (C : Fin n → Fin d)
    (dec : ∀ x, P x ∨ ¬P x) (inj : ∀ x y, P x → P y → C x = C y → x = y) :
    ∃ f : Fin d → Fin n, ∀ x, P x → ∃ i, f i = x := by
  have a (i) : ∃ y, ∀ x, P x → C x = i → y = x := by
    have cases (x) : (P x ∧ C x = i) ∨ ¬(P x ∧ C x = i) := by
      rcases dec x with p|q
      · by_cases t : C x = i
        · exact .inl ⟨p,t⟩
        exact .inr (fun h => t h.2)
      exact .inr (fun h => q h.1)
    rcases Rank.finite cases with ⟨y,p,t⟩|no
    · exact ⟨y,fun x h e => inj _ _ p h (t.trans e.symm)⟩
    exact ⟨zero,fun x h e => (no x ⟨h,e⟩).elim⟩
  obtain ⟨f,e⟩ := CosetWords.finite_selection _ a
  exact ⟨f,fun x h => ⟨C x,e _ _ h rfl⟩⟩

def choices (q r : Nat) := q^(8*r)

theorem small_list [DecidableEq R] (alpha : Alphabet R q label)
    (faith : Factors M id) (zero : Fin n) :
    ∃ f : Fin (choices q r) → Fin n, ∀ x, Bound (M x) 4 → ∃ i, f i = x := by
  obtain ⟨C,h⟩ := shape_codes alpha faith 4
  have eq : choices q r = (q^r)^4 * (q^r)^4 := by
    rw [choices,← Nat.pow_add,← Nat.pow_mul,Nat.mul_comm r]
  rw [eq]
  exact representatives zero C (fun x => bound_cases (M x) 4) h

/-! ## Actual binary input alphabets and matrix comparisons -/

def Separates (bits : α → Fin k → Bool) :=
  ∀ x y, (∀ i, bits x i = bits y i) → x = y

theorem digits (le : n ≤ 2^k) : ∃ bits : Fin n → Fin k → Bool, Separates bits := by
  induction k generalizing n with
  | zero =>
    refine ⟨fun _ _ => false,?_⟩
    have z (i : Fin n) := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
      (Nat.lt_of_lt_of_le i.isLt (show n ≤ 1 from le)))
    exact fun x y _ => Fin.ext ((z x).trans (z y).symm)
  | succ k ih =>
    obtain ⟨bits,h⟩ := ih (Nat.le_refl _)
    let val (z : Bool × Fin (2^k)) := if z.1 then 2^k + z.2.val else z.2.val
    have p (i : Fin n) : ∃ z, val z = i.val := by
      by_cases small : i.val < 2^k
      · exact ⟨(false,⟨i.val,small⟩),rfl⟩
      obtain ⟨t,e⟩ := SWP.gap (Nat.le_of_not_gt small)
      have bound := Nat.lt_of_lt_of_le i.isLt le
      rw [Nat.pow_succ,Nat.mul_two,← e] at bound
      exact ⟨(true,⟨t,Nat.lt_of_add_lt_add_left bound⟩),e⟩
    obtain ⟨f,eq⟩ := CosetWords.finite_selection _ p
    refine ⟨fun x => Rank.cons (f x).1 (bits (f x).2),?_⟩
    intro x y e
    have a : (f x).1 = (f y).1 := e (Rank.first k)
    have b : (f x).2 = (f y).2 := h _ _ (fun i => e i.succ)
    apply Fin.ext
    rw [← eq x,← eq y]
    unfold val
    rw [a,b]

omit [Field R] in
theorem encoding (alpha : Alphabet R q label) (le : q ≤ 2^k) :
    ∃ bits : R → Fin k → Bool, Separates bits := by
  obtain ⟨bits,h⟩ := digits le
  exact ⟨fun x => bits (label x),fun x y e => alpha.inj x y (h _ _ e)⟩

theorem compare_bit {f : Ω → Bool} (p : Wire I h (fun x => f x = true)) (b) :
    Wire I (h+1) (fun x => f x = b) := by
  cases b with
  | true => exact p.mono (Nat.le_succ _)
  | false =>
    apply p.neg.congr
    intro x
    cases f x <;> decide

theorem from_bits {f : Ω → α} {bits : α → Fin k → Bool} (sep : Separates bits)
    (p : ∀ i, Wire I h (fun x => bits (f x) i = true)) :
    Value I (h+1+k) f := by
  intro z
  apply (all (Nat.le_of_lt (Nat.lt_two_pow_self (n:=k)))
    (fun i => compare_bit (p i) (bits z i))).congr
  exact fun x => ⟨sep _ _,fun e i => congrArg (fun y => bits y i) e⟩

def Signal (I : Ω → ι → Bool) (h : Nat) (D : Ω → Mat R r) :=
  ∀ i j, Value I h (fun x => D x i j)

omit [Field R] in
theorem test_matrix {F : Ω → Fin n} (faith : Factors M id)
    (p : Signal I h (fun x => M (F x))) (fit : r ≤ 2^u) :
    Value I (h+u+u) F := by
  intro z
  apply (all fit (fun i => all fit (fun j => p i j (M z i j)))).congr
  exact fun x => ⟨faith _ _,fun e i j => congrArg (fun y => M y i j) e⟩

end

section

/-! ## A balanced tree for group multiplication -/

theorem balanced {Ready : List α → Nat → Prop} (empty : Ready [] h)
    (single : ∀ i, Ready [i] h)
    (join : ∀ xs ys t, Ready xs t → Ready ys t → Ready (xs++ys) (t+d))
    (xs : List α) (fit : xs.length ≤ 2^u) : Ready xs (h+u*d) := by
  induction u generalizing xs with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    cases xs with
    | nil => exact empty
    | cons i xs =>
      cases xs with
      | nil => exact single i
      | cons _ _ => exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ fit)).elim
  | succ u ih =>
    rw [Nat.pow_succ,Nat.mul_two] at fit
    obtain ⟨ys,zs,rfl,a,b⟩ := Signature.halve xs fit
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact join _ _ _ (ih ys a) (ih zs b)

def product (G : FinGroup n) (F : α → Fin n) : List α → Fin n
  | [] => G.one
  | i::l => G.mul (F i) (product G F l)

theorem prod_append (G : FinGroup n) (F : α → Fin n) (l v) :
    product G F (l++v) = G.mul (product G F l) (product G F v) := by
  induction l with
  | nil => exact (G.one_mul _).symm
  | cons i l ih =>
    change G.mul (F i) (product G F (l++v)) = G.mul (G.mul _ _) _
    rw [ih,G.mul_assoc]

theorem prod_single (G : FinGroup n) (F : α → Fin n) (i) : product G F [i] = F i :=
  G.mul_one _

theorem take_le (xs : List α) (i) : (xs.take i).length ≤ xs.length := by
  induction xs generalizing i with
  | nil => cases i <;> exact Nat.le_refl _
  | cons x xs ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact Nat.succ_le_succ (ih _)

variable {G : FinGroup n} {T : FinGroup m} {π : Fin n → Fin m} {F : Ω → α → Fin n}

def level (k : Nat) := 1+k+1+k

theorem read_product (ep : SimpleQuotients.Epi G T π) (index : m ≤ 2^k)
    (one : ∀ i, Value I h (fun x => π (F x i))) (l : List α) (fit : l.length ≤ 2^u) :
    Value I (h+u*level k) (fun x => π (product G (F x) l)) := by
  apply balanced (Ready:=fun l t => Value I t (fun x => π (product G (F x) l))) _ _ _ l fit
  · exact Value.const I _ (π G.one)
  · exact fun i => (one i).congr (fun x => congrArg π (prod_single G (F x) i).symm)
  intro a b t p q
  have z := (p.binary q (fin_cover _) (fin_cover _) index index T.mul).value
  have e : t+1+k+1+k = t+level k := by
    unfold level
    rw [Nat.add_assoc t,Nat.add_assoc t,Nat.add_assoc t]
  rw [e] at z
  apply z.congr
  intro x
  rw [prod_append,ep.map_mul]

end

section
open SWP.Pairing
open SWP.Rank (Rows diff tr)
open SWP.Restriction (Bound)
open SWP.SimultaneousLinear (Alphabet Factors pack unpack record read_record)
variable {R : Type} [Field R] {M : Fin n → Mat R r} {label : R → Fin q} {G : FinGroup n}
  {T : FinGroup m} {π : Fin n → Fin m}
variable {F : Ω → α → Fin n} {bits : R → Fin k → Bool}

/-! ## Reading all prefixes from binary matrix entries -/

structure Input (I : Ω → ι → Bool) (h : Nat) (M : Fin n → Mat R r)
    (label : R → Fin q) (bits : R → Fin k → Bool) (F : Ω → α → Fin n) : Prop where
  alpha : Alphabet R q label
  faith : Factors M id
  small : ∀ x i, Bound (M (F x i)) 4
  width : q ≤ 2^k
  sep : Separates bits
  read : ∀ i j l t, Wire I h (fun x => bits (M (F x i) j l) t = true)

def matrixDepth (h k r : Nat) := h+1+k+r+r
def rankBits (k r : Nat) := k*(8*r)
def imageDepth (h k r : Nat) := matrixDepth h k r+1+rankBits k r
def prefixDepth (h k r u : Nat) := imageDepth h k r + u*level (k+3)
def outputDepth (h k r u : Nat) := prefixDepth h k r u + 1 + (k+3)

theorem index_bits (width : q ≤ 2^k) (idx : m ≤ 4*(q+1)) : m ≤ 2^(k+3) := by
  have z := Nat.add_le_add width (Nat.pow_pos (a:=2) (n:=k) (by decide))
  have h := Nat.le_trans idx (Nat.mul_le_mul_left 4 z)
  rw [← Nat.two_mul,← Nat.mul_assoc,Nat.mul_comm (4*2)] at h
  rw [Nat.pow_add]
  exact h

theorem rank_bits (width : q ≤ 2^k) (r) : choices q r ≤ 2^rankBits k r := by
  unfold choices rankBits
  rw [Nat.pow_mul 2]
  exact Nat.pow_le_pow_left width _

theorem Input.matrix (D : Input I h M label bits F) (i) :
    Value I (matrixDepth h k r) (fun x => F x i) :=
  test_matrix D.faith (fun j l => from_bits D.sep (D.read i j l))
    (Nat.le_of_lt Nat.lt_two_pow_self)

variable [DecidableEq R]

theorem Input.cover (D : Input I h M label bits F) (G : FinGroup n) (i) :
    Cover (choices q r) (fun x => F x i) := by
  obtain ⟨g,p⟩ := small_list D.alpha D.faith G.one
  exact ⟨g,fun x => p _ (D.small x i)⟩

theorem Input.image (D : Input I h M label bits F) (G : FinGroup n) (π : Fin n → Fin m) (i) :
    Lookup I (imageDepth h k r) (fun x => π (F x i)) :=
  ((D.matrix i).lookup (D.cover G i) (rank_bits D.width r)).map π

theorem Input.product (D : Input I h M label bits F) (ep : SimpleQuotients.Epi G T π)
    (idx : m ≤ 4*(q+1)) (l : List α) (fit : l.length ≤ 2^u) :
    Value I (prefixDepth h k r u) (fun x => π (product G (F x) l)) :=
  read_product ep (index_bits D.width idx) (fun i => (D.image G π i).value) l fit

theorem prefixes (D : Input I h M label bits F) (ep : SimpleQuotients.Epi G T π)
    (idx : m ≤ 4*(q+1)) (l : List α) (fit : l.length ≤ 2^u) (i : Nat) :
    Lookup I (outputDepth h k r u) (fun x => π (product G (F x) (l.take i))) :=
  (D.product ep idx _ (Nat.le_trans (take_le l i) fit)).lookup (fin_cover _)
    (index_bits D.width idx)

end

end SWP.CosetReader
