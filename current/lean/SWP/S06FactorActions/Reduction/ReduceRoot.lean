import SWP.S06FactorActions.Reduction.ReduceWords

/-! # Equal abelian sums force the next commutator subgroup -/

namespace SWP.Reduce
open SWP.PositiveWalk SWP.Counting
open SWP.Section (NormalIn)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (Epi Image)
open SWP.Schedule (Derived Model Step rounds)
open SWP.OrbitPull (series)
open SWP.Earlier (Orbit Catalogue)
open SWP.AltInvert (Dictionary expand)
variable {a b c d e f h k l m n p q r t v B C L M N : Nat} {G : FinGroup n} {T : FinGroup m}
  {H : Fin n → Prop} {x y z g : Fin n} {π : Fin n → Fin m} {steps : List Step}
  {O : Fin b → Orbit G steps} {A₀ B₀ : Nat → List Model} {i j : Nat} {W : Fin a → Fin n}
  {U : Dictionary 2 a} {P V : PositiveWord a}
open SWP.Abelian (AddGroup MapHom FiniteAction conjSeq maskList sumList recordLen)
variable {I J : List Bool}
open SWP.ExtraCalls (Balanced Variant)
open SWP.WordMerge (count)

theorem subgroup_changes (h : FiniteSubgroup G H) (norm : ∀ y, H y → H (conjugate G g y))
    (hz : H z) (i I) : H (changes G g z i I) := by
  induction I generalizing i with
  | nil => exact h.1
  | cons b I ih =>
    cases b
    · exact ih _
    exact h.2.1 _ _ (Abelian.subgroup_conjPow_mem (x:=g) norm hz i) (ih _)

theorem image_changes {A : Type} {B : Abelian.AddGroup A} (φ : MapHom G H A B)
    (h : FiniteSubgroup G H) (norm : ∀ y, H y → H (conjugate G g y))
    (hz : H z) (i I) :
    φ.map (changes G g z i I) = sumList B (maskList i I) (conjSeq φ g z) := by
  induction I generalizing i with
  | nil => exact φ.map_one
  | cons b I ih =>
    cases b
    · exact ih _
    rw [changes,φ.map_mul _ _ (Abelian.subgroup_conjPow_mem (x:=g) norm hz i)
      (subgroup_changes h norm hz _ _),ih]
    rfl

theorem Pattern.descend [DecidablePred H] (p : Pattern k I J) (d : FiniteAction G k)
    (h : NormalIn G Whole H) (a : H (ExtraCalls.diff G W P V)) :
    Derived G H (ExtraCalls.diff G W (weave P V I) (weave P V J)) := by
  let g := evalPositive G W V
  let z := ExtraCalls.diff G W P V
  have norm := h.stable g trivial
  obtain ⟨m,B,φ,ker⟩ := abelianize h.group
  rw [difference p]
  apply ker _ _ (subgroup_changes h.group norm a _ _) (subgroup_changes h.group norm a _ _)
  rw [image_changes φ h.group norm a,image_changes φ h.group norm a]
  exact p.agree d h.group φ g norm z a

theorem Pattern.advance [DecidablePred H] (p : Pattern k I J) (d : FiniteAction G k)
    (h : NormalIn G Whole H) (a : series G H t (ExtraCalls.diff G W P V)) :
    series G H (t+1) (ExtraCalls.diff G W (weave P V I) (weave P V J)) :=
  p.descend d (series_normal h t) a

/-! ## One iterated pair before every group and assignment -/

def repeatPair (I J : List Bool) (P V : PositiveWord a) : Nat → PositiveWord a × PositiveWord a
  | 0 => (P,V)
  | t+1 =>
    let w := repeatPair I J P V t
    (weave w.1 w.2 I,weave w.1 w.2 J)

theorem Pattern.words (p : Pattern k I J) (ne : P ≠ V) (eq : ExtraCalls.Balanced P V) (t) :
    let w := repeatPair I J P V t
    w.1 ≠ w.2 ∧ ExtraCalls.Balanced w.1 w.2 ∧ w.1.length = (recordLen k)^t*P.length := by
  induction t with
  | zero =>
    refine ⟨ne,eq,?_⟩
    rw [Nat.pow_zero,Nat.one_mul];rfl
  | succ t ih =>
    obtain ⟨d,b,h⟩ := ih
    refine ⟨p.distinct d b.length,p.balance _ _,?_⟩
    change (weave (repeatPair I J P V t).1 (repeatPair I J P V t).2 I).length = _
    rw [width b.length,p.left,h,Nat.pow_succ,Nat.mul_comm ((recordLen k)^t) (recordLen k),
      Nat.mul_assoc]

theorem Pattern.step [DecidablePred H] (p : Pattern k I J) (d : FiniteAction G k)
    (h : NormalIn G Whole H) (a : H (ExtraCalls.diff G W P V)) (t) :
    let w := repeatPair I J P V t
    series G H t (ExtraCalls.diff G W w.1 w.2) := by
  induction t with
  | zero => exact a
  | succ t ih => exact p.advance d h ih

theorem Pattern.agreement [DecidablePred H] (p : Pattern k I J) (d : FiniteAction G k)
    (h : NormalIn G Whole H) (a : H (ExtraCalls.diff G W P V)) (done : Vanishes G H t) :
    let w := repeatPair I J P V t
    evalPositive G W w.1 = evalPositive G W w.2 :=
  (SimpleQuotients.ratio_one _ _ _).mp (done _ (p.step d h a t))

theorem mapped (ep : Epi G T π) (W : Fin a → Fin n) (P) :
    evalPositive T (fun i => π (W i)) P = π (evalPositive G W P) := by
  induction P with
  | nil => exact ep.one.symm
  | cons i p ih => rw [evalPositive,evalPositive,ih,ep.map_mul]

section
open SWP.Support (Action)
open SWP.Transport (pad)
variable {F : Action G r}

/-! ## Fixed points and projection to a transition group -/

theorem pad_active (le : r ≤ k) (f : Fin r → Fin r) (x) :
    pad le f (Fin.castLE le x) = Fin.castLE le (f x) := by
  rw [pad,dite_eq_left (show (Fin.castLE le x).val < r from x.isLt)]
  rfl

def padded (faith : Faithful F Whole) (le : r ≤ k) : FiniteAction G k where
  act g := pad le (F.act g)
  act_one x := by
    by_cases a : x.val < r
    · rw [pad,dite_eq_left a,F.one];rfl
    rw [pad,dite_eq_right a]
  act_mul g h x := by
    by_cases a : x.val < r
    · have e : x = Fin.castLE le (⟨x.val,a⟩ : Fin r) := rfl
      rw [e,pad_active,pad_active,pad_active,F.mul]
    have fixed (i : Fin n) : pad le (F.act i) x = x := by rw [pad,dite_eq_right a]
    rw [fixed,fixed,fixed]
  faithful g all := faith g trivial (fun x =>
    Transport.reflect ((pad_active le (F.act g) x).symm.trans (all _)))

theorem image_diff (ep : Epi G T π) (W : Fin a → Fin n) (P V) :
    ExtraCalls.diff T (fun i => π (W i)) P V = π (ExtraCalls.diff G W P V) := by
  rw [ExtraCalls.diff,ExtraCalls.diff,mapped ep,mapped ep,ep.map_mul,ep.inv]

theorem Pattern.project (p : Pattern k I J) (ep : Epi G T π)
    {F : Action T r} (faith : Faithful F Whole) (degree : r ≤ k)
    [DecidablePred H] (h : NormalIn G Whole H) (a : H (ExtraCalls.diff G W P V))
    (end₀ : Vanishes G H t) :
    let w := repeatPair I J P V t
    π (ExtraCalls.diff G W w.1 w.2) = T.one := by
  let _ : DecidablePred (Image π H) := fun z => existsDec (fun x => H x ∧ π x = z)
  have m : Image π H (ExtraCalls.diff T (fun i => π (W i)) P V) :=
    ⟨_,a,(image_diff ep W P V).symm⟩
  have v := p.agreement (padded faith degree) (projected h ep).1 m (end₀.image h ep)
  dsimp only
  rw [← image_diff ep]
  exact (SimpleQuotients.ratio_one T _ _).mpr v

end

section
open SWP.Support (Action)
open SWP.Transport (pad)
variable {F : Action G r}
open SWP.ExtraCalls (Keys)
open SWP.LastTree (Family Solution)
variable {Z : Keys O q} {family : Fin q → Prop} {req : Fin N → ∀ j, Fin (O j).m}
  {S : Fin 2 → Fin n}

/-! ## A root response supplies the binary seed in the common kernel -/

theorem occurrences (U : Dictionary 2 a) (P : PositiveWord a) (i) :
    count i (expand U P) = WordMerge.weight (fun j => count i (U j)) P := by
  induction P with
  | nil => rfl
  | cons j l ih =>
    rw [expand,WordMerge.weight,← ih]
    exact WordMerge.weight_append _ _ _

theorem expanded (v : Variant U P V) : ExtraCalls.Balanced (expand U P) (expand U V) := by
  intro i
  rw [occurrences,occurrences]
  exact v.1.weight _

def Seed (O : Fin b → Orbit G steps) (S : Fin 2 → Fin n) (L : Nat) :=
  ∃ P V : PositiveWord 2, P ≠ V ∧ ExtraCalls.Balanced P V ∧ P.length ≤ L ∧
    kernel O (ExtraCalls.diff G S P V)

theorem seed (fam : Family Z family) (pr : ∀ x y, Earlier.Prior O x y ∨ ¬Earlier.Prior O x y)
    (all : ∀ i, family (Z.key i)) (unit : Prepare.Identity Z family req)
    (sol : Solution (AltInvert.val G S U) U Z family req V)
    (cost : (expand U V).length ≤ L) : Seed O S L := by
  obtain ⟨j,target⟩ := unit
  obtain ⟨P,v,reply⟩ := sol j
  have b := expanded v
  refine ⟨_,_,v.2,b,Nat.le_trans (Nat.le_of_eq b.length) cost,?_⟩
  rw [ExtraCalls.diff,AltInvert.evaluate,AltInvert.evaluate]
  intro i
  rcases (LastTree.top fam.closed fam.idx fam.cases pr).cases (Z.key i) with h|h
  · exact (reply.selected _ h).trans (target _ h)
  exact reply.rest _ (all _) h

end

section
open SWP.Support (Action)
open SWP.Transport (pad)
variable {F : Action G r}
open SWP.Growth (QuasiBound)
variable {S : Fin 2 → Fin n} {Δ : Nat}

/-! ## A common identity in the group generated by the assignments -/

def Joined (G : FinGroup n) (S : Fin 2 → Fin n) (L : Nat) :=
  ∃ P V : PositiveWord 2, P ≠ V ∧ ExtraCalls.Balanced P V ∧ P.length ≤ L ∧
    evalPositive G S P = evalPositive G S V

theorem Joined.mono (h : Joined G S L) (le : L ≤ M) : Joined G S M := by
  obtain ⟨P,V,d,b,c,e⟩ := h
  exact ⟨P,V,d,b,Nat.le_trans c le,e⟩

theorem simultaneous {O : Fin b → Orbit G (rounds A₀ B₀ (DyadicCalendar.rounds k))}
    (big : 2 ≤ k) (input : Series.ProductInput) (all : Termination.Assignments G k A₀ B₀)
    (cat : Catalogue O) (root : Seed O S L) :
    Joined G S ((recordLen k)^(DyadicCalendar.rounds k)*L) := by
  obtain ⟨I,J,p⟩ := pattern big
  obtain ⟨P,V,ne,bal,len,hit⟩ := root
  have end₀ := soluble input all cat
  obtain ⟨d,b,c⟩ := p.words ne bal (DyadicCalendar.rounds k)
  refine ⟨_,_,d,b,Nat.le_trans (Nat.le_of_eq c) (Nat.mul_le_mul_left _ len),?_⟩
  apply (SimpleQuotients.ratio_one _ _ _).mp
  apply all
  intro m r T π F ep faith degree _
  exact p.project ep faith degree (normal O) hit end₀

/-! ## Integer logarithmic budget for the repeated pattern with free diameter parameter -/

theorem exchange_factors (a b c d : Nat) : a*b*(c*d) = a*c*(b*d) := by
  rw [Nat.mul_assoc a b,← Nat.mul_assoc b c,Nat.mul_comm b c,
    Nat.mul_assoc c b,Nat.mul_assoc a c]

theorem length_factor (big : 2 ≤ k) : recordLen k ≤ k^9 := by
  have a : 4 ≤ k^2 := Nat.pow_le_pow_left big 2
  apply Nat.le_trans (OrbitCollision.recordLen_le_four_pow_seven k)
  exact Nat.le_trans (Nat.mul_le_mul_right (k^7) a)
    (Nat.le_of_eq (Nat.pow_add k 2 7).symm)

theorem overhead (big : 2 ≤ k) (degree : k ≤ 2^r) :
    recordLen k ^ DyadicCalendar.rounds k ≤ QuasiBound 90 r := by
  have a := Nat.le_trans (length_factor big) (Nat.pow_le_pow_left degree 9)
  have b := Nat.le_trans (DyadicCalendar.rounds_bound k)
    (Nat.mul_le_mul_left 10 (DyadicCalendar.ceilLog_le.mpr degree))
  have c := Nat.pow_le_pow_left a (DyadicCalendar.rounds k)
  apply Nat.le_trans c
  apply Nat.le_trans (Nat.pow_le_pow_right (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))) b)
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.mul_assoc r 9,Nat.mul_comm r 9,exchange_factors]
  exact Nat.le_refl _

def bound (C r Δ : Nat) := QuasiBound C r * Δ^C

theorem scaling (big : 2 ≤ k) (degree : k ≤ 2^r) (delta : 0 < Δ)
    (length : L ≤ bound C r Δ) :
    recordLen k ^ DyadicCalendar.rounds k * L ≤ bound (90+C) r Δ := by
  apply Nat.le_trans (Nat.mul_le_mul (overhead big degree) length)
  unfold bound QuasiBound
  rw [← Nat.mul_assoc,← Nat.pow_add,← Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right delta (Nat.le_add_left _ _))

theorem common {O : Fin b → Orbit G (rounds A₀ B₀ (DyadicCalendar.rounds k))}
    (big : 2 ≤ k) (degree : k ≤ 2^r) (delta : 0 < Δ)
    (input : Series.ProductInput) (all : Termination.Assignments G k A₀ B₀)
    (cat : Catalogue O) (root : Seed O S L) (length : L ≤ bound C r Δ) :
    Joined G S (bound (90+C) r Δ) :=
  (simultaneous big input all cat root).mono (scaling big degree delta length)

/-! ## Turning a positive group word into an automaton word -/

def ix : Letter → Fin 2
  | .x => ⟨0,by decide⟩
  | .y => ⟨1,by decide⟩

def letter (i : Fin 2) : Letter := if i = ix .x then .x else .y

theorem ix_letter (i) : ix (letter i) = i := by
  rcases Coord.split i with e|⟨j,e⟩
  · rw [e];rfl
  have eq : j = (⟨0,by decide⟩ : Fin 1) :=
    Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
  rw [e,eq];rfl

theorem letter_ix (a) : letter (ix a) = a := by cases a <;> rfl

def letters : PositiveWord 2 → Word
  | [] => []
  | i::p => letter i :: letters p

def binary (P : PositiveWord 2) := letters (Transport.rev P)

theorem recover (P : PositiveWord 2) : (letters P).map ix = P := by
  induction P with
  | nil => rfl
  | cons i p ih => rw [letters,List.map_cons,ix_letter,ih]

theorem twice (P : PositiveWord a) : Transport.rev (Transport.rev P) = P := by
  induction P with
  | nil => rfl
  | cons i p ih => rw [Transport.rev,Transport.flip,ih];rfl

theorem different {P V : PositiveWord 2} (d : P ≠ V) : binary P ≠ binary V := by
  intro eq
  have e := congrArg (List.map ix) eq
  rw [binary,binary,recover,recover] at e
  have h := congrArg Transport.rev e
  rw [twice,twice] at h
  exact d h

theorem binary_length (P) : (binary P).length = P.length := by
  rw [← Transport.cost P,← recover (Transport.rev P),List.length_map]
  rfl

theorem count_rev (i : Fin a) (P : PositiveWord a) :
    count i (Transport.rev P) = count i P := by
  unfold count
  induction P with
  | nil => rfl
  | cons j p ih =>
    rw [Transport.rev,WordMerge.weight_append,ih,WordMerge.weight,WordMerge.weight,WordMerge.weight]
    exact Nat.add_comm _ _

theorem token (a : Letter) (i) :
    (if letter i == a then 1 else 0 : Nat) = if i = ix a then 1 else 0 := by
  have e : i = ix (letter i) := (ix_letter i).symm
  rw [e,letter_ix]
  cases letter i <;> cases a <;> rfl

theorem counts (a : Letter) (P) : SWP.occurrences a (letters P) = count (ix a) P := by
  unfold count
  induction P with
  | nil => rfl
  | cons i p ih => rw [letters,SWP.occurrences,token,ih,WordMerge.weight,Nat.add_comm]

theorem balance {P V : PositiveWord 2} (b : ExtraCalls.Balanced P V) :
    SWP.Balanced (binary P) (binary V) := by
  intro a
  rw [binary,binary,counts,counts,count_rev,count_rev,b]

end

end SWP.Reduce
