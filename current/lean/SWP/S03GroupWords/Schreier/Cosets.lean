import SWP.S03GroupWords.Schreier.Generators
import SWP.S03GroupWords.Walk.CoreCut

/-! # Coset representatives and finite diameter bounds -/

namespace SWP.CosetWords

open SWP.PositiveWalk SWP

section

variable {n a : Nat}

def Same (G : FinGroup n) (H : Fin n → Prop) (x y : Fin n) :=
  H (G.mul x (G.inv y))

instance (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H] (x y : Fin n) :
    Decidable (Same G H x y) := inferInstanceAs (Decidable (H (G.mul x (G.inv y))))

theorem same_refl (G : FinGroup n) {H : Fin n → Prop} (hH : FiniteSubgroup G H)
    (x : Fin n) : Same G H x x := by
  unfold Same
  rw [G.mul_inv]
  exact hH.1

theorem same_symm {G : FinGroup n} {H : Fin n → Prop} (hH : FiniteSubgroup G H)
    {x y : Fin n} (h : Same G H x y) : Same G H y x := by
  have e := hH.2.2 _ h
  rw [inv_mul_rev, inv_inv] at e
  exact e

theorem same_trans {G : FinGroup n} {H : Fin n → Prop} (hH : FiniteSubgroup G H)
    {x y z : Fin n} (h : Same G H x y) (k : Same G H y z) : Same G H x z := by
  have e := hH.2.1 _ _ h k
  rw [← G.mul_assoc _ y, G.mul_assoc x, G.inv_mul, G.mul_one] at e
  exact e

private def firstIn (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H] (x : Fin n) :
    List (Fin n) → Fin n
  | [] => G.one
  | y :: ys => if Same G H x y then y else firstIn G H x ys

private theorem firstIn_same (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H]
    (x : Fin n) (ys : List (Fin n)) (h : ∃ y ∈ ys, Same G H x y) :
    Same G H x (firstIn G H x ys) := by
  induction ys with
  | nil => obtain ⟨_,h,_⟩ := h; cases h
  | cons y ys ih =>
    change Same G H x (if Same G H x y then y else firstIn G H x ys)
    by_cases hn : Same G H x y
    · rw [ite_eq_left hn]
      exact hn
    · rw [ite_eq_right hn]
      apply ih
      obtain ⟨z,hz,e⟩ := h
      cases hz with
      | head => exact (hn e).elim
      | tail _ mem => exact ⟨z,mem,e⟩

def label (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H] (x : Fin n) :=
  firstIn G H x (Catalog.points n)

theorem label_same (G : FinGroup n) {H : Fin n → Prop} [DecidablePred H]
    (hH : FiniteSubgroup G H) (x : Fin n) : Same G H x (label G H x) :=
  firstIn_same G H x _ ⟨x, Catalog.point x, same_refl G hH x⟩

theorem label_cosets (G : FinGroup n) {H : Fin n → Prop} [DecidablePred H]
    (hH : FiniteSubgroup G H) : RightCosets G H (label G H) := by
  intro x y
  constructor
  · intro h
    have e := label_same G hH x
    rw [h] at e
    exact same_trans hH e (same_symm hH (label_same G hH y))
  · intro h
    suffices ∀ ys, firstIn G H x ys = firstIn G H y ys from this _
    intro ys
    induction ys with
    | nil => rfl
    | cons z ys ih =>
      change (if Same G H x z then z else firstIn G H x ys) =
        (if Same G H y z then z else firstIn G H y ys)
      by_cases hx : Same G H x z
      · rw [ite_eq_left hx, ite_eq_left (same_trans hH (same_symm hH h) hx)]
      · have hy : ¬ Same G H y z := fun e => hx (same_trans hH h e)
        rw [ite_eq_right hx, ite_eq_right hy, ih]

/-- On U/H a representative word is tested by comparing right cosets.
Use the trivial subgroup for H to recover the ordinary signed distance. -/
def Covers (G : FinGroup n) (U H : Fin n → Prop) (S : Fin a → Fin n) (d : Nat) : Prop :=
  ∀ g, U g → ∃ w : SignedWord a, w.length ≤ d ∧ Same G H g (evalWord G S w)

def GeneratesSection (G : FinGroup n) (U H : Fin n → Prop) (S : Fin a → Fin n) : Prop :=
  (∀ i, U (S i)) ∧ ∀ g, U g → ∃ w : SignedWord a, Same G H g (evalWord G S w)

theorem covers_mono {G : FinGroup n} {U H : Fin n → Prop} {S : Fin a → Fin n}
    {d e : Nat} (h : Covers G U H S d) (le : d ≤ e) : Covers G U H S e := by
  intro g hg
  obtain ⟨w,hw,he⟩ := h g hg
  exact ⟨w,Nat.le_trans hw le,he⟩

theorem covers_order (G : FinGroup n) (U H : Fin n → Prop) [DecidablePred H]
    (hH : FiniteSubgroup G H) (S : Fin a → Fin n) (hg : GeneratesSection G U H S) :
    Covers G U H S n := by
  intro g hu
  obtain ⟨w,hw⟩ := hg.2 g hu
  have hc := label_cosets G hH
  obtain ⟨v,hv,_,hlen⟩ := simple_path G S hc w
  exact ⟨v,Nat.le_trans hlen (Nat.sub_le _ _),(hc _ _).mp (((hc _ _).mpr hw).trans hv.symm)⟩

def Whole {n : Nat} (_ : Fin n) : Prop := True

def UnitSub (G : FinGroup n) (g : Fin n) : Prop := g = G.one

instance (x : Fin n) : Decidable (Whole x) := isTrue trivial

instance (G : FinGroup n) (x : Fin n) : Decidable (UnitSub G x) :=
  inferInstanceAs (Decidable (x = G.one))

theorem whole_subgroup (G : FinGroup n) : FiniteSubgroup G Whole :=
  ⟨trivial,fun _ _ _ _ => trivial,fun _ _ => trivial⟩

theorem unit_subgroup (G : FinGroup n) : FiniteSubgroup G (UnitSub G) := by
  refine ⟨rfl,?_,?_⟩
  · intro x y hx hy
    unfold UnitSub at *
    rw [hx,hy,G.one_mul]
  · intro x hx
    unfold UnitSub at *
    rw [hx,inv_one]

theorem same_unit (G : FinGroup n) (x y : Fin n) : Same G (UnitSub G) x y ↔ x = y := by
  constructor
  · intro h
    change G.mul x (G.inv y) = G.one at h
    have e := congrArg (fun t => G.mul t y) h
    change G.mul (G.mul x (G.inv y)) y = G.mul G.one y at e
    rwa [G.mul_assoc,G.inv_mul,G.mul_one,G.one_mul] at e
  · intro h
    subst y
    exact G.mul_inv x

theorem covers_whole (G : FinGroup n) (S : Fin a → Fin n) (d : Nat) :
    Covers G Whole (UnitSub G) S d ↔ SignedDiameterLe G S d := by
  constructor
  · intro h g
    obtain ⟨w,hw,e⟩ := h g trivial
    exact ⟨w,hw,((same_unit G _ _).mp e).symm⟩
  · intro h g _
    obtain ⟨w,hw,e⟩ := h g
    exact ⟨w,hw,(same_unit G _ _).mpr e.symm⟩

end

section

variable {n a : Nat}

def anyIn {X : Type} (P : X → Prop) (p : ∀ x, Decidable (P x)) :
    (xs : List X) → Decidable (∃ x ∈ xs, P x)
  | [] => isFalse fun ⟨_,h,_⟩ => nomatch h
  | x :: xs =>
    match p x with
    | isTrue h => isTrue ⟨x,List.Mem.head _,h⟩
    | isFalse h =>
      match anyIn P p xs with
      | isTrue hs => isTrue (by obtain ⟨y,hy,k⟩ := hs; exact ⟨y,List.Mem.tail _ hy,k⟩)
      | isFalse hs => isFalse (by
          rintro ⟨y,hy,k⟩
          cases hy with
          | head => exact h k
          | tail _ ht => exact hs ⟨y,ht,k⟩)

def allIn {X : Type} (P : X → Prop) (p : ∀ x, Decidable (P x)) :
    (xs : List X) → Decidable (∀ x ∈ xs, P x)
  | [] => isTrue fun _ h => nomatch h
  | x :: xs =>
    match p x with
    | isFalse h => isFalse fun k => h (k x (List.Mem.head _))
    | isTrue h =>
      match allIn P p xs with
      | isFalse hs => isFalse fun k => hs (fun y hy => k y (List.Mem.tail _ hy))
      | isTrue hs => isTrue (by
          intro y hy
          cases hy with
          | head => exact h
          | tail _ ht => exact hs y ht)

def allFin (P : Fin n → Prop) (p : ∀ x, Decidable (P x)) : Decidable (∀ x, P x) :=
  match allIn P p (Catalog.points n) with
  | isTrue h => isTrue fun x => h x (Catalog.point x)
  | isFalse h => isFalse fun k => h (fun x _ => k x)

def anyFin (P : Fin n → Prop) (p : ∀ x, Decidable (P x)) : Decidable (∃ x, P x) :=
  match anyIn P p (Catalog.points n) with
  | isTrue h => isTrue (by obtain ⟨x,_,hx⟩ := h; exact ⟨x,hx⟩)
  | isFalse h => isFalse fun ⟨x,hx⟩ => h ⟨x,Catalog.point x,hx⟩

private def candidates (a : Nat) : Nat → List (SignedWord a)
  | 0 => [[]]
  | d+1 => [] :: Sampling.expand (letters a) fun l =>
      Sampling.expand (candidates a d) (fun u => [l :: u])

private theorem candidate_mem (w : SignedWord a) (d : Nat) (hw : w.length ≤ d) :
    w ∈ candidates a d := by
  induction d generalizing w with
  | zero =>
    cases w with
    | nil => exact List.Mem.head _
    | cons l w => exact (Nat.not_succ_le_zero _ hw).elim
  | succ d ih =>
    rw [candidates]
    cases w with
    | nil => exact List.Mem.head _
    | cons l w =>
      exact List.Mem.tail _ (Sampling.mem_expand_intro (letter_mem l)
        (Sampling.mem_expand_intro (ih w (Nat.le_of_succ_le_succ hw)) (List.Mem.head [])))

def coversDecision (G : FinGroup n) (U H : Fin n → Prop)
    [DecidablePred U] [DecidablePred H] (S : Fin a → Fin n) (d : Nat) :
    Decidable (Covers G U H S d) := by
  apply allFin
  intro g
  let P := fun w : SignedWord a => w.length ≤ d ∧ Same G H g (evalWord G S w)
  letI : Decidable (∃ w, P w) :=
    match anyIn P (fun _ => inferInstance) (candidates a d) with
    | isTrue h => isTrue (by obtain ⟨w,_,e⟩ := h; exact ⟨w,e⟩)
    | isFalse h => isFalse fun ⟨w,e⟩ => h ⟨w,candidate_mem w d e.1,e⟩
  exact inferInstanceAs (Decidable (U g → ∃ w, P w))

/-- Stop at the first hit. For a generating list a hit exists by time n. -/
private def first (P : Nat → Prop) (p : ∀ i, Decidable (P i)) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let j := first P p k
    if @decide (P j) (p j) then j else k+1

private theorem first_spec (P : Nat → Prop) (p : ∀ i, Decidable (P i)) (k : Nat) :
    first P p k ≤ k ∧ ∀ d, d ≤ k → P d → P (first P p k) ∧ first P p k ≤ d := by
  induction k with
  | zero =>
    refine ⟨Nat.le_refl _,?_⟩
    intro d hd h
    rw [Nat.eq_zero_of_le_zero hd] at h
    exact ⟨h,Nat.zero_le _⟩
  | succ k ih =>
    let j := first P p k
    let t := @decide (P j) (p j)
    have e : first P p (k+1) = if t then j else k+1 := rfl
    rw [e]
    by_cases ht : t = true
    · rw [ite_eq_left ht]
      have hj := @of_decide_eq_true _ (p j) ht
      have le : j ≤ k+1 := Nat.le_succ_of_le ih.1
      refine ⟨le,?_⟩
      intro d hd h
      rcases Nat.eq_or_lt_of_le hd with he | lt
      · subst d; exact ⟨hj,le⟩
      · exact ih.2 d (Nat.le_of_lt_succ lt) h
    · rw [ite_eq_right ht]
      have hn : ¬ P j := fun h => ht (@decide_eq_true _ (p j) h)
      refine ⟨Nat.le_refl _,?_⟩
      intro d hd h
      rcases Nat.eq_or_lt_of_le hd with he | lt
      · subst d; exact ⟨h,Nat.le_refl _⟩
      · exact (hn (ih.2 d (Nat.le_of_lt_succ lt) h).1).elim

variable (G : FinGroup n) (U H : Fin n → Prop) [DecidablePred U] [DecidablePred H]

def radius (S : Fin a → Fin n) := first (Covers G U H S) (coversDecision G U H S) n

theorem radius_spec (hH : FiniteSubgroup G H) (S : Fin a → Fin n)
    (hg : GeneratesSection G U H S) :
    Covers G U H S (radius G U H S) ∧ ∀ d, Covers G U H S d → radius G U H S ≤ d := by
  have h := first_spec (Covers G U H S) (coversDecision G U H S) n
  refine ⟨(h.2 n (Nat.le_refl _) (covers_order G U H hH S hg)).1,?_⟩
  intro d hd
  cases Nat.le_total d n with
  | inl le => exact (h.2 d le hd).2
  | inr le => exact Nat.le_trans h.1 le

def generationDecision (hH : FiniteSubgroup G H) (S : Fin a → Fin n) :
    Decidable (GeneratesSection G U H S) := by
  letI : Decidable (∀ i, U (S i)) := allFin (fun i => U (S i)) (fun _ => inferInstance)
  letI := coversDecision G U H S n
  by_cases h : (∀ i, U (S i)) ∧ Covers G U H S n
  · apply isTrue
    refine ⟨h.1,?_⟩
    intro x hx
    obtain ⟨w,_,e⟩ := h.2 x hx
    exact ⟨w,e⟩
  · exact isFalse fun g => h ⟨g.1,covers_order G U H hH S g⟩

end

section

variable {n a m : Nat}

theorem simulate (G : FinGroup n) (S : Fin a → Fin n) (T : Fin m → Fin n)
    (matchLetter : ∀ i, S i = G.one ∨ ∃ j, T j = S i) (w : SignedWord a) :
    ∃ v : SignedWord m, v.length ≤ w.length ∧ evalWord G T v = evalWord G S w := by
  induction w with
  | nil => exact ⟨[],Nat.le_refl _,rfl⟩
  | cons l w ih =>
    obtain ⟨v,hv,e⟩ := ih
    obtain ⟨i,b⟩ := l
    rcases matchLetter i with h | ⟨j,h⟩
    · refine ⟨v,Nat.le_succ_of_le hv,?_⟩
      have id : evalLetter G S (i,b) = G.one := by
        cases b with
        | false => change G.inv (S i) = G.one; rw [h,inv_one]
        | true => exact h
      rw [evalWord_cons,id,G.one_mul,e]
    · refine ⟨(j,b) :: v,Nat.succ_le_succ hv,?_⟩
      have he : evalLetter G T (j,b) = evalLetter G S (i,b) := by
        cases b with
        | false => exact congrArg G.inv h
        | true => exact h
      rw [evalWord_cons,evalWord_cons,he,e]

private def dense (G : FinGroup n) (S : Fin a → Fin n) (x : Fin n) : Fin n :=
  letI := anyFin (fun i => S i = x) (fun _ => inferInstance)
  if ∃ i, S i = x then x else G.one

/-- Covers for the compressed list transfer back with no length loss. -/
theorem compress (G : FinGroup n) {U H : Fin n → Prop}
    (hU : FiniteSubgroup G U) (S : Fin a → Fin n) (hg : GeneratesSection G U H S) :
    ∃ T ∈ Catalog.vectors (Catalog.points n) n, GeneratesSection G U H T ∧
      ∀ d, Covers G U H T d → Covers G U H S d := by
  obtain ⟨T,ht,ef⟩ := Catalog.vector Catalog.point (dense G S)
  have fromT : ∀ x, T x = G.one ∨ ∃ i, S i = T x := by
    intro x
    let _ := anyFin (fun i => S i = x) (fun _ => inferInstance)
    rw [ef]
    change (if ∃ i, S i = x then x else G.one) = G.one ∨
      ∃ i, S i = (if ∃ j, S j = x then x else G.one)
    by_cases hx : ∃ i, S i = x
    · rw [ite_eq_left hx]; exact Or.inr hx
    · rw [ite_eq_right hx]; exact Or.inl rfl
  have toT : ∀ i, S i = G.one ∨ ∃ x, T x = S i := by
    intro i
    refine Or.inr ⟨S i, (ef _).trans ?_⟩
    unfold dense
    exact ite_eq_left (show ∃ j, S j = S i from ⟨i,rfl⟩)
  refine ⟨T,ht,⟨?_,?_⟩,?_⟩
  · intro x
    rcases fromT x with e | ⟨i,e⟩
    · rw [e]; exact hU.1
    · rw [← e]; exact hg.1 i
  · intro g hu
    obtain ⟨w,hw⟩ := hg.2 g hu
    obtain ⟨v,_,ev⟩ := simulate G S T toT w
    exact ⟨v,by rwa [ev]⟩
  · intro d hd g hu
    obtain ⟨w,hw,e⟩ := hd g hu
    obtain ⟨v,hv,ev⟩ := simulate G T S fromT w
    exact ⟨v,Nat.le_trans hv hw,by rwa [ev]⟩

variable (G : FinGroup n) (U H : Fin n → Prop) [DecidablePred U] [DecidablePred H]

private def fallback (x : Fin n) : Fin n := if U x then x else G.one

omit [DecidablePred H] in
private theorem fallback_gen (hU : FiniteSubgroup G U) (hH : FiniteSubgroup G H) :
    GeneratesSection G U H (fallback G U) := by
  constructor
  · intro i
    unfold fallback
    by_cases hi : U i
    · rwa [ite_eq_left hi]
    · rw [ite_eq_right hi]; exact hU.1
  · intro g hu
    refine ⟨[(g,true)],?_⟩
    rw [eval_single]
    change Same G H g (if U g then g else G.one)
    rw [ite_eq_left hu]
    exact same_refl G hH g

variable (hH : FiniteSubgroup G H)

private def winner : List (Fin n → Fin n) → (Fin n → Fin n)
  | [] => fallback G U
  | S :: xs =>
    let T := winner xs
    letI := generationDecision G U H hH S
    if GeneratesSection G U H S ∧ radius G U H T ≤ radius G U H S then S else T

private theorem winner_spec (hU : FiniteSubgroup G U) (xs : List (Fin n → Fin n)) :
    GeneratesSection G U H (winner G U H hH xs) ∧
      ∀ S ∈ xs, GeneratesSection G U H S →
        radius G U H S ≤ radius G U H (winner G U H hH xs) := by
  induction xs with
  | nil => exact ⟨fallback_gen G U H hU hH,fun _ h => nomatch h⟩
  | cons S xs ih =>
    let T := winner G U H hH xs
    let _ := generationDecision G U H hH S
    let P := GeneratesSection G U H S ∧ radius G U H T ≤ radius G U H S
    have e : winner G U H hH (S :: xs) = (if P then S else T) := rfl
    rw [e]
    by_cases hp : P
    · rw [ite_eq_left hp]
      refine ⟨hp.1,?_⟩
      intro R hr hg
      cases hr with
      | head => exact Nat.le_refl _
      | tail _ ht => exact Nat.le_trans (ih.2 R ht hg) hp.2
    · rw [ite_eq_right hp]
      refine ⟨ih.1,?_⟩
      intro R hr hg
      cases hr with
      | head => exact Nat.le_of_not_ge (fun h => hp ⟨hg,h⟩)
      | tail _ ht => exact ih.2 R ht hg

def diameter : Nat :=
  radius G U H (winner G U H hH (Catalog.vectors (Catalog.points n) n))

theorem diameter_attained (hU : FiniteSubgroup G U) :
    ∃ S : Fin n → Fin n, GeneratesSection G U H S ∧
      radius G U H S = diameter G U H hH :=
  ⟨_, (winner_spec G U H hH hU (Catalog.vectors (Catalog.points n) n)).1, rfl⟩

theorem diameter_covers (hU : FiniteSubgroup G U) (S : Fin a → Fin n)
    (hg : GeneratesSection G U H S) : Covers G U H S (diameter G U H hH) := by
  obtain ⟨T,ht,hgen,hcover⟩ := compress G hU S hg
  apply hcover
  exact covers_mono (radius_spec G U H hH T hgen).1
    ((winner_spec G U H hH hU _).2 T ht hgen)

theorem diameter_le (hU : FiniteSubgroup G U) {d : Nat}
    (bound : ∀ {k : Nat} (S : Fin k → Fin n), GeneratesSection G U H S → Covers G U H S d) :
    diameter G U H hH ≤ d := by
  obtain ⟨S,hg,e⟩ := diameter_attained G U H hH hU
  rw [← e]
  exact (radius_spec G U H hH S hg).2 d (bound S hg)

end

end SWP.CosetWords
