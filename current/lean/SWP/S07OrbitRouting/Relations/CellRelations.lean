import SWP.S03GroupWords.Walk.PositiveWalk

/-! # Validity of the cell relations (7.13 core)

`orbit-tags.tex`, Lemma 7.13 (`lem:orbit-cell-valid`, "Validity of the
relations", lines 514–526): every cell relator belongs to the simple step
`U_{i+1}`, i.e. evaluates to the identity under every eligible projection.

This module formalizes the finite evaluation calculus behind the proof.
For a fixed model group `T : FinGroup m` and a fixed eligible projection
signature `sig`, a generator name is either a listed generator `y k` or a
cell name `E_c(a)` (`Sym.e c a`), which evaluates to `a` if `sig` lies in
the cell `c` and to `T.one` otherwise.  Signed symbol words evaluate
recursively in `T`.

The five relator families of `def:orbit-relations` are then verified:

* `presentation_relator_eval`: words in `E_c(a)` that are relators of `T`
  evaluate to `1`;
* `commutation_relator_eval`: commutators of generators on disjoint cells
  evaluate to `1`;
* `partition_decomposition_eval`: the whole-model generator `E_top(a)`
  evaluates as the product over the cells of a partition;
* `position_decomposition_eval`: `E_c(a)` evaluates as the product over
  the position refinements `c(y,t,u)`;
* `reconstruction_eval`: each generator `y` evaluates as the product over
  positions, cells and position values `E_{c(y,t,u)}(u)`.

All data about partitions, refinements and canonical position values are
explicit hypotheses, exactly as supplied by the surrounding tag/covering
development; no quotient or ambient group `U_i` is constructed here.
-/

namespace SWP.CellRelations

open SWP.PositiveWalk

variable {m : Nat}

/-! ## Finite products -/

/-- Ordered product of a list under a function into `T`. -/
def prodList {α : Type} (T : FinGroup m) (f : α → Fin m) : List α → Fin m
  | [] => T.one
  | x :: xs => T.mul (f x) (prodList T f xs)

theorem prodList_cons {α : Type} (T : FinGroup m) (f : α → Fin m)
    (x : α) (xs : List α) :
    prodList T f (x :: xs) = T.mul (f x) (prodList T f xs) := rfl

theorem prodList_congr {α : Type} (T : FinGroup m) {f g : α → Fin m} :
    ∀ xs : List α, (∀ x, x ∈ xs → f x = g x) →
      prodList T f xs = prodList T g xs
  | [], _ => rfl
  | x :: xs, h => by
      rw [prodList_cons, prodList_cons, h x (List.Mem.head xs),
        prodList_congr T xs (fun y hy => h y (List.Mem.tail x hy))]

theorem prodList_one {α : Type} (T : FinGroup m) (f : α → Fin m) :
    ∀ xs : List α, (∀ x, x ∈ xs → f x = T.one) →
      prodList T f xs = T.one
  | [], _ => rfl
  | x :: xs, h => by
      rw [prodList_cons, h x (List.Mem.head xs),
        prodList_one T f xs (fun y hy => h y (List.Mem.tail x hy)),
        T.one_mul]

set_option genInjectivity false in
/-- A clean duplicate-free predicate (local to avoid standard list lemmas
with forbidden dependencies). -/
inductive NoDupClean {α : Type} : List α → Prop
  | nil : NoDupClean []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDupClean xs →
      NoDupClean (x :: xs)

theorem mem_of_mem_cons_ne {α : Type} {x y : α} {xs : List α}
    (h : y ∈ x :: xs) (hne : y ≠ x) : y ∈ xs := by
  cases h with
  | head => exact False.elim (hne rfl)
  | tail _ ht => exact ht

/-- A product where exactly one listed argument is `a` and all others are
`1` equals `a`. -/
theorem prodList_select_unique {α : Type} [DecidableEq α]
    (T : FinGroup m) (f : α → Fin m)
    (xs : List α) (x0 : α) (a : Fin m) (hnd : NoDupClean xs)
    (hmem : x0 ∈ xs) (hval : f x0 = a)
    (hother : ∀ x, x ∈ xs → x ≠ x0 → f x = T.one) :
    prodList T f xs = a := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
      cases hnd with
      | cons hnot htail =>
          by_cases hx : x = x0
          · subst hx
            rw [prodList_cons, hval]
            have hone : prodList T f xs = T.one := by
              apply prodList_one T f xs
              intro y hy
              exact hother y (List.Mem.tail x hy)
                (fun e => hnot (Eq.subst (motive := fun z => z ∈ xs) e hy))
            rw [hone, T.mul_one]
          · rw [prodList_cons, hother x (List.Mem.head xs) hx, T.one_mul]
            exact ih htail (mem_of_mem_cons_ne hmem (fun e => hx e.symm))
              (fun y hy hne => hother y (List.Mem.tail x hy) hne)

/-! ## Signed symbol words -/

set_option genInjectivity false in
/-- Generator names: listed generators `Y_i` and cell generator names
`E_c(a)`. -/
inductive Sym (Cell : Type) (m : Nat) (yCount : Nat) where
  | y (k : Fin yCount)
  | e (c : Cell) (a : Fin m)

/-- Evaluation of a symbol under a signature `sig`: a listed generator
maps to its value `yv k`; a cell name maps to `a` inside its cell and to
`1` elsewhere. -/
def evSym (T : FinGroup m) {Sig Cell : Type} (mem : Sig → Cell → Bool)
    {yCount : Nat} (yv : Fin yCount → Fin m) (sig : Sig) :
    Sym Cell m yCount → Fin m
  | Sym.y k => yv k
  | Sym.e c a => if mem sig c then a else T.one

theorem evSym_e (T : FinGroup m) {Sig Cell : Type} (mem : Sig → Cell → Bool)
    {yCount : Nat} (yv : Fin yCount → Fin m) (sig : Sig) (c : Cell) (a : Fin m) :
    evSym T mem yv sig (Sym.e c a) =
      if mem sig c then a else T.one := by
  unfold evSym
  rfl

def evLetter (T : FinGroup m) {Sig Cell : Type} (mem : Sig → Cell → Bool)
    {yCount : Nat} (yv : Fin yCount → Fin m) (sig : Sig)
    (l : Sym Cell m yCount × Bool) : Fin m :=
  match l.2 with
  | true => evSym T mem yv sig l.1
  | false => T.inv (evSym T mem yv sig l.1)

def evWord (T : FinGroup m) {Sig Cell : Type} (mem : Sig → Cell → Bool)
    {yCount : Nat} (yv : Fin yCount → Fin m) (sig : Sig) :
    List (Sym Cell m yCount × Bool) → Fin m
  | [] => T.one
  | l :: w => T.mul (evLetter T mem yv sig l) (evWord T mem yv sig w)

theorem evWord_single_true (T : FinGroup m) {Sig Cell : Type}
    (mem : Sig → Cell → Bool) {yCount : Nat}
    (yv : Fin yCount → Fin m) (sig : Sig) (s : Sym Cell m yCount) :
    evWord T mem yv sig [(s, true)] = evSym T mem yv sig s := by
  change T.mul (evSym T mem yv sig s) T.one = evSym T mem yv sig s
  exact T.mul_one _

/-- A list of cell names `E_c(a)` for a word `w` of model elements. -/
def cellWord (Cell : Type) (m : Nat) (yCount : Nat) (c : Cell) :
    List (Fin m) → List (Sym Cell m yCount × Bool)
  | [] => []
  | a :: w => (Sym.e c a, true) :: cellWord Cell m yCount c w

theorem evWord_cellWord_true (T : FinGroup m) {Sig Cell : Type}
    (mem : Sig → Cell → Bool) {yCount : Nat}
    (yv : Fin yCount → Fin m) (c : Cell) (sig : Sig)
    (hc : mem sig c = true) (w : List (Fin m)) :
    evWord T mem yv sig (cellWord Cell m yCount c w) =
      prodList T (fun a : Fin m => a) w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
      have hstep : evSym T mem yv sig (Sym.e c a) = a := by
        rw [evSym_e, ite_eq_left hc]
      change T.mul (evSym T mem yv sig (Sym.e c a))
          (evWord T mem yv sig (cellWord Cell m yCount c as)) =
        T.mul a (prodList T (fun a : Fin m => a) as)
      rw [hstep, ih]

theorem evWord_cellWord_false (T : FinGroup m) {Sig Cell : Type}
    (mem : Sig → Cell → Bool) {yCount : Nat}
    (yv : Fin yCount → Fin m) (c : Cell) (sig : Sig)
    (hc : ¬ mem sig c = true) (w : List (Fin m)) :
    evWord T mem yv sig (cellWord Cell m yCount c w) =
      prodList T (fun _ : Fin m => T.one) w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
      have hstep : evSym T mem yv sig (Sym.e c a) = T.one := by
        rw [evSym_e, ite_eq_right hc]
      change T.mul (evSym T mem yv sig (Sym.e c a))
          (evWord T mem yv sig (cellWord Cell m yCount c as)) =
        T.mul T.one (prodList T (fun _ : Fin m => T.one) as)
      rw [hstep, ih]

/-! ## Presentation relators -/

theorem presentation_relator_eval (T : FinGroup m) {Sig Cell : Type}
    (mem : Sig → Cell → Bool) {yCount : Nat}
    (yv : Fin yCount → Fin m) (c : Cell) (sig : Sig)
    (w : List (Fin m)) (hrel : prodList T (fun a : Fin m => a) w = T.one) :
    evWord T mem yv sig (cellWord Cell m yCount c w) = T.one := by
  by_cases hc : mem sig c = true
  · rw [evWord_cellWord_true T mem yv c sig hc w, hrel]
  · rw [evWord_cellWord_false T mem yv c sig hc w,
      prodList_one T (fun _ : Fin m => T.one) w (fun _ _ => rfl)]

/-! ## Commutation relators -/

def commWord (Cell : Type) (m : Nat) (yCount : Nat)
    (c : Cell) (a : Fin m) (d : Cell) (b : Fin m) :
    List (Sym Cell m yCount × Bool) :=
  [(Sym.e c a, true), (Sym.e d b, true), (Sym.e c a, false),
    (Sym.e d b, false)]

theorem comm_eval_norm (T : FinGroup m) {Sig Cell : Type}
    (mem : Sig → Cell → Bool) {yCount : Nat}
    (yv : Fin yCount → Fin m) (sig : Sig) (c d : Cell) (a b : Fin m)
    (x y : Fin m)
    (hx : evSym T mem yv sig (Sym.e c a) = x)
    (hy : evSym T mem yv sig (Sym.e d b) = y) :
    evWord T mem yv sig (commWord Cell m yCount c a d b) =
      T.mul x (T.mul y (T.mul (T.inv x) (T.mul (T.inv y) T.one))) := by
  unfold commWord
  change T.mul (evSym T mem yv sig (Sym.e c a))
    (T.mul (evSym T mem yv sig (Sym.e d b))
      (T.mul (T.inv (evSym T mem yv sig (Sym.e c a)))
        (T.mul (T.inv (evSym T mem yv sig (Sym.e d b))) T.one))) = _
  rw [hx, hy]

theorem comm_norm_one_left (T : FinGroup m) (y : Fin m) :
    T.mul T.one (T.mul y (T.mul (T.inv T.one)
      (T.mul (T.inv y) T.one))) = T.one := by
  rw [inv_one T, T.mul_one (T.inv y), T.one_mul (T.inv y),
    T.one_mul (T.mul y (T.inv y))]
  exact T.mul_inv y

theorem comm_norm_one_right (T : FinGroup m) (x : Fin m) :
    T.mul x (T.mul T.one (T.mul (T.inv x)
      (T.mul (T.inv T.one) T.one))) = T.one := by
  rw [inv_one T, T.one_mul T.one, T.mul_one (T.inv x), T.one_mul]
  exact T.mul_inv x

theorem commutation_relator_eval (T : FinGroup m) {Sig Cell : Type}
    (mem : Sig → Cell → Bool) {yCount : Nat} (yv : Fin yCount → Fin m)
    (c d : Cell) (hdisj : ∀ sig : Sig,
      ¬ (mem sig c = true ∧ mem sig d = true))
    (a b : Fin m) (sig : Sig) :
    evWord T mem yv sig (commWord Cell m yCount c a d b) = T.one := by
  by_cases hc : mem sig c = true
  · have hd : ¬ mem sig d = true := fun hd => hdisj sig ⟨hc, hd⟩
    have hx : evSym T mem yv sig (Sym.e c a) = a := by
      rw [evSym_e, ite_eq_left hc]
    have hy : evSym T mem yv sig (Sym.e d b) = T.one := by
      rw [evSym_e, ite_eq_right hd]
    rw [comm_eval_norm T mem yv sig c d a b a T.one hx hy]
    exact comm_norm_one_right T a
  · by_cases hd : mem sig d = true
    · have hx : evSym T mem yv sig (Sym.e c a) = T.one := by
        rw [evSym_e, ite_eq_right hc]
      have hy : evSym T mem yv sig (Sym.e d b) = b := by
        rw [evSym_e, ite_eq_left hd]
      rw [comm_eval_norm T mem yv sig c d a b T.one b hx hy]
      exact comm_norm_one_left T b
    · have hx : evSym T mem yv sig (Sym.e c a) = T.one := by
        rw [evSym_e, ite_eq_right hc]
      have hy : evSym T mem yv sig (Sym.e d b) = T.one := by
        rw [evSym_e, ite_eq_right hd]
      rw [comm_eval_norm T mem yv sig c d a b T.one T.one hx hy]
      exact comm_norm_one_right T T.one

/-! ## Partition decomposition -/

/-- For a partition `P` and a fixed signature `sig`, exactly one cell of
`P` contains `sig` (`partOf sig`). -/
theorem partition_decomposition_eval (T : FinGroup m)
    {Sig Cell : Type} [DecidableEq Cell]
    (mem : Sig → Cell → Bool) {yCount : Nat} (yv : Fin yCount → Fin m)
    (top : Cell) (hTop : ∀ sig : Sig, mem sig top = true)
    (P : List Cell) (hPnd : NoDupClean P) (partOf : Sig → Cell)
    (hpartMem : ∀ sig : Sig, partOf sig ∈ P)
    (hpartIff : ∀ sig : Sig, ∀ c : Cell, c ∈ P →
      (mem sig c = true ↔ c = partOf sig))
    (a : Fin m) (sig : Sig) :
    evWord T mem yv sig [(Sym.e top a, true)] =
      prodList T
        (fun c => evWord T mem yv sig [(Sym.e c a, true)]) P := by
  rw [prodList_congr T P
    (g := fun c => evSym T mem yv sig (Sym.e c a))
    (fun c _ => evWord_single_true T mem yv sig (Sym.e c a))]
  have htop : evSym T mem yv sig (Sym.e top a) = a := by
    rw [evSym_e, ite_eq_left (hTop sig)]
  rw [evWord_single_true, htop]
  let f : Cell → Fin m := fun c =>
    if mem sig c then a else T.one
  have hcongr : prodList T
      (fun c => evSym T mem yv sig (Sym.e c a)) P =
      prodList T f P := by
    apply prodList_congr
    intro c _
    rw [evSym_e]
  rw [hcongr]
  symm
  apply prodList_select_unique T f P (partOf sig) a hPnd (hpartMem sig)
  · unfold f
    have hmemtrue : mem sig (partOf sig) = true :=
      (hpartIff sig (partOf sig) (hpartMem sig)).mpr rfl
    rw [ite_eq_left hmemtrue]
  · intro c hc hne
    unfold f
    have hnot : ¬ mem sig c = true := by
      intro htrue
      exact hne ((hpartIff sig c hc).mp htrue)
    rw [ite_eq_right hnot]

/-! ## Position decomposition -/

theorem position_decomposition_eval (T : FinGroup m) {Sig Cell : Type}
    (mem : Sig → Cell → Bool) {yCount : Nat} (yv : Fin yCount → Fin m)
    (letters : List (Fin m)) (hlettersNodup : NoDupClean letters)
    (refine : Cell → Fin yCount → Nat → Fin m → Cell)
    (posOf : Sig → Fin yCount → Nat → Fin m)
    (hposMem : ∀ sig k t, posOf sig k t ∈ letters)
    (href : ∀ sig c k t u,
      mem sig (refine c k t u) = true ↔
        (mem sig c = true ∧ u = posOf sig k t))
    (c : Cell) (k : Fin yCount) (t : Nat) (a : Fin m) (sig : Sig) :
    evWord T mem yv sig [(Sym.e c a, true)] =
      prodList T
        (fun u => evWord T mem yv sig
          [(Sym.e (refine c k t u) a, true)]) letters := by
  rw [prodList_congr T letters
    (g := fun u => evSym T mem yv sig (Sym.e (refine c k t u) a))
    (fun u _ => evWord_single_true T mem yv sig
      (Sym.e (refine c k t u) a))]
  rw [evWord_single_true]
  by_cases hc : mem sig c = true
  · have hcval : evSym T mem yv sig (Sym.e c a) = a := by
      rw [evSym_e, ite_eq_left hc]
    rw [hcval]
    let f : Fin m → Fin m := fun u =>
      if mem sig (refine c k t u) then a else T.one
    have hcongr : prodList T
        (fun u => evSym T mem yv sig (Sym.e (refine c k t u) a)) letters =
        prodList T f letters := by
      apply prodList_congr
      intro u _
      rw [evSym_e]
    rw [hcongr]
    symm
    apply prodList_select_unique T f letters (posOf sig k t) a
      hlettersNodup (hposMem sig k t)
    · unfold f
      have hm : mem sig (refine c k t (posOf sig k t)) = true :=
        (href sig c k t (posOf sig k t)).mpr ⟨hc, rfl⟩
      rw [ite_eq_left hm]
    · intro u hu hne
      unfold f
      have hnot : ¬ mem sig (refine c k t u) = true := by
        intro htrue
        obtain ⟨_, hue⟩ := (href sig c k t u).mp htrue
        exact hne hue
      rw [ite_eq_right hnot]
  · have hcval : evSym T mem yv sig (Sym.e c a) = T.one := by
      rw [evSym_e, ite_eq_right hc]
    rw [hcval]
    symm
    apply prodList_one
    intro u _
    have hnot : ¬ mem sig (refine c k t u) = true := by
      intro htrue
      exact hc ((href sig c k t u).mp htrue).1
    rw [evSym_e, ite_eq_right hnot]

/-! ## Reconstruction -/

theorem reconstruction_eval (T : FinGroup m) {Sig Cell : Type}
    [DecidableEq Cell]
    (mem : Sig → Cell → Bool) {yCount : Nat} (yv : Fin yCount → Fin m)
    (letters : List (Fin m)) (hlettersNodup : NoDupClean letters)
    (positions : List Nat)
    (refine : Cell → Fin yCount → Nat → Fin m → Cell)
    (posOf : Sig → Fin yCount → Nat → Fin m)
    (hposMem : ∀ sig k t, posOf sig k t ∈ letters)
    (href : ∀ sig c k t u,
      mem sig (refine c k t u) = true ↔
        (mem sig c = true ∧ u = posOf sig k t))
    (P : List Cell) (hPnd : NoDupClean P) (partOf : Sig → Cell)
    (hpartMem : ∀ sig : Sig, partOf sig ∈ P)
    (hpartIff : ∀ sig : Sig, ∀ c : Cell, c ∈ P →
      (mem sig c = true ↔ c = partOf sig))
    (hlabel : ∀ sig : Sig, ∀ k : Fin yCount,
      prodList T (fun t => posOf sig k t) positions = yv k)
    (k : Fin yCount) (sig : Sig) :
    evWord T mem yv sig [(Sym.y k, true)] =
      prodList T
        (fun t => prodList T
          (fun c => prodList T
            (fun u => evWord T mem yv sig
              [(Sym.e (refine c k t u) u, true)]) letters) P) positions := by
  rw [evWord_single_true]
  change yv k = _
  rw [← hlabel sig k]
  apply prodList_congr T positions
  intro t _
  -- inner evaluation over u for each cell
  have hcell : ∀ c : Cell, c ∈ P →
      prodList T
        (fun u => evWord T mem yv sig
          [(Sym.e (refine c k t u) u, true)]) letters =
        prodList T
          (fun u => if mem sig (refine c k t u) then u else T.one) letters := by
    intro c _
    apply prodList_congr
    intro u _
    rw [evWord_single_true, evSym_e]
  have hcells : prodList T
      (fun c => prodList T
        (fun u => evWord T mem yv sig
          [(Sym.e (refine c k t u) u, true)]) letters) P =
      prodList T
        (fun c => prodList T
          (fun u => if mem sig (refine c k t u) then u else T.one) letters) P := by
    apply prodList_congr
    intro c hc
    exact hcell c hc
  rw [hcells]
  symm
  apply prodList_select_unique T
    (f := fun c => prodList T
      (fun u => if mem sig (refine c k t u) then u else T.one) letters)
    P (partOf sig) (posOf sig k t) hPnd (hpartMem sig)
  · by_cases hc : mem sig (partOf sig) = true
    · apply prodList_select_unique T
        (f := fun u => if mem sig (refine (partOf sig) k t u) then u else T.one)
        letters (posOf sig k t) (posOf sig k t) hlettersNodup
        (hposMem sig k t)
      · have hm : mem sig (refine (partOf sig) k t (posOf sig k t)) = true :=
          (href sig (partOf sig) k t (posOf sig k t)).mpr ⟨hc, rfl⟩
        rw [ite_eq_left hm]
      · intro u hu hne
        have hnot : ¬ mem sig (refine (partOf sig) k t u) = true := by
          intro htrue
          exact hne ((href sig (partOf sig) k t u).mp htrue).2
        rw [ite_eq_right hnot]
    · exfalso
      exact hc ((hpartIff sig (partOf sig) (hpartMem sig)).mpr rfl)
  · intro c hc hne
    have hnotc : ¬ mem sig c = true := by
      intro htrue
      exact hne ((hpartIff sig c hc).mp htrue)
    apply prodList_one
    intro u _
    have hnot : ¬ mem sig (refine c k t u) = true := by
      intro htrue
      exact hnotc ((href sig c k t u).mp htrue).1
    rw [ite_eq_right hnot]

end SWP.CellRelations
