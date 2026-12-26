import SWP.S03GroupWords.Classical.Minimal
import SWP.S03GroupWords.Walk.ShortLaw
import SWP.S05SimpleGroups.Signature

/-! # Conjugator mass on the common sample space for Lemma 5.17 -/

namespace SWP.Compression
open SWP.PositiveWalk SWP.Sampling
open SWP.Probability.StopLaw (Atom mass)
open SWP.Probability (sumFin sumFin_add sumFin_delta sumFin_congr)
variable {n B a f N k t h : Nat} {G : FinGroup n} {S : Fin a → Fin n} {R : Fin f → Fin n}
  {H : Fin n → Prop}

/-- Push an arbitrary decidable event back to the fixed list of weighted words. -/
theorem pullback (xs : List (Atom a)) (G : FinGroup n) (S : Fin a → Fin n)
    (E : Fin n → Prop) [DecidablePred E] :
    eventMass (ShortLaw.values xs G S) E =
      wsum (fun x => if E (evalPositive G S x.1) then x.2 else 0) xs := by
  induction xs with
  | nil =>
    rw [wsum_nil, eventMass]
    refine Eq.trans (b := sumFin n (fun _ => 0)) (sumFin_congr ?_) ?_
    · intro g
      by_cases e : E g
      · rw [ite_eq_left e]; rfl
      · rw [ite_eq_right e]
    · rw [Probability.sumFin_const, Nat.mul_zero]
  | cons x xs ih =>
    rw [wsum_cons, ← ih, eventMass, eventMass, ← sumFin_delta (evalPositive G S x.1)
      (if E (evalPositive G S x.1) then x.2 else 0), ← sumFin_add]
    apply sumFin_congr
    intro g
    unfold ShortLaw.values mass
    rw [wsum_cons]
    dsimp only
    by_cases eq : evalPositive G S x.1 = g
    · subst g
      rw [ite_eq_left rfl, ite_eq_left rfl, Nat.mul_one]
      by_cases e : E (evalPositive G S x.1)
      · rw [ite_eq_left e, ite_eq_left e, ite_eq_left e]
      · rw [ite_eq_right e, ite_eq_right e, ite_eq_right e]
    · rw [ite_eq_right eq, ite_eq_right eq, Nat.mul_zero, Nat.zero_add, Nat.zero_add]

def walks (a B : Nat) := ShortLaw.samples a (shortEscapeHorizon a B)

/-- The finite weighted conjugator list is independent of the group and relators. -/
theorem escape [DecidablePred H] (sub : FiniteSubgroup G H)
    (gen : ∀ g, ∃ v : SignedWord a, evalWord G S v = g) (bound : n ≤ 2^B)
    (w : Fin n) (miss : ∃ g, ¬ H (conjugate G g w)) :
    wsum Prod.snd (walks a B) ≤ 2*(B+1) *
      wsum (fun x => if H (conjugate G (evalPositive G S x.1) w) then 0 else x.2)
        (walks a B) := by
  let E := shiftedBad G H G.one w
  have eq : eventMass (shortEscapeLaw G S B) E =
      eventMass (ShortLaw.values (walks a B) G S) E := by
    apply sumFin_congr
    intro g
    by_cases e : E g
    · rw [ite_eq_left e, ite_eq_left e]
      exact (ShortLaw.values_eq a _ G S g).symm
    · rw [ite_eq_right e, ite_eq_right e]
  have he := short_escape_mass_of_signed G S H G.one w sub gen bound miss
  rw [eq, pullback, ← ShortLaw.total_mass] at he
  refine Nat.le_trans he (Nat.le_of_eq (congrArg (fun v => 2*(B+1)*v) (wsum_congr ?_)))
  intro x _
  by_cases h : H (conjugate G (evalPositive G S x.1) w)
  · have no : ¬E (evalPositive G S x.1) := by
      unfold E shiftedBad
      rw [G.one_mul]
      exact fun ne => ne h
    rw [ite_eq_right no, ite_eq_left h]
  · have yes : E (evalPositive G S x.1) := by
      unfold E shiftedBad
      rwa [G.one_mul]
    rw [ite_eq_left yes, ite_eq_right h]

section
open Signature (Vec rows)

/-! ## Pairing the two values of a relator bit -/

/-- Multiply the selected relators in increasing index order. -/
def subproduct (G : FinGroup n) : (f : Nat) → (Fin f → Fin n) → Vec f → Fin n
  | 0, _, _ => G.one
  | f+1, R, v =>
    let p := subproduct G f (fun i => R i.castSucc) (fun i => v i.castSucc)
    if v (Fin.last f) then G.mul p (R (Fin.last f)) else p

theorem congr_bits (G : FinGroup n) (R : Fin f → Fin n)
    {v u : Vec f} (same : ∀ i, v i = u i) :
    subproduct G f R v = subproduct G f R u := by
  induction f with
  | zero => rfl
  | succ f ih =>
    rw [subproduct, subproduct]
    dsimp only
    rw [same (Fin.last f), ih _ (fun i => same i.castSucc)]

theorem split (G : FinGroup n) (g : Fin n) (R : Fin (f+1) → Fin n) (v : Vec f) (b : Bool) :
    conjugate G g (subproduct G (f+1) R (Catalog.snoc v b)) =
      let p := conjugate G g (subproduct G f (fun i => R i.castSucc) v)
      if b then G.mul p (conjugate G g (R (Fin.last f))) else p := by
  have last : Catalog.snoc v b (Fin.last f) = b := by
    unfold Catalog.snoc
    rw [dite_eq_right (show ¬ (Fin.last f).val < f from Nat.lt_irrefl f)]
  have earlier (i : Fin f) : Catalog.snoc v b i.castSucc = v i := by
    unfold Catalog.snoc
    rw [dite_eq_left (show i.castSucc.val < f from i.isLt)]
    rfl
  rw [subproduct]
  dsimp only
  rw [last, congr_bits G _ earlier]
  cases b with
  | false => rfl
  | true => exact conjugate_product G g _ _

def outside (H : Fin n → Prop) [DecidablePred H] (x : Fin n) : Nat :=
  if H x then 0 else 1

theorem right_in [DecidablePred H] (sub : FiniteSubgroup G H) (x y : Fin n) (hy : H y) :
    outside H x + outside H (G.mul x y) = 2 * outside H x := by
  have cancel (h : H (G.mul x y)) : H x := by
    have e := sub.2.1 _ _ h (sub.2.2 _ hy)
    rwa [G.mul_assoc, G.mul_inv, G.mul_one] at e
  unfold outside
  by_cases hx : H x
  · rw [ite_eq_left hx, ite_eq_left (sub.2.1 _ _ hx hy)]
  · rw [ite_eq_right hx, ite_eq_right (fun h => hx (cancel h))]

theorem right_out [DecidablePred H] (sub : FiniteSubgroup G H) (x y : Fin n) (hy : ¬ H y) :
    1 ≤ outside H x + outside H (G.mul x y) := by
  unfold outside
  by_cases hx : H x
  · have no (h : H (G.mul x y)) : False := by
      have e := sub.2.1 _ _ (sub.2.2 _ hx) h
      rw [← G.mul_assoc, G.inv_mul, G.one_mul] at e
      exact hy e
    rw [ite_eq_left hx, ite_eq_right no]
  · rw [ite_eq_right hx]
    exact Nat.le_add_right 1 _

/-! ## The half bound for the random subproduct -/

def misses (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H] (R : Fin f → Fin n)
    (g : Fin n) (v : Vec f) := outside H (conjugate G g (subproduct G f R v))

/-- Peel off final relators in the subgroup. At the last relator outside,
each pair of extensions contributes at least one successful bit vector. -/
theorem half [DecidablePred H] (sub : FiniteSubgroup G H) (g : Fin n)
    (i : Fin f) (miss : ¬ H (conjugate G g (R i))) :
    2^f ≤ 2 * wsum (misses G H R g) (rows f) := by
  induction f with
  | zero => exact (Nat.not_lt_zero _ i.isLt).elim
  | succ f ih =>
    let R' := fun j : Fin f => R j.castSucc
    let y := conjugate G g (R (Fin.last f))
    let p := fun v => conjugate G g (subproduct G f R' v)
    let pair := fun v => outside H (p v) + outside H (G.mul (p v) y)
    have eq : wsum (misses G H R g) (rows (f+1)) = wsum pair (rows f) := by
      rw [Signature.fold]
      apply wsum_congr
      intro v _
      unfold misses
      rw [split, split]
      rfl
    rw [eq, Nat.pow_succ, Nat.mul_comm (2^f)]
    apply Nat.mul_le_mul_left
    by_cases last : H y
    · have he : wsum pair (rows f) = 2 * wsum (misses G H R' g) (rows f) := by
        rw [← wsum_mul_const_left]
        exact wsum_congr (fun v _ => right_in sub (p v) y last)
      rw [he]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with e|lt
      · rw [show i = Fin.last f from Fin.ext e] at miss
        exact (miss last).elim
      · exact ih ⟨i.val,lt⟩ miss
    · rw [← Signature.weight]
      exact wsum_le (fun v _ => right_out sub (p v) y last)

/-! ## A common weighted sample space of trials -/

/-- One common spelling, indexed by a weighted conjugating word and f bits. -/
abbrev Trial (a f : Nat) := Atom a × Vec f

def trials (a f B : Nat) : List (Trial a f) :=
  expand (walks a B) fun x => (rows f).map (fun v => (x,v))

def score (x : Trial a f) := x.1.2

def value (G : FinGroup n) (S : Fin a → Fin n) (R : Fin f → Fin n) (x : Trial a f) :=
  conjugate G (evalPositive G S x.1.1) (subproduct G f R x.2)

def hit (G : FinGroup n) (S : Fin a → Fin n) (R : Fin f → Fin n)
    (H : Fin n → Prop) [DecidablePred H] (x : Trial a f) :=
  decide (¬ H (value G S R x))

theorem length_bound {x : Trial a f} (hx : x ∈ trials a f B) :
    x.1.1.length < 32*(a+1)*(B+1)^5 ∧ 0 < score x := by
  obtain ⟨w, hw, hv⟩ := mem_expand_elim hx
  obtain ⟨_, _, rfl⟩ := Sweep.mem_map_cases hv
  rw [← shortEscapeHorizon_eq]
  exact ShortLaw.support hw

theorem fold_trials (w : Trial a f → Nat) (B : Nat) :
    wsum w (trials a f B) =
      wsum (fun x => wsum (fun v => w (x,v)) (rows f)) (walks a B) := by
  rw [trials, wsum_expand]
  apply wsum_congr
  intro x _
  generalize rows f = vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, wsum_cons, wsum_cons, ih]

theorem total (a f B : Nat) :
    wsum score (trials a f B) = wsum Prod.snd (walks a B) * 2^f := by
  rw [fold_trials, ← wsum_mul_const_right]
  apply wsum_congr
  intro x _
  change wsum (fun _ => x.2) (rows f) = _
  rw [wsum_const, Signature.count]

theorem positive (a f B : Nat) : 0 < wsum score (trials a f B) := by
  rw [total, walks, ShortLaw.total_mass]
  exact Nat.mul_pos (short_escape_mass_pos a B) (Nat.pow_pos (by decide))

theorem hits (G : FinGroup n) (S : Fin a → Fin n) (R : Fin f → Fin n)
    (H : Fin n → Prop) [DecidablePred H] (B : Nat) :
    masked score (hit G S R H) (trials a f B) =
      wsum (fun x => x.2 * wsum (misses G H R (evalPositive G S x.1)) (rows f))
        (walks a B) := by
  rw [masked, fold_trials]
  apply wsum_congr
  intro x _
  rw [← wsum_mul_const_left]
  apply wsum_congr
  intro v _
  rw [Signature.mask]
  change (if decide (¬H (value G S R (x,v))) = true then x.2 else 0) =
    x.2 * (if H (value G S R (x,v)) then 0 else 1)
  by_cases hv : H (value G S R (x,v))
  · rw [decide_eq_false (fun h => h hv : ¬¬H (value G S R (x,v))), ite_eq_left hv,
      Nat.mul_zero]
    rfl
  · rw [decide_eq_true hv, ite_eq_right hv, Nat.mul_one]
    rfl

end

/-! ## Growth in one trial -/

/-- Lemma 5.17 with all denominators cleared. The two independent coordinates
are counted with multiplicities, including coincident word evaluations. -/
theorem growth [DecidablePred H] (sub : FiniteSubgroup G H)
    (gen : ∀ g, ∃ v : SignedWord a, evalWord G S v = g) (bound : n ≤ 2^B)
    (i : Fin f) (miss : ∃ g, ¬ H (conjugate G g (R i))) :
    wsum score (trials a f B) ≤ 4*(B+1) * masked score (hit G S R H) (trials a f B) := by
  rw [total, hits]
  apply Nat.le_trans (Nat.mul_le_mul_right (2^f) (escape sub gen bound (R i) miss))
  have factor : 4*(B+1) = 2*(B+1)*2 := by
    rw [Nat.mul_comm (2*(B+1)), ← Nat.mul_assoc]
  rw [factor, Nat.mul_assoc (2*(B+1)), Nat.mul_assoc (2*(B+1))]
  apply Nat.mul_le_mul_left
  rw [← wsum_mul_const_right, ← wsum_mul_const_left]
  apply wsum_le
  intro x _
  by_cases e : H (conjugate G (evalPositive G S x.1) (R i))
  · rw [ite_eq_left e, Nat.zero_mul]
    exact Nat.zero_le _
  · rw [ite_eq_right e, Nat.mul_left_comm 2 x.2]
    exact Nat.mul_le_mul_left _ (half sub _ i e)

theorem growth_k [DecidablePred H] (sub : FiniteSubgroup G H)
    (gen : ∀ g, ∃ v : SignedWord a, evalWord G S v = g) (bound : n ≤ 2^(2*k^2))
    (i : Fin f) (miss : ∃ g, ¬ H (conjugate G g (R i))) :
    wsum score (trials a f (2*k^2)) ≤
      4*(2*k^2+1) * masked score (hit G S R H) (trials a f (2*k^2)) :=
  growth sub gen bound i miss

/-! ## The normal closure and the trial values -/

/-- Intersection of all subgroups containing every conjugate of each relator. -/
def Closure (G : FinGroup n) (R : Fin f → Fin n) (x : Fin n) : Prop :=
  ∀ H : Fin n → Prop, FiniteSubgroup G H → (∀ i g, H (conjugate G g (R i))) → H x

theorem conjugates (G : FinGroup n) (R : Fin f → Fin n) (i : Fin f) (g : Fin n) :
    Closure G R (conjugate G g (R i)) := fun _ _ all => all i g

theorem closure_subgroup (G : FinGroup n) (R : Fin f → Fin n) :
    FiniteSubgroup G (Closure G R) := by
  refine ⟨fun _ h _ => h.1, ?_, ?_⟩
  · exact fun x y hx hy H h all => h.2.1 x y (hx H h all) (hy H h all)
  · exact fun x hx H h all => h.2.2 x (hx H h all)

theorem stable (g x : Fin n) (hx : Closure G R x) : Closure G R (conjugate G g x) := by
  intro H h all
  apply hx (fun y => H (conjugate G g y))
  · refine ⟨?_,?_,?_⟩
    · change H (conjugate G g G.one)
      rw [conjugate_identity]
      exact h.1
    · intro y z hy hz
      rw [conjugate_product]
      exact h.2.1 _ _ hy hz
    · intro y hy
      rw [conjugate_inverse]
      exact h.2.2 _ hy
  · intro i t
    rw [← conjugate_mul]
    exact all i _

theorem normal (G : FinGroup n) (R : Fin f → Fin n) : SimpleQuotients.Normal G (Closure G R) := by
  refine ⟨closure_subgroup G R, fun g x => ⟨?_, stable g x⟩⟩
  intro h
  have e := stable (G.inv g) _ h
  rwa [← conjugate_mul, G.inv_mul, conjugate_one] at e

theorem least (h : SimpleQuotients.Normal G H) (all : ∀ i, H (R i)) (x : Fin n)
    (hx : Closure G R x) : H x :=
  hx H h.1 fun i g => (h.2 g _).mpr (all i)

theorem relators (G : FinGroup n) (R : Fin f → Fin n) (i : Fin f) : Closure G R (R i) := by
  have e := conjugates G R i G.one
  rwa [conjugate_one] at e

theorem subproduct_in (h : FiniteSubgroup G H) (all : ∀ i, H (R i))
    (v : Signature.Vec f) : H (subproduct G f R v) := by
  induction f with
  | zero => exact h.1
  | succ f ih =>
    have p := ih (R := fun i => R i.castSucc) (fun i => all i.castSucc) (fun i => v i.castSucc)
    rw [subproduct]
    dsimp only
    by_cases b : v (Fin.last f) = true
    · rw [ite_eq_left b]
      exact h.2.1 _ _ p (all _)
    · rw [ite_eq_right b]
      exact p

theorem trial_in (G : FinGroup n) (S : Fin a → Fin n) (R : Fin f → Fin n) (x : Trial a f) :
    Closure G R (value G S R x) :=
  stable _ _ (subproduct_in (closure_subgroup G R) (relators G R) x.2)

section

/-! ## Finite tests for completion in one evaluation -/

set_option genInjectivity false in
/-- Only the arities and order budget are shared between evaluations. -/
structure Evaluation (a f B : Nat) where
  n : Nat
  G : FinGroup n
  S : Fin a → Fin n
  R : Fin f → Fin n
  gen : ∀ g, ∃ v : SignedWord a, evalWord G S v = g
  bound : n ≤ 2^B

namespace Evaluation
variable (E : Evaluation a f B) {xs ys : List (Trial a f)}

def letters (xs : List (Trial a f)) (i : Fin xs.length) := value E.G E.S E.R (xs.get i)

def span (xs : List (Trial a f)) := Powers.Span E.G (E.letters xs)

instance spanDec (xs : List (Trial a f)) : DecidablePred (E.span xs) :=
  Minimal.spanDec _ _

theorem subgroup (xs : List (Trial a f)) : FiniteSubgroup E.G (E.span xs) :=
  Powers.span_subgroup _ _

theorem member {x : Trial a f} (hx : x ∈ xs) : E.span xs (value E.G E.S E.R x) := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  exact Powers.in_span E.G (E.letters xs) i

theorem monotone (sub : ∀ x, x ∈ xs → x ∈ ys) (g) (hg : E.span xs g) : E.span ys g := by
  obtain ⟨w, rfl⟩ := hg
  exact Powers.word_in (S := E.letters xs) (E.subgroup ys)
    (fun i => E.member (sub _ (List.get_mem xs i))) w

theorem contained (xs : List (Trial a f)) (x) (hx : E.span xs x) : Closure E.G E.R x := by
  obtain ⟨w,rfl⟩ := hx
  exact Powers.word_in (S := E.letters xs) (closure_subgroup E.G E.R)
    (fun i => trial_in _ _ _ (xs.get i)) w

def Done (xs : List (Trial a f)) :=
  ∀ i g, E.span xs (conjugate E.G g (E.R i))

instance doneDec (xs : List (Trial a f)) : Decidable (E.Done xs) := by
  unfold Done
  infer_instance

theorem exact_span (xs : List (Trial a f)) :
    E.Done xs ↔ ∀ x, E.span xs x ↔ Closure E.G E.R x := by
  constructor
  · exact fun all x => ⟨E.contained xs x, fun h => h _ (E.subgroup xs) all⟩
  · exact fun h i g => (h _).mpr (conjugates _ _ i g)

theorem missing (h : ¬E.Done xs) :
    ∃ i g, ¬E.span xs (conjugate E.G g (E.R i)) := by
  rcases Counting.casesOf (fun i => ¬∀ g, E.span xs (conjugate E.G g (E.R i))) with
    ⟨i, hi⟩|none
  · refine ⟨i,?_⟩
    rcases Counting.casesOf (fun g => ¬ E.span xs (conjugate E.G g (E.R i))) with e|all
    · exact e
    · exact (hi (fun g => Decidable.byContradiction (all g))).elim
  · exact (h (fun i => Decidable.byContradiction (none i))).elim

end Evaluation

end

section

/-! ## Doubling simultaneously in all unfinished evaluations -/

namespace Evaluation
variable (E : Evaluation a f B) {xs ys : List (Trial a f)}

def need (xs : List (Trial a f)) : Trial a f → Bool :=
  if E.Done xs then fun _ => true else hit E.G E.S E.R (E.span xs)

theorem enough (xs : List (Trial a f)) :
    wsum score (trials a f B) ≤ 4*(B+1) * masked score (E.need xs) (trials a f B) := by
  unfold need
  by_cases done : E.Done xs
  · rw [ite_eq_left done]
    have eq : masked score (fun _ => true) (trials a f B) = wsum score (trials a f B) :=
      wsum_congr (fun _ _ => rfl)
    rw [eq]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.succ_pos _))
  · rw [ite_eq_right done]
    obtain ⟨i,miss⟩ := E.missing done
    exact growth (E.subgroup xs) E.gen E.bound i miss

theorem advance (ok : ∃ x ∈ ys, E.need xs x = true) (p : Nat)
    (old : E.Done xs ∨ 2^p ≤ coreCard (E.span xs)) :
    E.Done (xs ++ ys) ∨ 2^(p+1) ≤ coreCard (E.span (xs ++ ys)) := by
  have sub : ∀ x, E.span xs x → E.span (xs ++ ys) x :=
    E.monotone (fun _ hx => SWP.mem_append_left hx)
  by_cases done : E.Done xs
  · exact Or.inl fun i g => sub _ (done i g)
  right
  obtain ⟨x,hx,he⟩ := ok
  rw [need,ite_eq_right done,hit] at he
  have large := strictSubgroup_half_card E.G _ _ (E.subgroup _) (E.subgroup _)
    sub _ (E.member (SWP.mem_append_right xs hx)) (of_decide_eq_true he)
  rw [Nat.pow_succ, Nat.mul_comm (2^p)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (old.resolve_left done)) large

theorem finish (ok : E.Done xs ∨ 2^B ≤ coreCard (E.span xs)) : E.Done xs := by
  rcases ok with done|large
  · exact done
  intro i g
  by_cases mem : E.span xs (conjugate E.G g (E.R i))
  · exact mem
  have lt := Counting.card_lt (Q := fun _ => True) (fun _ _ => True.intro) True.intro mem
  rw [Counting.card_full (fun _ => True.intro)] at lt
  exact (Nat.not_lt_of_le (Nat.le_trans E.bound large) lt).elim

end Evaluation

/-- One batch works for all unfinished evaluations. The binary exponent t
can be any upper bound on the ceiling of the binary logarithm of N. -/
theorem batch (F : Fin N → Evaluation a f B) (fit : N ≤ 2^t) (xs : List (Trial a f)) :
    ∃ ys : List (Trial a f), ys.length = 4*(B+1)*(t+1) ∧
      (∀ y ∈ ys, y ∈ trials a f B) ∧ ∀ i, ∃ y ∈ ys, (F i).need xs y = true := by
  let tests := (Catalog.points N).map (fun i => (F i).need xs)
  have big : 2 ≤ 4*(B+1) := Nat.le_trans (by decide : 2 ≤ 4)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos B))
  have short : tests.length < 2^(t+1) := by
    rw [List.length_map, catalog_points_length, Nat.pow_succ, Nat.mul_two]
    exact Nat.lt_of_le_of_lt fit (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide)))
  have good : ∀ r ∈ tests, wsum score (trials a f B) ≤ 4*(B+1) * masked score r (trials a f B) := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Sweep.mem_map_cases hr
    exact (F i).enough xs
  obtain ⟨ys,len,sub,cov,_⟩ := weighted_cover score (trials a f B) tests _ _ big
    (positive a f B) good short
  exact ⟨ys,len,sub,fun i => cov _ (Sweep.mem_map_of (Catalog.point i) _)⟩

end

end SWP.Compression
