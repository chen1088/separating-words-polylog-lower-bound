import SWP.S03GroupWords.SimpleGroups.BooleanWordCost
import SWP.S03GroupWords.SimpleGroups.KernelWords
import SWP.S03GroupWords.SimpleGroups.KernelIso
import SWP.S03GroupWords.SimpleGroups.PureLabel

/-! # Boolean tests, independent direct products and retained kernels (3.4–3.6)

The word model is a common finite group `G` equipped with faithful joint
coordinate maps to a dependent family of nonabelian simple groups.  This
includes both an ordinary direct product and the joint image in Lemma 3.6.
`ShortFactors` is exactly the hypothesis that each projected input list has
signed diameter at most the common bound `D`.

The only external mathematical input is the conjugacy-class width theorem,
through `NormalSubsetWidth`.  There are no axiom declarations or missing
internal separating-word hypotheses: the short words `w_t a w_{ta}⁻¹`
are constructed below and used to prove that unequal kernels supply a short
nontrivial witness.
-/

namespace SWP.DirectProducts

open SWP.PositiveWalk SWP SWP.CosetWords SWP.SimpleQuotients SWP.Probability

variable {n r a : Nat} {G : FinGroup n} {d : Fin r → Nat} {T : Family d} {π : Maps n d}
  {S : Fin a → Fin n}

/-- All projected input lists generate and have signed diameter at most `D`. -/
def ShortFactors (π : Maps n d) (S : Fin a → Fin n) (D : Nat) : Prop :=
  ∀ i : Fin r, CosetWords.SignedGenerates (T i) (fun k => π i (S k)) ∧
    SignedDiameterLe (T i) (fun k => π i (S k)) D

/-- A multiplicative injective map carrying one ordered projected list to
the other, entry by entry.  Distinct factors need not have equal order. -/
def ListIsomorphism (π : Maps n d) (S : Fin a → Fin n) (i j : Fin r)
    (θ : Fin (d i) → Fin (d j)) : Prop :=
  (∀ x y, θ ((T i).mul x y) = (T j).mul (θ x) (θ y)) ∧
  (∀ x y, θ x = θ y → x = y) ∧
  (∀ k, θ (π i (S k)) = π j (S k))

/-- Independence of projected lists in precisely the paper's sense. -/
def IndependentLists (π : Maps n d) (S : Fin a → Fin n) : Prop :=
  ∀ i j : Fin r, i ≠ j → ¬ ∃ θ, ListIsomorphism (T := T) π S i j θ

/-! ## Deterministic representatives and planarity of projected lists -/

private theorem whole_normal (G : FinGroup n) : SimpleQuotients.Normal G Whole :=
  ⟨CosetWords.whole_subgroup G, fun _ _ => Iff.rfl⟩

/-- The subgroup supported away from one coordinate. -/
def OffCoordinate (π : Maps n d) (i : Fin r) (x : Fin n) : Prop :=
  ∀ j, j ≠ i → Kernel (T j) (π j) x

theorem offCoordinate_normal (ep : ∀ i, Epi G (T i) (π i)) (i : Fin r) :
    Normal G (OffCoordinate (T := T) π i) := by
  apply normal_of_closed
  · refine ⟨?_, ?_, ?_⟩
    · intro j _
      exact (ep j).one
    · intro x y hx hy j hj
      change π j (G.mul x y) = (T j).one
      rw [(ep j).map_mul]
      have hx' := hx j hj
      have hy' := hy j hj
      change π j x = (T j).one at hx'
      change π j y = (T j).one at hy'
      rw [hx', hy', (T j).one_mul]
    · intro x hx j hj
      change π j (G.inv x) = (T j).one
      rw [(ep j).inv]
      have hx' := hx j hj
      change π j x = (T j).one at hx'
      rw [hx', inv_one]
  · intro g x hx j hj
    change π j (conjugate G g x) = (T j).one
    rw [(ep j).conj]
    have hx' := hx j hj
    change π j x = (T j).one at hx'
    rw [hx', conjugate_identity]

private theorem shortLift (ep : ∀ i, Epi G (T i) (π i))
    (hD : ShortFactors (T := T) π S D) (i : Fin r) (σ : Fin (d i)) :
    ∃ w : SignedWord a, w.length ≤ D ∧ π i (evalWord G S w) = σ := by
  obtain ⟨w, hwlen, hwe⟩ := (hD i).2 σ
  refine ⟨w, hwlen, ?_⟩
  calc
    π i (evalWord G S w) = evalWord (T i) (fun k => π i (S k)) w :=
      (PureLabel.evalWord_map (ep i) S w).symm
    _ = σ := hwe

/-! ## Evaluation from the right, for iterating along a signed word -/

/-- Evaluation from the right; the ordinary `evalWord` is retained for all
explicit short-word statements. -/
def evalTail {m b : Nat} (Q : FinGroup m) (F : Fin b → Fin m) :
    SignedWord b → Fin m
  | [] => Q.one
  | l :: w => Q.mul (evalTail Q F w) (evalLetter Q F l)

theorem evalTail_append {m b : Nat} (Q : FinGroup m) (F : Fin b → Fin m) :
    ∀ v w : SignedWord b,
      evalTail Q F (v ++ w) = Q.mul (evalTail Q F w) (evalTail Q F v)
  | [], w => (Q.mul_one _).symm
  | l :: v, w => by
      change Q.mul (evalTail Q F (v ++ w)) (evalLetter Q F l) =
        Q.mul (evalTail Q F w) (Q.mul (evalTail Q F v) (evalLetter Q F l))
      rw [evalTail_append Q F v w, Q.mul_assoc]

/-- Flip every sign without reversing the list. -/
def flipLetters {b : Nat} (w : SignedWord b) : SignedWord b :=
  w.map CosetWords.flipSign

/-- Reversing the product is the same as flipping every sign in the ordinary
evaluation and then taking the inverse. -/
theorem evalTail_flipLetters {m b : Nat} (Q : FinGroup m) (F : Fin b → Fin m) :
    ∀ w : SignedWord b,
      evalTail Q F (flipLetters w) = Q.inv (evalWord Q F w)
  | [] => (inv_one Q).symm
  | l :: w => by
      change Q.mul (evalTail Q F (flipLetters w))
        (evalLetter Q F (CosetWords.flipSign l)) = _
      rw [evalTail_flipLetters Q F w, CosetWords.eval_flip, evalWord_cons, inv_mul_rev]

/-- A generating list also generates under reversed products, by changing
the signs in a word for the inverse target. -/
theorem evalTail_generates {m b : Nat} (Q : FinGroup m) (F : Fin b → Fin m)
    (hgen : CosetWords.SignedGenerates Q F) (x : Fin m) :
    ∃ w : SignedWord b, evalTail Q F w = x := by
  obtain ⟨w, hw⟩ := hgen (Q.inv x)
  refine ⟨flipLetters w, ?_⟩
  rw [evalTail_flipLetters, hw, inv_inv]

/-- Repeating a compatibility at every generator also reverses inverses. -/
theorem evalTail_compatible {mi mj b : Nat}
    {I : FinGroup mi} {J : FinGroup mj}
    {Fj : Fin b → Fin mj}
    (θ : Fin mj → Fin mi) (hone : θ J.one = I.one)
    (hstep : ∀ t k, θ (J.mul t (Fj k)) = I.mul (θ t) (θ (Fj k))) :
    ∀ w : SignedWord b,
      θ (evalTail J Fj w) = evalTail I (fun k => θ (Fj k)) w := by
  intro w
  induction w with
  | nil => exact hone
  | cons l w ih =>
      obtain ⟨k, sign⟩ := l
      cases sign with
      | true =>
          change θ (J.mul (evalTail J Fj w) (Fj k)) =
            I.mul (evalTail I (fun k => θ (Fj k)) w) (θ (Fj k))
          rw [← ih]
          exact hstep _ _
      | false =>
          change θ (J.mul (evalTail J Fj w) (J.inv (Fj k))) =
            I.mul (evalTail I (fun k => θ (Fj k)) w) (I.inv (θ (Fj k)))
          rw [← ih]
          have h := hstep (J.mul (evalTail J Fj w) (J.inv (Fj k))) k
          have he : J.mul (J.mul (evalTail J Fj w) (J.inv (Fj k))) (Fj k) =
              evalTail J Fj w := by
            rw [J.mul_assoc, J.inv_mul, J.mul_one]
          rw [he] at h
          calc
            θ (J.mul (evalTail J Fj w) (J.inv (Fj k))) =
                I.mul (I.mul (θ (J.mul (evalTail J Fj w) (J.inv (Fj k)))) (θ (Fj k)))
                  (I.inv (θ (Fj k))) := by rw [I.mul_assoc, I.mul_inv, I.mul_one]
            _ = I.mul (θ (evalTail J Fj w)) (I.inv (θ (Fj k))) := by rw [← h]

theorem evalTail_mul_of_compatible {mi mj b : Nat}
    {I : FinGroup mi} {J : FinGroup mj}
    {Fj : Fin b → Fin mj}
    (θ : Fin mj → Fin mi) (hone : θ J.one = I.one)
    (hstep : ∀ t k, θ (J.mul t (Fj k)) = I.mul (θ t) (θ (Fj k)))
    (hgen : CosetWords.SignedGenerates J Fj) (x y : Fin mj) :
    θ (J.mul x y) = I.mul (θ x) (θ y) := by
  obtain ⟨u, hu⟩ := evalTail_generates J Fj hgen y
  obtain ⟨v, hv⟩ := evalTail_generates J Fj hgen x
  calc
    θ (J.mul x y) = θ (evalTail J Fj (u ++ v)) := by
      rw [evalTail_append, hv, hu]
    _ = evalTail I (fun k => θ (Fj k)) (u ++ v) :=
      evalTail_compatible θ hone hstep (u ++ v)
    _ = I.mul (evalTail I (fun k => θ (Fj k)) v)
        (evalTail I (fun k => θ (Fj k)) u) := evalTail_append I _ u v
    _ = I.mul (θ x) (θ y) := by
      rw [← evalTail_compatible θ hone hstep v, hv,
        ← evalTail_compatible θ hone hstep u, hu]

/-! ## The short separating-word argument -/

private def separatingWord (_i j : Fin r) (F : Fin (d j) → SignedWord a)
    (t : Fin (d j)) (k : Fin a) : SignedWord a :=
  F t ++ [(k, true)] ++ CosetWords.inverse (F ((T j).mul t (π j (S k))))

private theorem separatingWord_letter
    (_ep : ∀ i, Epi G (T i) (π i)) (j : Fin r) (k : Fin a) :
    π j (evalWord G S [(k, true)]) = π j (S k) := by
  rw [CosetWords.eval_single]
  rfl

private theorem separatingWord_kernel
    (ep : ∀ i, Epi G (T i) (π i)) {i j : Fin r}
    {F : Fin (d j) → SignedWord a}
    (hF : ∀ t, π j (evalWord G S (F t)) = t) (t : Fin (d j)) (k : Fin a) :
    π j (evalWord G S (separatingWord (T := T) (π := π) (S := S) i j F t k)) = (T j).one := by
  unfold separatingWord
  rw [CosetWords.eval_append, CosetWords.eval_append, CosetWords.eval_inverse,
    (ep j).map_mul, (ep j).inv, (ep j).map_mul,
    separatingWord_letter ep j k]
  rw [hF t, hF ((T j).mul t (π j (S k))), (T j).mul_inv]

private theorem separatingWord_map
    (ep : ∀ i, Epi G (T i) (π i)) {i j : Fin r}
    {F : Fin (d j) → SignedWord a} (t : Fin (d j)) (k : Fin a) :
    π i (evalWord G S (separatingWord (T := T) (π := π) (S := S) i j F t k)) =
      (T i).mul
        ((T i).mul (π i (evalWord G S (F t))) (π i (S k)))
        ((T i).inv (π i (evalWord G S
          (F ((T j).mul t (π j (S k))))))) := by
  unfold separatingWord
  rw [CosetWords.eval_append, CosetWords.eval_append, CosetWords.eval_inverse,
    (ep i).map_mul, (ep i).inv, (ep i).map_mul,
    separatingWord_letter ep i k]

private theorem separatingWord_length
    {i j : Fin r} {F : Fin (d j) → SignedWord a}
    (hF : ∀ t, (F t).length ≤ D) (t : Fin (d j)) (k : Fin a) :
    (separatingWord (T := T) (π := π) (S := S) i j F t k).length ≤ 2 * D + 1 := by
  unfold separatingWord
  rw [List.length_append, List.length_append, CosetWords.inverse_length]
  let next := (T j).mul t (π j (S k))
  change (F t).length + 1 + (F next).length ≤ 2 * D + 1
  have h : (F t).length + 1 + (F next).length ≤ D + 1 + D :=
    Nat.add_le_add (Nat.add_le_add_right (hF t) 1) (hF next)
  exact Nat.le_trans h (Nat.le_of_eq (by
    calc
      D + 1 + D = D + (1 + D) := Nat.add_assoc D 1 D
      _ = D + (D + 1) := by rw [Nat.add_comm 1 D]
      _ = (D + D) + 1 := (Nat.add_assoc D D 1).symm
      _ = 2 * D + 1 := by rw [Nat.two_mul]))

theorem short_separating_word
    (hs : ∀ i, NonabelianSimple (T i)) (ep : ∀ i, Epi G (T i) (π i))
    (hD : ShortFactors (T := T) π S D)
    (hind : IndependentLists (T := T) π S) {i j : Fin r} (hij : i ≠ j) :
    ∃ w : SignedWord a, w.length ≤ 2 * D + 1 ∧
      π j (evalWord G S w) = (T j).one ∧
      π i (evalWord G S w) ≠ (T i).one := by
  obtain ⟨F0, hF0⟩ := CosetWords.finite_selection
    (fun (t : Fin (d j)) (w : SignedWord a) =>
      w.length ≤ D ∧ π j (evalWord G S w) = t)
    (fun t => shortLift ep hD j t)
  let F : Fin (d j) → SignedWord a := fun t =>
    if t = (T j).one then [] else F0 t
  have hF : ∀ t, (F t).length ≤ D ∧ π j (evalWord G S (F t)) = t := by
    intro t
    by_cases ht : t = (T j).one
    · have hnil : F t = [] := by
        unfold F
        rw [ht]
        exact ite_eq_left rfl
      rw [hnil]
      exact ⟨Nat.zero_le D, by rw [ht]; exact (ep j).one⟩
    · rw [show F t = F0 t from ite_eq_right ht]
      exact hF0 t
  let W := separatingWord (T := T) (π := π) (S := S) i j F
  let P : Fin (d j) → Prop := fun t =>
    ∃ k : Fin a, π i (evalWord G S (W t k)) ≠ (T i).one
  let hdec : Decidable (∃ t, P t) :=
    CosetWords.anyFin P (fun t =>
      CosetWords.anyFin (fun k : Fin a => π i (evalWord G S (W t k)) ≠ (T i).one)
        (fun k => inferInstance))
  by_cases hex : ∃ t, P t
  · obtain ⟨t, k, hk⟩ := hex
    refine ⟨W t k, separatingWord_length (fun u => (hF u).1) t k,
      separatingWord_kernel ep (fun u => (hF u).2) t k, hk⟩
  · exfalso
    let θ : Fin (d j) → Fin (d i) := fun t => π i (evalWord G S (F t))
    have hone : θ (T j).one = (T i).one := by
      change π i (evalWord G S (F (T j).one)) = (T i).one
      have hnil : F (T j).one = [] := by unfold F; rw [ite_eq_left rfl]
      rw [hnil]
      exact (ep i).one
    have hstep : ∀ t k,
        θ ((T j).mul t (π j (S k))) =
          (T i).mul (θ t) (θ (π j (S k))) := by
      intro t k
      have hz : π i (evalWord G S (W t k)) = (T i).one := by
        by_cases hz : π i (evalWord G S (W t k)) = (T i).one
        · exact hz
        · exact False.elim (hex ⟨t, k, hz⟩)
      have hzero : (T i).mul
          ((T i).mul (θ t) (π i (S k)))
          ((T i).inv (θ ((T j).mul t (π j (S k))))) = (T i).one := by
        rw [← separatingWord_map ep t k]
        exact hz
      have hletter : θ (π j (S k)) = π i (S k) := by
        have hz1 : π i (evalWord G S (W (T j).one k)) = (T i).one := by
          by_cases hz1 : π i (evalWord G S (W (T j).one k)) = (T i).one
          · exact hz1
          · exact False.elim (hex ⟨(T j).one, k, hz1⟩)
        have hzero1 : (T i).mul
            ((T i).mul (π i (evalWord G S (F (T j).one))) (π i (S k)))
            ((T i).inv (π i (evalWord G S
              (F ((T j).mul (T j).one (π j (S k))))))) = (T i).one := by
          exact (separatingWord_map ep (T j).one k).symm.trans hz1
        calc
          θ (π j (S k)) = θ ((T j).mul (T j).one (π j (S k))) :=
            congrArg θ ((T j).one_mul _).symm
          _ = (T i).mul (θ (T j).one) (π i (S k)) :=
            ((ratio_one (T i) _ _).mp hzero1).symm
          _ = π i (S k) := by rw [hone, (T i).one_mul]
      exact (((ratio_one (T i) _ _).mp hzero).symm).trans
        (congrArg (fun z => (T i).mul (θ t) z) hletter.symm)
    have hletters : ∀ k, θ (π j (S k)) = π i (S k) := by
      intro k
      have hz1 : π i (evalWord G S (W (T j).one k)) = (T i).one := by
        by_cases hz1 : π i (evalWord G S (W (T j).one k)) = (T i).one
        · exact hz1
        · exact False.elim (hex ⟨(T j).one, k, hz1⟩)
      have hzero1 : (T i).mul
          ((T i).mul (π i (evalWord G S (F (T j).one))) (π i (S k)))
          ((T i).inv (π i (evalWord G S
            (F ((T j).mul (T j).one (π j (S k))))))) = (T i).one :=
        (separatingWord_map ep (T j).one k).symm.trans hz1
      calc
        θ (π j (S k)) = θ ((T j).mul (T j).one (π j (S k))) :=
          congrArg θ ((T j).one_mul _).symm
        _ = (T i).mul (θ (T j).one) (π i (S k)) :=
          ((ratio_one (T i) _ _).mp hzero1).symm
        _ = π i (S k) := by rw [hone, (T i).one_mul]
    have hmul : ∀ x y, θ ((T j).mul x y) = (T i).mul (θ x) (θ y) :=
      evalTail_mul_of_compatible θ hone hstep (hD j).1
    have hinv : ∀ x, θ ((T j).inv x) = (T i).inv (θ x) := by
      intro x
      have hp : (T i).mul (θ x) (θ ((T j).inv x)) = (T i).one := by
        rw [← hmul, (T j).mul_inv, hone]
      exact (inv_eq_of_mul_eq_one (T i) hp).symm
    have hinj : ∀ x y, θ x = θ y → x = y := by
      intro x y hxy
      by_cases hne : x = y
      · exact hne
      · exfalso
        have hn : Normal (T j) (Kernel (T i) θ) := by
          apply normal_of_closed
          · refine ⟨hone, ?_, ?_⟩
            · intro u v hu hv
              change θ ((T j).mul u v) = (T i).one
              rw [hmul, hu, hv, (T i).one_mul]
            · intro u hu
              change θ ((T j).inv u) = (T i).one
              rw [hinv, hu, inv_one]
          · intro g u hu
            change θ ((T j).mul ((T j).mul g u) ((T j).inv g)) = (T i).one
            rw [hmul, hmul, hinv, hu, (T i).mul_one, (T i).mul_inv]
        have hratio : Kernel (T i) θ ((T j).mul x ((T j).inv y)) := by
          change θ ((T j).mul x ((T j).inv y)) = (T i).one
          rw [hmul, hinv, hxy, (T i).mul_inv]
        have hrne : (T j).mul x ((T j).inv y) ≠ (T j).one := by
          intro he
          exact hne ((ratio_one (T j) x y).mp he)
        have hall : ∀ z : Fin (d j), Kernel (T i) θ z :=
          (hs j).2 _ hn ⟨(T j).mul x ((T j).inv y), hratio, hrne⟩
        have hz : ∀ z : Fin (d i), z = (T i).one := by
          intro z
          obtain ⟨w, hw⟩ := (hD i).1 z
          have heval : ∀ v : SignedWord a,
              (∀ k, π i (S k) = (T i).one) →
                evalWord (T i) (fun k => π i (S k)) v = (T i).one := by
            intro v hFi
            induction v with
            | nil => rfl
            | cons l v ih =>
                obtain ⟨k, s⟩ := l
                have hk := hFi k
                cases s with
                | true =>
                    change (T i).mul (π i (S k)) (evalWord (T i) (fun k => π i (S k)) v) =
                      (T i).one
                    rw [hk, ih, (T i).one_mul]
                | false =>
                    change (T i).mul ((T i).inv (π i (S k)))
                      (evalWord (T i) (fun k => π i (S k)) v) = (T i).one
                    rw [hk, inv_one, ih, (T i).one_mul]
          refine hw.symm.trans (heval w (fun k => ?_))
          rw [← hletters k]
          exact hall (π j (S k))
        obtain ⟨p, q, hpq⟩ := (hs i).1
        exact hpq (by rw [hz p, hz q])
    exact hind j i (Ne.symm hij) ⟨θ, hmul, hinj, hletters⟩
/-! ## Width, isolation and assembly -/

/-- Lemma 3.4, with the external normal-subset width theorem as an explicit
input exactly as in the paper. -/
theorem class_width {m : Nat} {Q : FinGroup m}
    (hs : NonabelianSimple Q) {x : Fin m} (hx : x ≠ Q.one)
    {C : Nat} (hW : NormalSubsetWidth Q C) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ C * DyadicCalendar.ceilLog m ∧
      PowerEquals Q (ConjClass Q x) k :=
  class_width_from_normal_subset_width hs hx hW

private theorem listProd_eq {m : Nat} (Q : FinGroup m) :
    ∀ xs : List (Fin m), PureLabel.lprod Q xs = listProd Q xs
  | [] => rfl
  | x :: xs => by
      change Q.mul x (PureLabel.lprod Q xs) = Q.mul x (listProd Q xs)
      rw [listProd_eq Q xs]

private theorem conjWidth_of_class_mem {m : Nat} (Q : FinGroup m)
    (γ : Fin m) (M : Nat)
    (hd : ∀ σ, ∃ xs : List (Fin m), xs.length ≤ M ∧
      (∀ z, z ∈ xs → ConjClass Q γ z) ∧ listProd Q xs = σ) :
    PureLabel.ConjWidth Q γ M := by
  intro σ
  obtain ⟨xs, hlen, hxs, hprod⟩ := hd σ
  refine ⟨xs, hlen, ?_, by rw [listProd_eq]; exact hprod⟩
  intro z hz
  obtain ⟨g, hg⟩ := hxs z hz
  exact ⟨g, Or.inl hg.symm⟩

private theorem kernelCost_unit {b : Nat} (w : SignedWord b) :
    KernelTests.cost (fun _ : Fin b => (1 : Nat)) w = w.length := by
  induction w with
  | nil => rfl
  | cons l w ih =>
      change 1 + KernelTests.cost (fun _ : Fin b => (1 : Nat)) w = (l :: w).length
      rw [ih, List.length_cons, Nat.add_comm]

private theorem lift_le_wide (ep : ∀ i, Epi G (T i) (π i))
    (hD : ShortFactors (T := T) π S D) (i : Fin r) (σ : Fin (d i)) :
    ∃ w : SignedWord a, π i (evalWord G S w) = σ ∧
      KernelTests.cost (fun _ : Fin a => (1 : Nat)) w ≤ 2 * D + 2 := by
  obtain ⟨w, hw, he⟩ := shortLift ep hD i σ
  refine ⟨w, he, ?_⟩
  rw [kernelCost_unit, Nat.two_mul]
  exact Nat.le_trans hw (Nat.le_trans (Nat.le_add_right D D) (Nat.le_add_right (D + D) 2))

theorem isolate_simple_coordinate
    (hs : ∀ i, NonabelianSimple (T i)) (ep : ∀ i, Epi G (T i) (π i))
    (hr : 0 < r) (hD : ShortFactors (T := T) π S D)
    (hind : IndependentLists (T := T) π S) (i : Fin r) :
    ∃ w : SignedWord a,
      OffCoordinate (T := T) π i (evalWord G S w) ∧
      π i (evalWord G S w) ≠ (T i).one ∧
      w.length ≤ 10 * r ^ 2 * (2 * D + 2) := by
  let N : Fin r → Fin n → Prop := fun j =>
    if j = i then Whole else Kernel (T j) (π j)
  have hnormal : ∀ j, Normal G (N j) := by
    intro j
    change Normal G (if j = i then Whole else Kernel (T j) (π j))
    by_cases hji : j = i
    · rw [ite_eq_left hji]
      exact whole_normal G
    · rw [ite_eq_right hji]
      exact (ep j).ker
  obtain ⟨a0, b0, hab⟩ := (hs i).1
  have ha0 : a0 ≠ (T i).one := by
    intro he
    rw [he, (T i).one_mul, (T i).mul_one] at hab
    exact hab rfl
  have hwitness : ∀ j : Fin r, ∃ w : SignedWord a,
      N j (evalWord G S w) ∧ π i (evalWord G S w) ≠ (T i).one ∧
        KernelTests.cost (fun _ : Fin a => (1 : Nat)) w ≤ 2 * D + 2 := by
    intro j
    by_cases hji : j = i
    · subst j
      obtain ⟨w, hw, he⟩ := lift_le_wide ep hD i a0
      refine ⟨w, ?_, by rw [hw]; exact ha0, he⟩
      change (if i = i then Whole else Kernel (T i) (π i)) (evalWord G S w)
      rw [ite_eq_left rfl]
      trivial
    · obtain ⟨w, hwlen, hker, hne⟩ :=
        short_separating_word hs ep hD hind (Ne.symm hji)
      refine ⟨w, ?_, hne, ?_⟩
      · change (if j = i then Whole else Kernel (T j) (π j)) _
        rw [ite_eq_right hji]
        exact hker
      · rw [kernelCost_unit]
        exact Nat.le_trans hwlen (Nat.le_succ _)
  have hdet : KernelTests.Detected G (T i) (π i) N S
      (fun _ : Fin a => (1 : Nat)) (2 * D + 2) :=
    { positive := hr
      projection := (ep i).map_mul
      simple := hs i
      normal := hnormal
      witness := hwitness
      lift := fun σ => lift_le_wide ep hD i σ }
  obtain ⟨w, hN, hne, hw⟩ := KernelTests.kernel_tree_nat hdet
  refine ⟨w, ?_, hne, ?_⟩
  · intro j hji
    have hn := hN j
    change (if j = i then Whole else Kernel (T j) (π j)) (evalWord G S w) at hn
    rw [ite_eq_right hji] at hn
    exact hn
  · rw [← kernelCost_unit]
    exact hw
private theorem tree_width_dominates (hr : 0 < r) (D : Nat) :
    D ≤ 10 * r ^ 2 * (2 * D + 2) := by
  let q := 2 * D + 2
  have hD : D ≤ q := by
    change D ≤ 2 * D + 2
    rw [Nat.two_mul]
    exact Nat.le_trans (Nat.le_add_right D D) (Nat.le_add_right (D + D) 2)
  have hpow : 1 ≤ r ^ 2 := Nat.succ_le_of_lt (Nat.pow_pos hr)
  have hcom : r ^ 2 * q ≤ 10 * r ^ 2 * q := by
    have hsmall : r ^ 2 ≤ 10 * r ^ 2 := by
      have h := Nat.mul_le_mul_left (r ^ 2) (by decide : 1 ≤ 10)
      rw [Nat.mul_one] at h
      exact Nat.le_trans h (Nat.le_of_eq (Nat.mul_comm (r ^ 2) 10))
    exact Nat.mul_le_mul_right q hsmall
  have hmid : q ≤ r ^ 2 * q := by
    have h := Nat.mul_le_mul_right q hpow
    rw [Nat.one_mul] at h
    exact h
  exact Nat.le_trans hD (Nat.le_trans hmid hcom)

private theorem width_at_log_bound (hs : ∀ i, NonabelianSimple (T i))
    (C L : Nat) (hW : ∀ i, NormalSubsetWidth (T i) C)
    (hlog : ∀ i, DyadicCalendar.ceilLog (d i) ≤ L) (i : Fin r) :
    ∀ γ : Fin (d i), γ ≠ (T i).one → PureLabel.ConjWidth (T i) γ (C * L) := by
  intro γ hγ
  obtain ⟨m, _, hm, hp⟩ := class_width (hs i) hγ (hW i)
  have hi := conjWidth_of_class_mem (T i) γ m
    (fun σ => by
      obtain ⟨xs, hlen, hmem, heq⟩ := hp σ
      exact ⟨xs, Nat.le_of_eq hlen, hmem, heq⟩)
  intro σ
  obtain ⟨xs, hlen, hmem, heq⟩ := hi σ
  refine ⟨xs, ?_, hmem, heq⟩
  exact Nat.le_trans hlen (Nat.le_trans hm (Nat.mul_le_mul_left C (hlog i)))

private theorem realize_simple_coordinate
    (hs : ∀ i, NonabelianSimple (T i)) (ep : ∀ i, Epi G (T i) (π i))
    (hr : 0 < r) (hD : ShortFactors (T := T) π S D)
    (hind : IndependentLists (T := T) π S)
    (C L : Nat) (hW : ∀ i, NormalSubsetWidth (T i) C)
    (hlog : ∀ i, DyadicCalendar.ceilLog (d i) ≤ L) (i : Fin r) (σ : Fin (d i)) :
    ∃ y : SignedWord a,
      OffCoordinate (T := T) π i (evalWord G S y) ∧
      π i (evalWord G S y) = σ ∧
      y.length ≤ 6 * (10 * r ^ 2 * (2 * D + 2)) * (C * L) := by
  obtain ⟨x, hxN, hxne, hxlen⟩ := isolate_simple_coordinate hs ep hr hD hind i
  have hlift : ∀ z : Fin (d i), ∃ g : SignedWord a,
      π i (evalWord G S g) = z ∧ g.length ≤ 10 * r ^ 2 * (2 * D + 2) := by
    intro z
    obtain ⟨g, hg, he⟩ := shortLift ep hD i z
    exact ⟨g, he, Nat.le_trans hg (tree_width_dominates hr D)⟩
  exact PureLabel.pure_label (hs i) (ep i) (offCoordinate_normal ep i)
    ⟨x, hxN, hxne, hxlen⟩ hlift (width_at_log_bound hs C L hW hlog i) σ

private theorem assemble_coordinates
    (ep : ∀ i, Epi G (T i) (π i))
    (pw : Fin r → SignedWord a) (B : Nat) (g : Fin n)
    (hN : ∀ i j, j ≠ i → π j (evalWord G S (pw i)) = (T j).one)
    (hval : ∀ i, π i (evalWord G S (pw i)) = π i g)
    (hlen : ∀ i, (pw i).length ≤ B) :
    ∃ y : SignedWord a, y.length ≤ r * B ∧
      ∀ i, π i (evalWord G S y) = π i g := by
  suffices result : ∀ k, k ≤ r → ∃ y : SignedWord a, y.length ≤ k * B ∧
      ∀ i, (i.val < k → π i (evalWord G S y) = π i g) ∧
        (k ≤ i.val → π i (evalWord G S y) = (T i).one) by
    obtain ⟨y, hy, he⟩ := result r (Nat.le_refl r)
    exact ⟨y, hy, fun i => (he i).1 i.isLt⟩
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨[], Nat.zero_le _, ?_⟩
      intro i
      exact ⟨fun h => False.elim (Nat.not_lt_zero _ h),
        fun _ => (ep i).one⟩
  | succ k ih =>
      intro hk
      let i : Fin r := ⟨k, hk⟩
      obtain ⟨y, hylen, hy⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨y ++ pw i, ?_, ?_⟩
      · rw [List.length_append, Nat.succ_mul]
        exact Nat.add_le_add hylen (hlen i)
      · intro j
        rw [CosetWords.eval_append, (ep j).map_mul]
        constructor
        · intro hjk
          have hle : j.val ≤ k := Nat.le_of_lt_succ hjk
          cases Nat.eq_or_lt_of_le hle with
          | inl he =>
              have je : j = i := Fin.ext he
              subst j
              rw [(hy i).2 (Nat.le_refl k), hval i, (T i).one_mul]
          | inr hlt =>
              have hne : j ≠ i := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
              rw [(hy j).1 hlt, hN i j hne, (T j).mul_one]
        · intro hjk
          have hne : j ≠ i := fun h => Nat.ne_of_gt hjk (congrArg Fin.val h)
          rw [(hy j).2 (Nat.le_of_succ_le hjk), hN i j hne, (T j).one_mul]

/-- Simultaneously realize all coordinates modulo their common kernel.
No faithfulness of the joint representation is needed for this step. -/
theorem direct_product_coordinates
    (hs : ∀ i, NonabelianSimple (T i)) (ep : ∀ i, Epi G (T i) (π i))
    (hr : 0 < r) (hD : ShortFactors (T := T) π S D)
    (hind : IndependentLists (T := T) π S)
    (C L : Nat) (hW : ∀ i, NormalSubsetWidth (T i) C)
    (hlog : ∀ i, DyadicCalendar.ceilLog (d i) ≤ L) :
    ∀ g, ∃ y : SignedWord a, y.length ≤ r * (6 * (10 * r ^ 2 * (2 * D + 2)) * (C * L)) ∧
      ∀ i, π i (evalWord G S y) = π i g := by
  intro g
  let B := 6 * (10 * r ^ 2 * (2 * D + 2)) * (C * L)
  let P : Fin r → SignedWord a → Prop := fun i y =>
    OffCoordinate (T := T) π i (evalWord G S y) ∧
    π i (evalWord G S y) = π i g ∧ y.length ≤ B
  have hP : ∀ i, ∃ y, P i y := by
    intro i
    exact realize_simple_coordinate hs ep hr hD hind C L hW hlog i (π i g)
  obtain ⟨pw, hpw⟩ := CosetWords.finite_selection P hP
  exact assemble_coordinates ep pw B g
    (fun i j hji => (hpw i).1 j hji)
    (fun i => (hpw i).2.1) (fun i => (hpw i).2.2)

/-- Lemma 3.5, short words in an independent direct product.  The explicit
integer logarithm bound `ceilLog (d i) ≤ L` replaces `max_i lb |T_i|`. -/
theorem direct_product_diameter
    (hs : ∀ i, NonabelianSimple (T i)) (ep : ∀ i, Epi G (T i) (π i))
    (hr : 0 < r) (hD : ShortFactors (T := T) π S D)
    (hfaith : ∀ x, jointKernel T π x → x = G.one)
    (hind : IndependentLists (T := T) π S)
    (C L : Nat) (hW : ∀ i, NormalSubsetWidth (T i) C)
    (hlog : ∀ i, DyadicCalendar.ceilLog (d i) ≤ L) :
    SignedDiameterLe G S (r * (6 * (10 * r ^ 2 * (2 * D + 2)) * (C * L))) := by
  intro g
  obtain ⟨y, hylen, hy⟩ := direct_product_coordinates hs ep hr hD hind C L hW hlog g
  have hk : jointKernel T π (G.mul (evalWord G S y) (G.inv g)) :=
    (joint_fibers ep (evalWord G S y) g).mp hy
  have heq : evalWord G S y = g:=
    (ratio_one G (evalWord G S y) g).mp (hfaith _ hk)
  exact ⟨y, hylen, heq⟩
/-! ## Retaining one coordinate per kernel (3.6) -/

private theorem isomorphism_intertwines
    (ep : ∀ i, Epi G (T i) (π i)) (_hD : ShortFactors (T := T) π S D)
    (hgen : CosetWords.SignedGenerates G S) (i j : Fin r) (θ : Fin (d i) → Fin (d j))
    (hmul : ∀ x y, θ ((T i).mul x y) = (T j).mul (θ x) (θ y))
    (hletters : ∀ k, θ (π i (S k)) = π j (S k)) : ∀ x, θ (π i x) = π j x := by
  intro x
  obtain ⟨w, hw⟩ := hgen x
  calc
    θ (π i x) = θ (π i (evalWord G S w)) := congrArg θ (congrArg (π i) hw.symm)
    _ = θ (evalWord (T i) (fun k => π i (S k)) w) :=
      congrArg θ (PureLabel.evalWord_map (ep i) S w).symm
    _ = evalWord (T j) (fun k => π j (S k)) w :=
      CosetWords.map_eval (T i) (T j) θ hmul _ _ hletters w
    _ = π j (evalWord G S w) := PureLabel.evalWord_map (ep j) S w
    _ = π j x := congrArg (π j) hw
theorem independence_of_distinct_kernels
    (ep : ∀ i, Epi G (T i) (π i)) (hD : ShortFactors (T := T) π S D)
    (hsep : DistinctKernels T π) (hgen : CosetWords.SignedGenerates G S) : IndependentLists (T := T) π S := by
  intro i j hij him
  obtain ⟨θ, hmul, hinj, hletters⟩ := him
  apply hsep i j hij
  have hinter := isomorphism_intertwines ep hD hgen i j θ hmul hletters
  intro x
  exact SWP.intertwine_kernel_eq G (T i) (T j) (π i) (π j)
    (ep i).map_mul (ep j).map_mul θ hinj hinter x

/-- Corollary 3.6: after retaining one epimorphism per distinct kernel, the
same independent-product diameter bound applies to the joint representation.
The displayed `ShortFactors` captures signed diameter in `π_i(X)`, as in the
paper. -/
theorem retained_kernel_diameter
    (hs : ∀ i, NonabelianSimple (T i)) (ep : ∀ i, Epi G (T i) (π i))
    (hr : 0 < r) (hD : ShortFactors (T := T) π S D)
    (hfaith : ∀ x, jointKernel T π x → x = G.one)
    (hsep : DistinctKernels T π) (hgen : CosetWords.SignedGenerates G S)
    (C L : Nat) (hW : ∀ i, NormalSubsetWidth (T i) C)
    (hlog : ∀ i, DyadicCalendar.ceilLog (d i) ≤ L) :
    SignedDiameterLe G S (r * (6 * (10 * r ^ 2 * (2 * D + 2)) * (C * L))) :=
  direct_product_diameter hs ep hr hD hfaith
    (independence_of_distinct_kernels ep hD hsep hgen) C L hW hlog

/-- Lemma 3.8: the actual signed-word realization of depth-bounded Boolean
computations, with prices for input bits and constants.  The Ore commutator
property is the external input used for AND gates. -/
theorem boolean_tests_with_constants {m b : Nat} {Q : FinGroup m}
    (Allowed : BooleanWord.Assignment m b → Prop)
    (circuit : BooleanWord.Circuit m b) (u : Nat)
    (hOre : BooleanWord.CommutatorProperty Q)
    (hConst : BooleanWord.RealizableConstants Q Allowed u)
    (hInput : circuit.InputCost Q Allowed u) :
    BooleanWord.RealizableBit Q Allowed circuit.eval (4 ^ circuit.depth * u) :=
  BooleanWord.circuit_realizable Q Allowed circuit u hOre hConst hInput

end SWP.DirectProducts
