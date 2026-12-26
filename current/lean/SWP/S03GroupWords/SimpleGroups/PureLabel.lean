import SWP.S03GroupWords.Schreier.Quotients
import SWP.S03GroupWords.SimpleGroups.ClassWidth

/-! # Isolating one coordinate in a direct product (Lemma 3.5)

For the chosen coordinate, take a normal subgroup N in the common group
and a word of length at most w in N with nontrivial image. A commutator
with a short lift gives a nontrivial image γ at cost at most 4w. Conjugating
this commutator by a second short lift costs at most 6w in total. If every
target is a product of at most m conjugates of γ or their inverses, it has
a lift in N of length at most 6wm. In the application, N is the intersection
of the kernels of the other projections.
-/

namespace SWP.PureLabel

open SWP.PositiveWalk SWP SWP.SimpleQuotients SWP.CosetWords

variable {n t a : Nat} {G : FinGroup n} {T : FinGroup t} {π : Fin n → Fin t} {S : Fin a → Fin n}

/-! ## Conjugation width -/

/-- `z` is a conjugate of `γ` or the inverse of a conjugate of `γ`. -/
def ConjOrInv (T : FinGroup t) (γ z : Fin t) : Prop :=
  ∃ h : Fin t, z = conjugate T h γ ∨ z = T.inv (conjugate T h γ)

/-- Ordered product of a list of group elements. -/
def lprod (T : FinGroup t) : List (Fin t) → Fin t
  | [] => T.one
  | z :: zs => T.mul z (lprod T zs)

/-- Conjugation width: every element is an ordered product of at most
`m` conjugates of `γ` or inverses of conjugates. -/
def ConjWidth (T : FinGroup t) (γ : Fin t) (m : Nat) : Prop :=
  ∀ σ : Fin t, ∃ xs : List (Fin t),
    xs.length ≤ m ∧ (∀ z, z ∈ xs → ConjOrInv T γ z) ∧ lprod T xs = σ

/-! ## Small group-theoretic helpers -/

/-- A nonidentity element of a nonabelian simple group fails to commute
with some element.  Constructive finite search; the centre is a normal
subgroup. -/
theorem exists_noncommuting_of_simple {U : FinGroup t}
    (hs : NonabelianSimple U) {a : Fin t} (ha : a ≠ U.one) :
    ∃ b : Fin t, U.mul a b ≠ U.mul b a := by
  let hdec : Decidable (∃ b : Fin t, U.mul a b ≠ U.mul b a) :=
    CosetWords.anyFin (fun b : Fin t => U.mul a b ≠ U.mul b a)
      (fun b => inferInstance)
  by_cases h : ∃ b : Fin t, U.mul a b ≠ U.mul b a
  · exact h
  · exfalso
    have haC : SWP.Center U a := by
      intro b
      by_cases e : U.mul a b = U.mul b a
      · exact e
      · exact False.elim (h ⟨b, e⟩)
    have hC : ∀ z : Fin t, SWP.Center U z :=
      hs.2 (SWP.Center U) (SWP.center_normal U) ⟨a, haC, ha⟩
    obtain ⟨p, q, hpq⟩ := hs.1
    exact hpq (hC p q)

/-- Multiplicative maps commute with signed-word evaluation. -/
theorem evalWord_map (ep : Epi G T π) (S : Fin a → Fin n) :
    ∀ w : SignedWord a,
      evalWord T (fun k => π (S k)) w = π (evalWord G S w) := by
  intro w
  induction w with
  | nil =>
      change T.one = π G.one
      exact (ep.one).symm
  | cons l w ih =>
      have hletter : evalLetter T (fun k => π (S k)) l =
          π (evalLetter G S l) := by
        obtain ⟨k, s⟩ := l
        cases s with
        | false =>
            change T.inv (π (S k)) = π (G.inv (S k))
            exact (ep.inv (S k)).symm
        | true => rfl
      rw [evalWord_cons, evalWord_cons, hletter, ih,
        ep.map_mul (evalLetter G S l) (evalWord G S w)]

private theorem four_mul_expand (w : Nat) : w + w + w + w = 4 * w := by
  have e2 : w + w = 2 * w := (Nat.two_mul w).symm
  have e3 : 3 * w = 2 * w + w := Nat.succ_mul 2 w
  have e4 : 4 * w = 3 * w + w := Nat.succ_mul 3 w
  calc w + w + w + w = (w + w) + w + w := rfl
    _ = 2 * w + w + w := by rw [e2]
    _ = 3 * w + w := by rw [← e3]
    _ = 4 * w := by rw [← e4]

private theorem mul_six_expand (w : Nat) : w + 4 * w + w = 6 * w := by
  have e1 : 4 * w + w = 5 * w := (Nat.succ_mul 4 w).symm
  have e2 : w + 5 * w = 6 * w := by
    rw [Nat.add_comm w (5 * w), ← Nat.succ_mul 5 w]
  rw [Nat.add_assoc, e1, e2]

/-- Realize a prescribed value in the chosen quotient while staying inside N. -/
theorem pure_label
    (hs : NonabelianSimple T) (ep : Epi G T π)
    {N : Fin n → Prop} (hN : Normal G N) {w m : Nat}
    (hdet : ∃ x : SignedWord a,
      N (evalWord G S x) ∧ π (evalWord G S x) ≠ T.one ∧ x.length ≤ w)
    (hlift : ∀ σ : Fin t, ∃ g : SignedWord a,
      π (evalWord G S g) = σ ∧ g.length ≤ w)
    (hwidth : ∀ γ : Fin t, γ ≠ T.one → ConjWidth T γ m) :
    ∀ σ : Fin t, ∃ y : SignedWord a,
      N (evalWord G S y) ∧ π (evalWord G S y) = σ ∧
      y.length ≤ 6 * w * m := by
  obtain ⟨x0, hx0N, hx0ne, hx0len⟩ := hdet
  let X := evalWord G S x0
  let σ0 := π X
  obtain ⟨τ, hτ⟩ := exists_noncommuting_of_simple hs hx0ne
  obtain ⟨g, hgπ, hglen⟩ := hlift τ
  let Y := evalWord G S g
  let c : SignedWord a := ((x0 ++ g) ++ inverse x0) ++ inverse g
  have hcval : evalWord G S c = comm G X Y := by
    unfold c
    rw [eval_append, eval_append, eval_append, eval_inverse, eval_inverse]
    rfl
  have hcN : N (evalWord G S c) := by
    rw [hcval, comm_alt]
    exact hN.1.2.1 X (conjugate G Y (G.inv X)) hx0N
      ((hN.2 Y (G.inv X)).mpr (hN.1.2.2 X hx0N))
  let γ : Fin t := comm T σ0 τ
  have hcπ : π (evalWord G S c) = γ := by
    rw [hcval]
    change π (comm G X Y) = comm T σ0 τ
    rw [ep.comm X Y, hgπ]
  have hγne : γ ≠ T.one := by
    intro e
    exact hτ ((comm_one T σ0 τ).mp e)
  have hclen : c.length ≤ 4 * w := by
    change (((x0 ++ g) ++ inverse x0) ++ inverse g).length ≤ 4 * w
    rw [List.length_append, List.length_append, List.length_append,
      CosetWords.inverse_length, CosetWords.inverse_length]
    have h1 : x0.length + g.length + x0.length + g.length ≤
        w + w + w + w := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hx0len hglen) hx0len) hglen
    rw [four_mul_expand w] at h1
    exact h1
  have hmk : ∀ z : Fin t, ConjOrInv T γ z →
      ∃ p : SignedWord a,
        N (evalWord G S p) ∧
        π (evalWord G S p) = z ∧
        p.length ≤ 6 * w := by
    intro z hz
    obtain ⟨h, hzcase⟩ := hz
    obtain ⟨u, huπ, hulen⟩ := hlift h
    let p : SignedWord a := (u ++ c) ++ inverse u
    have hpval : evalWord G S p =
        conjugate G (evalWord G S u) (evalWord G S c) := by
      unfold p
      rw [eval_append, eval_append, eval_inverse]
      rfl
    have hpN : N (evalWord G S p) := by
      rw [hpval]
      exact (hN.2 (evalWord G S u) (evalWord G S c)).mpr hcN
    have hpπ : π (evalWord G S p) = conjugate T h γ := by
      rw [hpval, ep.conj, huπ, hcπ]
    have hplen : p.length ≤ 6 * w := by
      change ((u ++ c) ++ inverse u).length ≤ 6 * w
      rw [List.length_append, List.length_append, CosetWords.inverse_length]
      have h1 : u.length + c.length + u.length ≤ w + 4 * w + w :=
        Nat.add_le_add (Nat.add_le_add hulen hclen) hulen
      rw [mul_six_expand w] at h1
      exact h1
    rcases hzcase with e | e
    · refine ⟨p, hpN, ?_, hplen⟩
      rw [hpπ, e]
    · refine ⟨inverse p, ?_, ?_, ?_⟩
      · rw [eval_inverse]
        exact hN.1.2.2 _ hpN
      · rw [eval_inverse, ep.inv, hpπ, e]
      · rw [CosetWords.inverse_length]
        exact hplen
  -- assemble a word for a list of conjugates of γ
  have build : ∀ (xs : List (Fin t)),
      (∀ z, z ∈ xs → ConjOrInv T γ z) →
      ∃ y : SignedWord a,
        N (evalWord G S y) ∧
        π (evalWord G S y) = lprod T xs ∧
        y.length ≤ xs.length * (6 * w) := by
    intro xs
    induction xs with
    | nil =>
        intro _
        refine ⟨[], hN.1.1, ?_, ?_⟩
        · change π G.one = T.one
          exact ep.one
        · exact Nat.zero_le _
    | cons z zs ih =>
        intro hxs
        obtain ⟨pz, hpzN, hpzπ, hpzlen⟩ := hmk z (hxs z (List.Mem.head zs))
        obtain ⟨yt, hytN, hytπ, hytlen⟩ :=
          ih (fun z' hz' => hxs z' (List.Mem.tail z hz'))
        refine ⟨pz ++ yt, ?_, ?_, ?_⟩
        · rw [eval_append]
          exact hN.1.2.1 _ _ hpzN hytN
        · rw [eval_append, ep.map_mul, hpzπ, hytπ]
          rfl
        · rw [List.length_append, List.length_cons]
          rw [Nat.succ_mul]
          rw [Nat.add_comm pz.length yt.length]
          exact Nat.add_le_add hytlen hpzlen
  intro σ
  obtain ⟨xs, hxslen, hxsmem, hxsprod⟩ := hwidth γ hγne σ
  obtain ⟨y, hyN, hyπ, hylen⟩ := build xs hxsmem
  refine ⟨y, hyN, ?_, ?_⟩
  · rw [hyπ, hxsprod]
  · refine Nat.le_trans hylen ?_
    have hmul := Nat.mul_le_mul_right (6 * w) hxslen
    rw [Nat.mul_comm m (6 * w)] at hmul
    exact hmul

end SWP.PureLabel
