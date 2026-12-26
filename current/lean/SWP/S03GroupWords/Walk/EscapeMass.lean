import SWP.S03GroupWords.Walk.EventEscape

/-!
# Averaging escape events over a determined prefix list

The normal-intersection construction supplies a list of group-element
prefixes, each with a short spelling.  This module proves the probabilistic
part of the argument from that list.  It contains no assumption about entropy
or uniformity of the input law.
-/
namespace SWP
open SWP.Probability SWP.PositiveWalk

/-- Total natural event mass over a list of left multipliers. -/
def prefixEventTotal (G : FinGroup n) (μ : Fin n → Nat)
    (E : Fin n → Prop) [DecidablePred E] : List (Fin n) → Nat
  | [] => 0
  | b :: bs => eventMass (translate G b μ) E + prefixEventTotal G μ E bs

/-- The pointwise precursor: before summing over group elements, collect
masses at all prefixed event locations. -/
def prefixPointTotal (G : FinGroup n) (μ : Fin n → Nat)
    (E : Fin n → Prop) [DecidablePred E] : List (Fin n) → Fin n → Nat
  | [], _ => 0
  | b :: bs, s => (if E (G.mul b s) then μ s else 0) + prefixPointTotal G μ E bs s

theorem sumFin_prefixPointTotal_eq (G : FinGroup n) (μ : Fin n → Nat)
    (E : Fin n → Prop) [DecidablePred E] (bs : List (Fin n)) :
    sumFin n (prefixPointTotal G μ E bs) = prefixEventTotal G μ E bs := by
  induction bs with
  | nil =>
      change sumFin n (fun _ => 0) = 0
      rw [sumFin_const, Nat.mul_zero]
  | cons b bs ih =>
      change sumFin n (fun s =>
        (if E (G.mul b s) then μ s else 0) + prefixPointTotal G μ E bs s) =
          eventMass (translate G b μ) E + prefixEventTotal G μ E bs
      rw [sumFin_add, ih]
      exact congrArg (fun x => x + prefixEventTotal G μ E bs)
        (eventMass_translate G b μ E).symm

theorem event_escape_ge_mass (G : FinGroup n) (μ : Fin n → Nat)
    (E : Fin n → Prop) [DecidablePred E] (bs : List (Fin n))
    (hcover : ∀ s : Fin n, ∃ b, b ∈ bs ∧ E (G.mul b s)) :
    sumFin n μ ≤ prefixEventTotal G μ E bs := by
  rw [← sumFin_prefixPointTotal_eq]
  apply sumFin_mono
  intro s
  obtain ⟨b, hb, he⟩ := hcover s
  clear hcover
  induction hb with
  | head =>
      change μ s ≤ (if E (G.mul b s) then μ s else 0) + _
      rw [ite_eq_left he]
      exact Nat.le_add_right _ _
  | tail c hm ih =>
      exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- Every spelled prefix costs its word's signed length in translation
variation. -/
theorem prefix_event_le_of_word (G : FinGroup n) (S : Fin a → Fin n)
    (μ : Fin n → Nat) (δNum δDen : Nat) (hT : Tolerates G S μ δNum δDen)
    (E : Fin n → Prop) [DecidablePred E]
    {b : Fin n} (v : PositiveWord a) (hv : evalPositive G S v = b) :
    prefixEventTotal G μ E [b] * δDen ≤
      eventMass μ E * δDen + 2 * sumFin n μ * δNum * v.length := by
  change eventMass (translate G b μ) E * δDen ≤ _
  change (eventMass (translate G b μ) E + 0) * δDen ≤ _
  rw [Nat.add_zero]
  have hvare := translate_eval_le G S μ δNum δDen hT b (positiveToSigned v)
    (by rw [evalPositive_asSigned]; exact hv)
  rw [positiveToSigned_length] at hvare
  calc
    eventMass (translate G b μ) E * δDen ≤
        (eventMass μ E + tvNum (translate G b μ) μ) * δDen :=
      Nat.mul_le_mul_right _ (eventMass_le _ _ _)
    _ = eventMass μ E * δDen + tvNum (translate G b μ) μ * δDen :=
      Nat.add_mul _ _ _
    _ ≤ eventMass μ E * δDen + 2 * sumFin n μ * δNum * v.length :=
      Nat.add_le_add_left hvare _

/-- The complete list inequality after paying for all prefix spellings. -/
theorem prefix_event_total_le (G : FinGroup n) (S : Fin a → Fin n)
    (μ : Fin n → Nat) (δNum δDen B : Nat) (hT : Tolerates G S μ δNum δDen)
    (E : Fin n → Prop) [DecidablePred E] (bs : List (Fin n))
    (hwords : ∀ b, b ∈ bs → ∃ v : PositiveWord a,
      v.length ≤ B ∧ evalPositive G S v = b) :
    prefixEventTotal G μ E bs * δDen ≤
      bs.length * (eventMass μ E * δDen) +
        bs.length * (2 * sumFin n μ * δNum * B) := by
  induction bs with
  | nil =>
      change (0 * δDen ≤ 0 * (eventMass μ E * δDen) + 0 * _)
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add]
      exact Nat.zero_le _
  | cons b bs ih =>
      obtain ⟨v, hlen, hv⟩ := hwords b (List.Mem.head _)
      have hb := prefix_event_le_of_word G S μ δNum δDen hT E v hv
      have ht := ih (fun c hc => hwords c (List.Mem.tail b hc))
      have hlenC := Nat.mul_le_mul_left (2 * sumFin n μ * δNum) hlen
      change (eventMass (translate G b μ) E + prefixEventTotal G μ E bs) * δDen ≤
        (bs.length + 1) * (eventMass μ E * δDen) +
          (bs.length + 1) * (2 * sumFin n μ * δNum * B)
      calc
        (eventMass (translate G b μ) E + prefixEventTotal G μ E bs) * δDen
            = eventMass (translate G b μ) E * δDen +
                prefixEventTotal G μ E bs * δDen := Nat.add_mul _ _ _
        _ ≤ (eventMass μ E * δDen + 2 * sumFin n μ * δNum * v.length) +
              (bs.length * (eventMass μ E * δDen) +
                bs.length * (2 * sumFin n μ * δNum * B)) :=
              Nat.add_le_add hb ht
        _ ≤ (eventMass μ E * δDen + 2 * sumFin n μ * δNum * B) +
              (bs.length * (eventMass μ E * δDen) +
                bs.length * (2 * sumFin n μ * δNum * B)) :=
              Nat.add_le_add (Nat.add_le_add_left hlenC _) (Nat.le_refl _)
        _ = (bs.length + 1) * (eventMass μ E * δDen) +
              (bs.length + 1) * (2 * sumFin n μ * δNum * B) := by
              rw [Nat.succ_mul bs.length (eventMass μ E * δDen),
                Nat.succ_mul bs.length (2 * sumFin n μ * δNum * B),
                Nat.add_comm (bs.length * (eventMass μ E * δDen)),
                Nat.add_comm (bs.length * (2 * sumFin n μ * δNum * B))]
              calc
                (eventMass μ E * δDen + 2 * sumFin n μ * δNum * B) +
                    (bs.length * (eventMass μ E * δDen) +
                      bs.length * (2 * sumFin n μ * δNum * B)) =
                    eventMass μ E * δDen + (2 * sumFin n μ * δNum * B +
                      (bs.length * (eventMass μ E * δDen) +
                        bs.length * (2 * sumFin n μ * δNum * B))) := Nat.add_assoc _ _ _
                _ = eventMass μ E * δDen +
                    ((bs.length * (eventMass μ E * δDen) +
                      2 * sumFin n μ * δNum * B) +
                      bs.length * (2 * sumFin n μ * δNum * B)) := by
                    rw [← Nat.add_assoc (2 * sumFin n μ * δNum * B),
                      Nat.add_comm (2 * sumFin n μ * δNum * B)]
                _ = eventMass μ E * δDen +
                    (bs.length * (eventMass μ E * δDen) +
                      (2 * sumFin n μ * δNum * B +
                        bs.length * (2 * sumFin n μ * δNum * B))) := by
                    rw [Nat.add_assoc]
                _ = (eventMass μ E * δDen + bs.length * (eventMass μ E * δDen)) +
                    (2 * sumFin n μ * δNum * B +
                      bs.length * (2 * sumFin n μ * δNum * B)) :=
                    (Nat.add_assoc _ _ _).symm
                _ = (bs.length * (eventMass μ E * δDen) + eventMass μ E * δDen) +
                    (bs.length * (2 * sumFin n μ * δNum * B) +
                      2 * sumFin n μ * δNum * B) := by
                    rw [Nat.add_comm (eventMass μ E * δDen),
                      Nat.add_comm (2 * sumFin n μ * δNum * B)]

/-- Conjugation respects multiplication of conjugators. -/
theorem conjugate_mul (G : FinGroup n) (b p w : Fin n) :
    conjugate G (G.mul b p) w = conjugate G b (conjugate G p w) := by
  unfold conjugate
  rw [inv_mul_rev G b p]
  rw [← G.mul_assoc (G.mul (G.mul b p) w) (G.inv p) (G.inv b)]
  rw [G.mul_assoc b p w]
  rw [G.mul_assoc b (G.mul p w) (G.inv p)]

private theorem all_or_escaping {α : Type} (E : α → Prop) [DecidablePred E] :
    ∀ bs : List α, (∀ b, b ∈ bs → E b) ∨ ∃ b, b ∈ bs ∧ ¬ E b
  | [] => .inl (fun b hb => False.elim (by cases hb))
  | b :: bs => by
      by_cases hb : E b
      · cases all_or_escaping E bs with
        | inl hall =>
            refine .inl ?_
            intro c hc
            cases hc with
            | head => exact hb
            | tail _ hc => exact hall c hc
        | inr escape =>
            obtain ⟨c, hc, he⟩ := escape
            exact .inr ⟨c, List.Mem.tail b hc, he⟩
      · exact .inr ⟨b, List.Mem.head _, hb⟩

/-- The defining property of the intersection of `b⁻¹Ub` over `b ∈ L`,
written using the conjugation convention of `FinGroup`. -/
def IntersectionCore (G : FinGroup n) (U I : Fin n → Prop) : List (Fin n) → Prop :=
  fun bs => ∀ x, I x ↔ ∀ b, b ∈ bs → U (conjugate G b x)

/-- Decisive separation of the remaining deterministic input to the escape
bound.  The nonempty list is not assumed: its covering property follows from
the exact intersection core and normality, not from normality in isolation. -/
def EscapeCover (G : FinGroup n) (U : Fin n → Prop) (w : Fin n) :
    List (Fin n) → Prop :=
  fun bs => ∀ P, ∃ b, b ∈ bs ∧ BadConjugate G U w (G.mul b P)

/-- Unconditional *probabilistic* assembly once the combinatorial prefix list
has supplied the actual escape-cover property.  The list itself is independent
of the input law; the weight-normalized inequality needs no entropy premise. -/
theorem escape_mass_of_cover (G : FinGroup n) (S : Fin a → Fin n)
    (U : Fin n → Prop) [DecidablePred U]
    (μ : Fin n → Nat) (δNum δDen B : Nat)
    (hT : Tolerates G S μ δNum δDen)
    (w : Fin n) (bs : List (Fin n))
    (hwords : ∀ b, b ∈ bs → ∃ v : PositiveWord a,
      v.length ≤ B ∧ evalPositive G S v = b)
    (hcover : EscapeCover G U w bs) :
    sumFin n μ * δDen ≤
      bs.length * (eventMass μ (BadConjugate G U w) * δDen) +
        bs.length * (2 * sumFin n μ * δNum * B) := by
  have htotal := event_escape_ge_mass G μ (BadConjugate G U w) bs (fun P => hcover P)
  have htotal_scaled := Nat.mul_le_mul_right δDen htotal
  have hlist := prefix_event_total_le G S μ δNum δDen B hT
    (BadConjugate G U w) bs hwords
  exact Nat.le_trans htotal_scaled hlist

/-- Normality turns one missing conjugate of `w` from `U` into exclusion of
all conjugates from the invariant intersection `I`. -/
theorem avoid_conjugates_of_normal (G : FinGroup n) (U I : Fin n → Prop)
    (hsubU : ∀ x, I x → U x) (w z : Fin n)
    (hbad : ¬ U (conjugate G z w))
    (hnormal : ∀ s x, I (conjugate G s x) ↔ I x) :
    ∀ s, ¬ I (conjugate G s w) := by
  intro s hs
  apply hbad
  apply hsubU
  let c := G.mul s (G.inv z)
  have hc : conjugate G c (conjugate G z w) = conjugate G s w := by
    rw [← conjugate_mul]
    change conjugate G (G.mul (G.mul s (G.inv z)) z) w = _
    rw [G.mul_assoc, G.inv_mul, G.mul_one]
  exact (hnormal c (conjugate G z w)).mp (by rw [hc]; exact hs)

/-- The precise last deterministic step in the manuscript's escape proof:
if every prefix makes `(bP)w(bP)⁻¹` belong to `U`, associativity puts the
intermediate conjugate `PwP⁻¹` in the actual intersection `I`. -/
theorem escape_cover_of_core (G : FinGroup n) (U I : Fin n → Prop)
    [DecidablePred U] (w : Fin n)
    (havoid : ∀ s, ¬ I (conjugate G s w))
    (bs : List (Fin n)) (hcore : IntersectionCore G U I bs) :
    EscapeCover G U w bs := by
  intro P
  cases all_or_escaping (fun b => U (conjugate G (G.mul b P) w)) bs with
  | inr he => exact he
  | inl hall =>
      apply False.elim
      apply havoid P
      apply (hcore (conjugate G P w)).mpr
      intro b hb
      rw [← conjugate_mul G b P w]
      exact hall b hb

/-- The same probabilistic bound using the intersection-core hypotheses rather
than `EscapeCover` as a separate input. -/
theorem escape_mass_of_core (G : FinGroup n) (S : Fin a → Fin n)
    (U I : Fin n → Prop) [DecidablePred U]
    (μ : Fin n → Nat) (δNum δDen B : Nat)
    (hT : Tolerates G S μ δNum δDen) (w : Fin n)
    (bs : List (Fin n)) (hcore : IntersectionCore G U I bs)
    (hnormal : ∀ s x, I (conjugate G s x) ↔ I x)
    (hsubU : ∀ x, I x → U x) (hz : ∃ z, ¬ U (conjugate G z w))
    (hwords : ∀ b, b ∈ bs → ∃ v : PositiveWord a,
      v.length ≤ B ∧ evalPositive G S v = b) :
    sumFin n μ * δDen ≤
      bs.length * (eventMass μ (BadConjugate G U w) * δDen) +
        bs.length * (2 * sumFin n μ * δNum * B) := by
  obtain ⟨z, hzbad⟩ := hz
  have havoid := avoid_conjugates_of_normal G U I hsubU w z hzbad hnormal
  exact escape_mass_of_cover G S U μ δNum δDen B hT w bs hwords
    (escape_cover_of_core G U I w havoid bs hcore)

theorem escape_sharp_arithmetic (m W B X : Nat)
    (hB : B ≤ m)
    (h : 4 * (W * (m * m)) ≤ X + m * (2 * W * B)) :
    4 * (W * (m * m)) ≤ X + X := by
  have h2W : 2 * W * B ≤ 2 * W * m := Nat.mul_le_mul_left (2 * W) hB
  have hmul : m * (2 * W * B) ≤ m * (2 * W * m) :=
    Nat.mul_le_mul_left m h2W
  have heq : m * (2 * W * m) = 2 * (W * (m * m)) := by
    calc
      m * (2 * W * m) = (m * (2 * W)) * m := (Nat.mul_assoc _ _ _).symm
      _ = ((m * 2) * W) * m := by rw [Nat.mul_assoc m 2 W]
      _ = ((2 * m) * W) * m := by rw [Nat.mul_comm m 2]
      _ = (2 * m) * (W * m) := Nat.mul_assoc _ _ _
      _ = 2 * (m * (W * m)) := Nat.mul_assoc _ _ _
      _ = 2 * ((m * W) * m) := by rw [← Nat.mul_assoc m W m]
      _ = 2 * (W * (m * m)) := by rw [Nat.mul_comm m W, Nat.mul_assoc W m m]
  let K := 2 * (W * (m * m))
  have hK : m * (2 * W * B) ≤ K := by rw [heq] at hmul; exact hmul
  have hsplit : 4 * (W * (m * m)) = K + K := by
    unfold K
    calc
      4 * (W * (m * m)) = (2 * 2) * (W * (m * m)) := rfl
      _ = 2 * (2 * (W * (m * m))) := Nat.mul_assoc _ _ _
      _ = 2 * (W * (m * m)) + 2 * (W * (m * m)) := Nat.two_mul _
  have hh : K + K ≤ X + K := by
    calc
      K + K = 4 * (W * (m * m)) := hsplit.symm
      _ ≤ X + m * (2 * W * B) := h
      _ ≤ X + K := Nat.add_le_add_left hK X
  rw [Nat.add_comm X K] at hh
  have hle : K ≤ X := Nat.le_of_add_le_add_left hh
  calc
    4 * (W * (m * m)) = K + K := hsplit
    _ ≤ X + X := Nat.add_le_add hle hle

/-- The division-free sharp escape bound.  Under the stated finite prefix
core, list-length bound and tolerance `1 / (4*(B+1)^2)`, the event mass is at
least `1 / (2*(B+1))` of the total mass, after cross-multiplication. -/
theorem escape_mass_sharp (G : FinGroup n) (S : Fin a → Fin n)
    (U I : Fin n → Prop) [DecidablePred U]
    (μ : Fin n → Nat) (B : Nat)
    (hT : Tolerates G S μ 1 (4 * (B + 1) * (B + 1)))
    (w : Fin n) (bs : List (Fin n)) (hlen : bs.length ≤ B + 1)
    (hcore : IntersectionCore G U I bs)
    (hnormal : ∀ s x, I (conjugate G s x) ↔ I x)
    (hsubU : ∀ x, I x → U x) (hz : ∃ z, ¬ U (conjugate G z w))
    (hwords : ∀ b, b ∈ bs → ∃ v : PositiveWord a,
      v.length ≤ B ∧ evalPositive G S v = b) :
    sumFin n μ * (4 * (B + 1) * (B + 1)) ≤
      2 * ((B + 1) * (eventMass μ (BadConjugate G U w) *
        (4 * (B + 1) * (B + 1)))) := by
  have hh := escape_mass_of_core G S U I μ 1
    (4 * (B + 1) * (B + 1)) B hT w bs hcore hnormal hsubU hz hwords
  rw [Nat.mul_one] at hh
  let X := (B + 1) * (eventMass μ (BadConjugate G U w) *
    (4 * (B + 1) * (B + 1)))
  have hleft : bs.length * (eventMass μ (BadConjugate G U w) *
      (4 * (B + 1) * (B + 1))) ≤ X :=
    Nat.mul_le_mul_right _ hlen
  have hright : bs.length * (2 * sumFin n μ * B) ≤
      (B + 1) * (2 * sumFin n μ * B) := Nat.mul_le_mul_right _ hlen
  have hh' : sumFin n μ * (4 * (B + 1) * (B + 1)) ≤
      X + (B + 1) * (2 * sumFin n μ * B) :=
    Nat.le_trans hh (Nat.add_le_add hleft hright)
  have hnorm : ∀ m W : Nat, W * (4 * m * m) = 4 * (W * (m * m)) := by
    intro m W
    calc
      W * (4 * m * m) = (W * (4 * m)) * m := (Nat.mul_assoc _ _ _).symm
      _ = ((W * 4) * m) * m := by rw [Nat.mul_assoc W 4 m]
      _ = ((4 * W) * m) * m := by rw [Nat.mul_comm W 4]
      _ = (4 * W) * (m * m) := Nat.mul_assoc _ _ _
      _ = 4 * (W * (m * m)) := Nat.mul_assoc _ _ _
  have harith := escape_sharp_arithmetic (B + 1) (sumFin n μ) B X
    (Nat.le_add_right B 1) (by
      rw [← hnorm (B + 1) (sumFin n μ)]
      exact hh')
  change sumFin n μ * (4 * (B + 1) * (B + 1)) ≤ 2 * X
  calc
    sumFin n μ * (4 * (B + 1) * (B + 1)) =
        4 * (sumFin n μ * ((B + 1) * (B + 1))) := hnorm _ _
    _ ≤ X + X := harith
    _ = 2 * X := (Nat.two_mul X).symm

end SWP
