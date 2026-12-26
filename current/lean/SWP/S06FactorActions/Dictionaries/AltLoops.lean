import SWP.S06FactorActions.Dictionaries.AltLoopsPlan

/-! # One family of inverse words for all orbit actions -/

namespace SWP.AltLoops
open SWP.PositiveWalk SWP.Pure SWP.Section
open SWP.Support (Action)
open SWP.AltInvert (Dictionary val Small expand)
open SWP.OrbitPull (Node)
variable {n m a b c d f l r Q K u v h j : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin a → Fin n} {H : Fin n → Prop} {F : Action G b} {A : Action T d}
  {σ : Fin n → Fin b → Fin m → Fin m} {Y : Fin l → Fin m} {W : Dictionary a r} {J : Dictionary a a}
  {U : Dictionary a c}
set_option exponentiation.threshold 1000

section
variable {P : FinGroup f} {ψ : Fin n → Fin m} {θ : Fin n → Fin f}

def reading (ψ : Fin n → Fin m) (S : Fin a → Fin n) := fun i => ψ (S i)

def Admissible (K Q : Nat) (W : Dictionary a r) (J : Dictionary a a) (S : Fin a → Fin n)
    (p : Node G H T ψ P θ) : Prop :=
  p.b ≤ K*K ∧ CosetWords.SignedGenerates G S ∧ Loops.Errors G S (product ψ H) J ∧
  ∃ d l, ∃ A : Action p.T d, ∃ Y : Fin l → Fin p.d, 10 ≤ d ∧ d ≤ Q ∧ Alternating A ∧
    Cycles.Listing A Y ∧ Triples.Raw p.F p.σ (val G S W) p.T Y

theorem Plan.success (p : Plan K W J U) {I : Dictionary c c} (good : Good Q I)
    {z : Node G H T ψ P θ} (ok : Admissible K Q W J S z) :
    WordMerge.Succeeds T (val T (reading ψ S) U) I := by
  obtain ⟨fit,gen,err,d,l,A,Y,big,le,alt,list,raw⟩ := ok
  obtain ⟨ρ,e⟩ := extend z
  have allow := p.allowed e.frame err raw list alt big le fit gen
  intro j
  have eq := e.trivial (p.invisible e.frame err (fun i => good _ _ _ (allow i)) j)
  unfold val at eq
  rw [z.action.map_mul,evaluate z.action,evaluate z.action,AltInvert.evaluate] at eq
  exact eq

def Works (K Q : Nat) (W : Dictionary a r) (J : Dictionary a a)
    (U : Dictionary a c) (I : Dictionary c c) :=
  ∀ n m f (G : FinGroup n) (H : Fin n → Prop) (T : FinGroup m) (ψ : Fin n → Fin m)
    (P : FinGroup f) (θ : Fin n → Fin f) (S : Fin a → Fin n) (z : Node G H T ψ P θ),
    Admissible K Q W J S z → WordMerge.Succeeds T (val T (reading ψ S) U) I

/-- Both the alphabet and the positive inverses are fixed before
the numbered groups, orbit maps, generators, degrees and actions. -/
theorem alternating (big : 10 ≤ Q) (fit : Q ≤ K) (letters : a ≤ K^h) (words : r ≤ K^h)
    (W : Dictionary a r) (J : Dictionary a a) :
    ∃ c, c ≤ K^(degree h) ∧ ∃ U : Dictionary a c, ∃ I : Dictionary c c,
      Nonempty (Plan K W J U) ∧ Small I (limit K Q h) ∧ Works K Q W J U I := by
  have two := Nat.le_trans (by decide : 2 ≤ 10) (Nat.le_trans big fit)
  obtain ⟨c,U,⟨p⟩⟩ := plan (Nat.lt_of_lt_of_le (by decide : 0 < 2) two) W J
  obtain ⟨I,len,good⟩ := p.inverse big fit letters words
  have size := Nat.le_trans p.size
    (Nat.le_trans (Nat.le_add_right _ _) (bound two fit letters words))
  exact ⟨_,size,_,_,⟨p⟩,len,fun _ _ _ _ _ _ _ _ _ _ _ ok => p.success good ok⟩

end

/-! ## Lemma 6.27, simultaneous positive loop inverses and a uniform correction -/

def Preserves (J B : Dictionary a a) :=
  ∀ n (G : FinGroup n) (S : Fin a → Fin n) (N : Fin n → Prop),
    SimpleQuotients.Normal G N → Loops.Errors G S N J → Loops.Errors G S N B

theorem Preserves.success {B : Dictionary a a} (p : Preserves J B)
    (e : WordMerge.Succeeds G S J) : WordMerge.Succeeds G S B :=
  p n G S _ (Loops.unit G) e

def Solves (K Q : Nat) (W : Dictionary a r) (J B : Dictionary a a) :=
  ∀ n m f (G : FinGroup n) (H : Fin n → Prop) (T : FinGroup m) (ψ : Fin n → Fin m)
    (P : FinGroup f) (θ : Fin n → Fin f) (S : Fin a → Fin n) (z : Node G H T ψ P θ),
    Admissible K Q W J S z → WordMerge.Succeeds T (reading ψ S) B

def charge (K Q h a u v : Nat) := v + limit K Q h * cost K a u v

theorem correction (big : 10 ≤ Q) (fit : Q ≤ K) (letters : a ≤ K^h) (words : r ≤ K^h)
    (W : Dictionary a r) (J : Dictionary a a) :
    ∃ B : Dictionary a a, Preserves J B ∧ Solves K Q W J B ∧
      ∀ u v, Small W u → Small J v → Small B (charge K Q h a u v) := by
  obtain ⟨c,_,U,I,⟨p⟩,len,works⟩ := alternating big fit letters words W J
  let R := fun j => expand U (I j)
  obtain ⟨ix,correct⟩ := CosetWords.finite_selection _ (Loops.repair p.idx p.nil R)
  refine ⟨fun i => J i ++ R (ix i),?_,?_,?_⟩
  · intro n G S N h errors i
    have mem := Powers.word_in h.1 (p.inside h errors) (positiveToSigned (I (ix i)))
    rw [evalPositive_asSigned] at mem
    dsimp only [R]
    rw [word_eval_append,AltInvert.evaluate,← G.mul_assoc]
    exact h.1.2.1 _ _ (errors i) mem
  · intro n m f G H T ψ P θ S z ok i
    apply correct i m T (reading ψ S)
    intro j
    unfold R
    rw [AltInvert.evaluate]
    exact works n m f G H T ψ P θ S z ok j
  intro u v su sv i
  dsimp only [R]
  rw [List.length_append]
  exact Nat.add_le_add (sv i) (Nat.le_trans (AltInvert.expand_length (p.short u v su sv) _)
    (Nat.mul_le_mul_right _ (len _)))

end SWP.AltLoops
