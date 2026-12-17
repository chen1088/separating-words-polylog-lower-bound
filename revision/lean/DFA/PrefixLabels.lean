import DFA.ReadFactors

/-!
# Testing the quotient and returning the corrected word

Prefix products need only the small quotient alphabet. At each
output position the label consists of the two neighboring prefix
values and one small change in the original group.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Circuit Selector
open DFA.Schedule
variable {F I G K T Q Y : Type} [Field F] [Fintype I] [DecidableEq I]
    [Group G] [Group Q] [Group K] [Group T]
    {ρ : K →* Square I F} {τ : G →* Square I F} {q : G →* Q} {p : K →* T}
    {n d h : ℕ} {A : Input Y} {v : Y → Square I F}

namespace Attempt
variable (a : Attempt τ A v n d)

def accept (q : G →* Q) (y : Y) :=
  a.yes y ∧ pre q (word (a.f y)) n=1

def send (q : G →* Q) (i : ℕ) (y : Y) := tag q (a.f y) i

lemma complete (C : Cover ρ τ q) (y : Y) (x : K) (eq : v y=ρ x) :
    a.accept q y := by
  have e := eq.trans (C.agree x).symm
  have ok := a.ready y _ e
  exact ⟨ok,(C.ker _).mpr ⟨x,(C.faith ((a.sound y ok).trans e)).symm⟩⟩

lemma recover (C : Cover ρ τ q) (m : Projective ρ p)
    (y : Y) (x : K) (sc : ∃ c : F, v y=c • ρ x) (ok : a.accept q y) :
    product (fun i => C.output p (a.send q i y)) n=p x := by
  obtain ⟨c,e⟩ := sc
  exact C.decode m _ n x ok.2 ((a.sound y ok.1).trans e)

variable [Fintype Q]

lemma before (q : G →* Q) (size : Fintype.card Q≤2^h)
    (pos : 1≤d) (i : ℕ) (le : i≤n) :
    Seen A (d+i*(h+3)) (fun y => pre q (word (a.f y)) i) := by
  induction i with
  | zero =>
    simp only [pre_zero,zero_mul,add_zero]
    exact Seen.const _ pos
  | succ i ih =>
    have prior := ih (by omega)
    have item := ((a.seen i le).map (fun z => q z.val)).more
      (Nat.le_add_right d (i*(h+3)))
    apply ((prior.two item size (·*·)).more ?_).transport
    · intro y
      exact pre_next q (word (a.f y)) i
    rw [Nat.succ_mul]
    omega

def pay (d n h : ℕ) := d+n*(h+3)+2*(h+3)

lemma select (q : G →* Q) (size : Fintype.card Q≤2^h) (pos : 1≤d) :
    Depth A (pay d n h) (a.accept q) := by
  have e := (a.before q size pos n le_rfl).test 1
  exact ((a.test.weaken (Nat.le_add_right _ _)).both e).weaken (by unfold pay; omega)

lemma sent (q : G →* Q) (size : Fintype.card Q≤2^h)
    (pos : 1≤d) (i : ℕ) (hi : i<n) : Seen A (pay d n h) (a.send q i) := by
  let b := d+n*(h+3)
  have pref (j : ℕ) (hj : j≤n) :
      Seen A b (fun y => pre q (word (a.f y)) j) :=
    (a.before q size pos j hj).more (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
  have entry := (a.seen i hi).more (Nat.le_add_right _ (n*(h+3)))
  have tail := (pref (i+1) hi).two entry size (fun z t => (t,z))
  exact (((pref i hi.le).more (show b ≤ b+h+3 by omega)).two tail size Prod.mk).more
    (by unfold pay b; omega)

end Attempt
end
end DFA.Revision.MatrixGroup
