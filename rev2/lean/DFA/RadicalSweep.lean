import DFA.SeriesCount

/-!
# A batch of abelian comparisons

Measure a solvable target by its composition length. The bound used
per epoch is 4(r+1) abelian comparisons, still a quadratic log cost.
This pays for a solvable radical even at the largest degree.
-/
namespace DFA.Revision
noncomputable section
open Classical Function Descent Assembly

variable {P G : Type} [Group P] [Group G] {r n j : ℕ} {A B C : Subgroup P}

def Sweep (j : ℕ) (A B : Subgroup P) : Prop :=
  ∀ (G : Type) [Group G] [IsSolvable G], ∀ c≤j, Factors G c →
  ∀ f : A →* G, ∀ x : A, x.val∈B → f x=1

lemma Sweep.later (p : Sweep n A B) (le : C≤B) : Sweep n A C :=
  fun G _ _ c h s f x hx => p G c h s f x (le hx)

lemma Sweep.zero (A : Subgroup P) : Sweep 0 A A := by
  intro G _ _ c e s
  cases s with
  | trivial => exact fun _ _ _ => Subsingleton.elim _ _
  | next => omega

lemma Sweep.add (ab : Abelian A B) (l : B≤A) (m : C≤B) (s : Sweep n B C) :
    Sweep (n+1) A C := by
  intro G _ sol c h series f x hx
  cases series with
  | trivial => exact Subsingleton.elim _ _
  | @next G T _ _ _ _ π onto c rest =>
    haveI : IsSolvable T := solvable_of_surjective onto
    letI : CommGroup T := { (inferInstance : Group T) with
      mul_comm := IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance }
    have land := ab _ (π.comp f) (range_comm _)
    let g := (f.comp (Subgroup.inclusion l)).codRestrict π.ker
      (fun y => MonoidHom.mem_ker.mpr (land (Subgroup.inclusion l y) y.property))
    exact congrArg Subtype.val (s _ _ (Nat.le_of_succ_le_succ h) rest g ⟨x.val,m hx⟩ hx)

def sweepPrice (r n : ℕ) := n*walkFee r (8*(r+1))

theorem sweep (n : ℕ) (C : State r) : Achieve C (sweepPrice r n) (Sweep n) := by
  induction n generalizing C with
  | zero =>
    rw [sweepPrice,zero_mul]
    exact Achieve.id C _ Sweep.zero
  | succ n ih =>
    rw [sweepPrice,Nat.succ_mul,add_comm]
    apply (abelian_tight C).next ih
    exact fun _ _ _ ab bc a s => Sweep.add a ab.le bc.le s

def deep (t : ℕ) := 2^(2*t)
def radical (r : ℕ) := 128*(r+1)

structure Basics (r t : ℕ) (A B : Subgroup P) : Prop where
  sol : Sweep (radical r) A B
  small : Deep.AllActions (deep t) A B
  ab : Abelian A B

lemma Basics.later {t : ℕ} (h : Basics r t A B) (le : C≤B) : Basics r t A C :=
  ⟨h.sol.later le,fun d e f x hx => h.small d e f x (le hx),fun S _ => (h.ab S).later le⟩

def foundation := 5000025000

theorem begin_epoch {t E : ℕ}
    (c : Deep.Config (deep t) (periodLog r) E) (fit : E*E≤periodLog r+1) (C : State r) :
    Achieve C (foundation*(r+1)^2) (Basics r t) := by
  have base (C : State r) : Achieve C (sweepPrice r (radical r)+5000000000*(r+1)^2)
      (fun A B => Sweep (radical r) A B ∧ Deep.AllActions (deep t) A B) := by
    apply (sweep _ C).next (Deep.bounded_round c fit)
    intro A B D ab bd p q
    exact ⟨p.later bd.le,fun n le f x hx =>
      q n le (f.comp (Subgroup.inclusion ab.le)) ⟨x.val,bd.le hx⟩ hx⟩
  apply Achieve.weaken
  · apply (abelian_tight C).next base
    intro A B D ab bd first h
    refine ⟨?_,?_,fun S _ => (first S).later bd.le⟩
    · intro G _ _ k l s f x hx
      exact h.1 G k l s (f.comp (Subgroup.inclusion ab.le)) ⟨x.val,bd.le hx⟩ hx
    intro n le f x hx
    exact h.2 n le (f.comp (Subgroup.inclusion ab.le)) ⟨x.val,bd.le hx⟩ hx
  unfold foundation sweepPrice radical walkFee
  nlinarith only [Nat.zero_le r,Nat.zero_le (r^2)]

end
end DFA.Revision
