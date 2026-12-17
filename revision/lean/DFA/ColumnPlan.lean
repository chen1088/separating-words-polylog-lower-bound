import DFA.TwoDirections

/-!
# Correcting a column by parallel trials

Each trial is indexed by a single basis position. Its matrix
and its success test depend on the column being corrected.
A fixed selection rule chooses a successful trial whenever the
current matrix is a group element fixing the previous columns.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix Circuit Selector

variable {F I G : Type} [Field F] [Fintype I] [DecidableEq I] [Group G]
  {τ : G →* Square I F} {S : Set I} {i : I} {l : ℕ}

def earlier (name : ℕ → I) (k : ℕ) : Set I := {j | ∃ n<k, name n=j}

omit [Fintype I] [DecidableEq I] in
lemma earlier_succ (name : ℕ → I) (k : ℕ) :
    earlier name (k+1)=insert (name k) (earlier name k) := by
  ext j
  constructor
  · rintro ⟨n,hn,rfl⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h|rfl
    · exact .inr ⟨n,h,rfl⟩
    exact .inl rfl
  rintro (rfl|⟨n,hn,rfl⟩)
  · exact ⟨k,Nat.lt_succ_self _,rfl⟩
  exact ⟨n,by omega,rfl⟩

structure Order (I : Type) (l : ℕ) where
  name : ℕ → I
  fresh : ∀ k<l, name k∉earlier name k
  tail : ∃ s t, ∀ i, i∈earlier name l ∨ i=s ∨ i=t

def Correct (τ : G →* Square I F) (S : Set I) (i : I)
    (x : V I F) (M : Square I F) :=
  (∃ a : Letter τ, τ a.val=M) ∧ M *ᵥ x=axis F i ∧ Fixed M S

lemma correct (τ : G →* Square I F) (M : Square I F)
    (small : Update (Fin 2) M) (image : ∃ g, τ g=M) :
    ∃ a : Letter τ, τ a.val=M := by
  obtain ⟨g,rfl⟩ := image
  exact ⟨⟨g,small⟩,rfl⟩

variable [Fintype F]

def allowance (I F : Type) [Fintype I] [Fintype F] := 32*pace I F

structure Trials (τ : G →* Square I F) (S : Set I) (i : I) where
  test : I → V I F → Prop
  patch : I → V I F → Square I F
  exists_good : ∀ g, Fixed (τ g) S → ∃ j, test j (τ g *ᵥ axis F i)
  valid : ∀ g, Fixed (τ g) S → ∀ j, test j (τ g *ᵥ axis F i) →
    Correct τ S i (τ g *ᵥ axis F i) (patch j (τ g *ᵥ axis F i))
  cost : ∀ (Y : Type) (A : Input Y) (d : ℕ) (v : Y → V I F), 1≤d → Circuit.Vector A d v →
    ∀ j, Depth A (d+allowance I F) (fun y => test j (v y)) ∧
      Entries A (d+allowance I F) (fun y => patch j (v y))

def coordinates (I F : Type) : Input (V I F) :=
  fun P => ∃ (i : I) (m : F → Prop), P=(fun v => m (v i))

omit [Fintype I] [DecidableEq I] [Field F] [Fintype F] in
lemma visible : Circuit.Vector (coordinates I F) 1 id :=
  fun i m => Depth.later (Depth.atom ⟨i,m,rfl⟩)

omit [Fintype I] [DecidableEq I] [Field F] [Fintype F] in
lemma pull {Y : Type} {A : Input Y} {d n : ℕ} {v : Y → V I F}
    (h : Circuit.Vector A d v) {P : V I F → Prop} (test : Depth (coordinates I F) n P) :
    Depth A (d+n) (fun y => P (v y)) := by
  induction test with
  | atom h₀ =>
    obtain ⟨i,m,rfl⟩ := h₀
    exact h i m
  | truth => exact Depth.truth.weaken (Nat.zero_le _)
  | neg _ ih => exact ih.neg
  | both _ _ ih ik => exact ih.both ik
  | later _ ih => exact ih.later

end
end DFA.Revision.MatrixGroup
