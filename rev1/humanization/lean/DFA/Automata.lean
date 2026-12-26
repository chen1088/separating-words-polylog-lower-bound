import DFA.Inversion
import Mathlib.Computability.DFA

/-!
# Mathlib automata, exact extrema, and identities at every large degree
-/

/-! Relating the internal word semantics to Mathlib's automata.
The comparison applies to arbitrary finite state types, in any universe. -/
namespace DFA
universe u
variable {k n : ℕ} {x y : Word}

theorem run_fold {E : Type} (t : Table E) (s : E) (w : Word) :
    run t s w = w.foldl (fun p a => t a p) s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (t a s)

/-- Relabel a Mathlib automaton's states by finite ordinals. -/
theorem TransformationLaw.eval_eq (h : TransformationLaw k x y)
    {σ : Type u} [Fintype σ] (M : DFA Bool σ) (size : Fintype.card σ ≤ k) :
    M.eval x = M.eval y := by
  let e := Fintype.equivFin σ
  let t : Table (Fin (Fintype.card σ)) := fun a i => e (M.step (e.symm i) a)
  have read (w : Word) (s : σ) : run t (e s) w = e (M.evalFrom s w) := by
    induction w generalizing s with
    | nil => rfl
    | cons a w ih =>
      have step : t a (e s) = e (M.step s a) := by simp [t]
      rw [run_cons,step]
      exact ih (M.step s a)
  apply e.injective
  have eq := h _ ((Fintype.card_fin _).le.trans size) t (e M.start)
  rw [read,read] at eq
  exact eq

theorem TransformationLaw.accepts_iff (h : TransformationLaw k x y)
    {σ : Type u} [Fintype σ] (M : DFA Bool σ) (size : Fintype.card σ ≤ k) :
    x ∈ M.accepts ↔ y ∈ M.accepts := by
  rw [mem_accepts,mem_accepts,h.eval_eq M size]

/-- Different endpoints are distinguished by a singleton accepting set.
Testing on exactly k labeled points also covers all smaller tables. -/
theorem law_iff_automata :
    TransformationLaw k x y ↔ ∀ M : DFA Bool (Fin k), x ∈ M.accepts ↔ y ∈ M.accepts := by
  refine ⟨fun h M => h.accepts_iff M (Fintype.card_fin _).le,fun h => ?_⟩
  rw [← Search.agrees_iff,Search.agrees,decide_eq_true_eq]
  intro t s
  let M : DFA Bool (Fin k) :=
    ⟨fun p a => t a p, s, {run t s y}⟩
  have hx := h M
  have eq (w : Word) : M.eval w = run t s w := (run_fold t s w).symm
  rw [mem_accepts,mem_accepts,eq,eq] at hx
  exact hx.mpr (Set.mem_singleton _)

/-- An exact interpretation of the number output by the exhaustive search. -/
theorem Search.price_automata (ne : x ≠ y) (len : x.length = y.length) :
    IsLeast {k : ℕ | ∃ M : DFA Bool (Fin k), ¬ (x ∈ M.accepts ↔ y ∈ M.accepts)}
      (Search.price x y) := by
  have eq : {k : ℕ | ∃ M : DFA Bool (Fin k), ¬ (x ∈ M.accepts ↔ y ∈ M.accepts)}
      = {k : ℕ | ¬ TransformationLaw k x y} := by
    ext k
    simp only [Set.mem_setOf_eq,law_iff_automata,not_forall]
  rw [eq]
  exact Search.price_minimal ne len

theorem separation_automata :
    k < separationNumber n ↔ ∃ x y : List Bool,
      x ≠ y ∧ x.length = n ∧ y.length = n ∧
      ∀ M : DFA Bool (Fin k), x ∈ M.accepts ↔ y ∈ M.accepts := by
  rw [separation_iff]
  constructor
  · rintro ⟨x,y,d,a,b,h⟩
    refine ⟨x,y,d,a,b,law_iff_automata.mp ?_⟩
    intro E _ size t s
    exact (h E size t s {run t s y}).mpr (Set.mem_singleton _)
  · rintro ⟨x,y,d,a,b,h⟩
    exact Search.hard_of_law d a b (law_iff_automata.mpr h)

end DFA

/-! Exact finite and quantitative statements for Mathlib DFAs. The
minimum and maximum below are genuine extrema on nonempty inputs. -/
namespace DFA
universe u
variable {n : ℕ}

theorem exact_extremum (pos : 0 < n) :
    IsGreatest {j : ℕ | ∃ x y : List Bool,
      x ≠ y ∧ x.length = n ∧ y.length = n ∧
      IsLeast {k : ℕ | ∃ M : DFA Bool (Fin k), ¬ (x ∈ M.accepts ↔ y ∈ M.accepts)} j}
      (separationNumber n) := by
  constructor
  · obtain ⟨ne,l,r⟩ := Search.worst_valid pos
    refine ⟨_,_,ne,l,r,?_⟩
    rw [← Search.worst_value pos]
    exact Search.price_automata ne (l.trans r.symm)
  · rintro j ⟨x,y,d,l,r,h⟩
    exact (h.2 (Search.price_automata d (l.trans r.symm)).1).trans (Search.price_le d l r)

/-- Every DFA that separates the chosen pair has at least this many states. -/
theorem Search.le_card {σ : Type u} [Fintype σ] (M : DFA Bool σ)
    (hn : 2 ≤ n)
    (h : ¬ ((Search.pair n).1 ∈ M.accepts ↔ (Search.pair n).2 ∈ M.accepts)) :
    Search.states n ≤ Fintype.card σ := by
  obtain ⟨d,l,r,_⟩ := Search.pair_valid hn
  by_contra! lt
  exact h (((Search.price_iff d (l.trans r.symm)).mp lt).accepts_iff M le_rfl)

/-- Robust to the choice of a state space, start, transition function,
and accepting set. The pair is selected without using the exponent. -/
theorem automata_budget (growth : SuperPolylog separationNumber) (p M : ℕ) :
    ∃ N, ∀ n ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length = n ∧ y.length = n ∧
      (∀ b : Bool, x.count b = y.count b) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        Fintype.card σ ≤ M * (Nat.log 2 n + 1)^p →
        (x ∈ A.accepts ↔ y ∈ A.accepts) := by
  obtain ⟨N,bound⟩ := Search.states_growth growth p M
  refine ⟨N+2,?_⟩
  intro n hn
  have large : 2 ≤ n := by omega
  obtain ⟨d,l,r,same⟩ := Search.pair_valid large
  refine ⟨_,_,d,l,r,same,?_⟩
  intro σ f A size
  exact of_not_not fun bad =>
    (not_le.mpr (bound n (by omega))) ((Search.le_card A large bad).trans size)

end DFA

/-! The integer form of the identity length bound at all sufficiently
large degrees, using balanced words on every transformation table. -/
namespace DFA
universe u

theorem SharpInput.all_degrees (h : SharpInput 4) :
    ∃ C N : ℕ, ∀ k ≥ N, ∃ x y : List Bool,
      x ≠ y ∧ x.length = y.length ∧ (∀ b : Bool, x.count b = y.count b) ∧
      x.length ≤ 2^(C*(Nat.clog 2 k+1)^4*(Nat.log 2 (Nat.clog 2 k+1)+1)) ∧
      ∀ (σ : Type u) [Fintype σ] (A : DFA Bool σ),
        Fintype.card σ ≤ k → A.eval x = A.eval y := by
  obtain ⟨c,b,_,_,law⟩ := h.dyadic (by decide)
  refine ⟨c+1,2^b,?_⟩
  intro k hk
  let r := Nat.clog 2 k
  have kr : k ≤ 2^r := Nat.le_pow_clog (by decide) _
  have big : b ≤ r := by
    have e := Nat.clog_mono_right 2 hk
    rwa [Nat.clog_pow _ _ (by decide)] at e
  obtain ⟨x,y,ne,lx,ly,same,good⟩ := balanced (2^r)
  refine ⟨x,y,ne,lx.trans ly.symm,same,?_,fun _ _ A hA => good.eval_eq A (hA.trans kr)⟩
  rw [lx,Nat.mul_assoc (c+1)]
  change 2*hT (2^r) ≤ 2^((c+1)*scale 4 r)
  have pos : 1 ≤ scale 4 r :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)
  calc
    _ ≤ 2*2^(c*scale 4 r) := Nat.mul_le_mul_left 2 (law r big)
    _ = 2^(c*scale 4 r+1) := (pow_succ' 2 _).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      rw [add_mul,one_mul]
      exact Nat.add_le_add_left pos _

end DFA
