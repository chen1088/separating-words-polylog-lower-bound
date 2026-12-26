import SWP.S08OrbitComparisons.Root.StoredReturn
import SWP.S08OrbitComparisons.Root.Periods

noncomputable section

/-! # Actual finite layouts and empty rows for root splitting

The full one-row `Ready` construction remains a separate obligation.  This
module does not assert a completed row builder or `RootWords.Uniform`.
-/
namespace SWP.RootRows

open SWP.PositiveWalk
open SWP.AltInvert (Dictionary)
open SWP.Boundary (Stops)

/-- Instruction slots are explicit: all headers first, then the reference,
then every source letter, and finally the empty instruction. -/
def requestSlot (l N : Nat) (j : Fin N) : Fin (N+1+l+1) :=
  ⟨j.val,by omega⟩

def referenceSlot (N l : Nat) : Fin (N+1+l+1) :=
  ⟨N,by omega⟩

def sourceSlot (N : Nat) {l : Nat} (i : Fin l) : Fin (N+1+l+1) :=
  ⟨N+1+i.val,by omega⟩

def emptySlot (N l : Nat) : Fin (N+1+l+1) :=
  ⟨N+1+l,by omega⟩

/-- One dictionary contains the actual header and reference words as well
as all instructions needed by the boundary tour. -/
def instructions {l N : Nat} (P : Dictionary l N) (V : PositiveWord l) :
    Dictionary l (N+1+l+1) := fun i =>
  if h : i.val < N then P ⟨i.val,h⟩
  else if h : i.val = N then V
  else if h : i.val < N+1+l then
    [⟨i.val-(N+1),by omega⟩]
  else []

@[simp] theorem instructions_request {l N : Nat} (P : Dictionary l N)
    (V : PositiveWord l) (j : Fin N) :
    instructions P V (requestSlot l N j) = P j := by
  simp [instructions,requestSlot]

@[simp] theorem instructions_reference {l N : Nat} (P : Dictionary l N)
    (V : PositiveWord l) :
    instructions P V (referenceSlot N l) = V := by
  simp [instructions,referenceSlot]

@[simp] theorem instructions_source {l N : Nat} (P : Dictionary l N)
    (V : PositiveWord l) (i : Fin l) :
    instructions P V (sourceSlot N i) = [i] := by
  have h : ¬ N+1+i.val < N := by omega
  have e : N+1+i.val ≠ N := by omega
  simp [instructions,sourceSlot,h,e]

@[simp] theorem instructions_empty {l N : Nat} (P : Dictionary l N)
    (V : PositiveWord l) :
    instructions P V (emptySlot N l) = [] := by
  have h : ¬ N+1+l < N := by omega
  have e : N+1+l ≠ N := by omega
  simp [instructions,emptySlot,h,e]

theorem instructions_nil {l N : Nat} (P : Dictionary l N) (V : PositiveWord l) :
    instructions P V (emptySlot N l) = [] := instructions_empty P V

/-- A common boundary tour for the explicit instruction alphabet. -/
def boundaryWord (K N l : Nat) (pos : 0 < K) : PositiveWord (N+1+l+1) :=
  Classical.choose (Boundary.choose K (N+1+l+1) pos (by omega))

theorem boundaryWord_spec (K N l : Nat) (pos : 0 < K) :
    (boundaryWord K N l pos).length ≤ Transport.budget (N+1+l+1) K ∧
      Transport.Universal K (boundaryWord K N l pos) ∧
      Nonempty (Stops (boundaryWord K N l pos)) :=
  Classical.choose_spec (Boundary.choose K (N+1+l+1) pos (by omega))

theorem boundaryWord_length (K N l : Nat) (pos : 0 < K) :
    (boundaryWord K N l pos).length ≤ Transport.budget (N+1+l+1) K :=
  (boundaryWord_spec K N l pos).1

theorem boundaryWord_universal (K N l : Nat) (pos : 0 < K) :
    Transport.Universal K (boundaryWord K N l pos) :=
  (boundaryWord_spec K N l pos).2.1

def boundaryStops (K N l : Nat) (pos : 0 < K) : Stops (boundaryWord K N l pos) :=
  Classical.choice (boundaryWord_spec K N l pos).2.2

/-- Every retained row occurrence preserves the independent normal subgroup
of shared simple and auxiliary tests. -/
theorem keep_offer {n l t m : Nat} {G : FinGroup n} {S : Fin l → Fin n}
    {H₀ : Fin n → Prop} {W : PositiveWord (t+l)} {J : Dictionary l t}
    {Z : Fin t → Fin m → PositiveWord l}
    (normal : Section.NormalIn G CosetWords.Whole H₀)
    (keep : ∀ i z, OneSplit.Keeps G S H₀ (Z i z) (J i))
    (st : Row.Slots W) (j : Fin W.length) (z : Fin m) :
    OneSplit.Keeps G S H₀ (Row.offer J Z st j z) (Row.ref J W) := by
  unfold OneSplit.Keeps
  change H₀ (Row.signal G S J Z st j z)
  rcases Batch.Sum.parts (st.label j) with ⟨i,e⟩|⟨i,e⟩
  · rw [Row.active G S J Z st e]
    exact normal.stable _ trivial _ (keep i z)
  · rw [Row.inactive G S J Z st e]
    exact normal.group.1

end SWP.RootRows
