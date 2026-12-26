import SWP.S06FactorActions.Models.BlockReaderMix

/-! # Lemma 8.32, reading the block factors by successive low rank updates -/
namespace SWP.BlockReader
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat)
open SWP.MatrixReader (FieldAlphabet)
variable {R : Type} [Field R] {a b h k l n q r t u w : Nat} {G : FinGroup n} {X : Fin n → Mat R r}
  {g p : Fin n} {x : Vec R r}

open SWP.SimultaneousLinear (Alphabet)
variable {label : R → Fin q}
variable {Ω ι : Type} {I : Ω → ι → Bool} {T : Ω → Fin n}
variable {B' : Fin a → Block R r}

def depth (h k u r : Nat) := budget (start h k u) k (r+1)+1+k

variable {order : List (Fin a)} {bits : R → Fin k → Bool}
variable [DecidableEq R]

theorem inputs (rep : Rep G X) (K : FieldAlphabet R k) (alpha : Alphabet R q label)
    (le : q ≤ 2^k) (pos : 0 < k) (fit : r ≤ 2^u) (sep : CosetReader.Separates bits)
    (L : Program B' G X label) (p : Read I h X T)
    (b : Read I h X (fun w => G.inv (T w))) :
    CosetReader.Input I (depth h k u r) X label bits (fun w => factor L (T w)) :=
  ⟨alpha,fun _ _ => rep.faith,fun _ _ => small_factor L _ _,le,sep,
    fun i j l t => (output_bits rep K alpha le pos L (initial rep K fit p b) i j l).bit
      (fun x => bits x t)⟩

/-- One fixed list of positions and one factor table for all candidate
matrices. At a step the rectangular block has at most four columns.
Each query needs either no change or a pair of short dot products.
Consequently the depth after initialization grows by at most 49k per
block, without solving a recursion for bisections. -/
theorem block_factors (b : Basis G X B' order) (rep : Rep G X)
    (K : FieldAlphabet R k) (alpha : Alphabet R q label)
    (le : q ≤ 2^k) (pos : 0 < k) (fit : r ≤ 2^u) (sep : CosetReader.Separates bits) :
    ∃ (A : Fin n → Position a → Fin n) (l : List (Position a)),
      l.length ≤ r ∧ (∀ g, CosetReader.product G (A g) l = g) ∧
      (∀ g i, Restriction.Bound (X (A g i)) 4) ∧
      ∀ {Ω ι : Type} {I : Ω → ι → Bool} {h} {T : Ω → Fin n}, Read I h X T →
        Read I h X (fun w => G.inv (T w)) →
        CosetReader.Input I (depth h k u r) X label bits (fun w => A (T w)) := by
  obtain ⟨L⟩ := b.program alpha
  exact ⟨factor L,positions order,(count order).symm ▸ b.cost,b.product rep L,small_factor L,
    fun p q => inputs rep K alpha le pos fit sep L p q⟩

end SWP.BlockReader
