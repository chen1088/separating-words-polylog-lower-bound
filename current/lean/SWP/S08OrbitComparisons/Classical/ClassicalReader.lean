import SWP.S08OrbitComparisons.Classical.ClassicalReaderLog

/-! # Lemma 8.32, one short word for all conjugators of the classical probes -/
namespace SWP.ClassicalReader
open SWP.PositiveWalk
open SWP.Pairing (Mat)
open SWP.SimultaneousLinear (Alphabet)
open SWP.BlockReader (Block Basis)
variable {R : Type} [Field R] {a b c d k l m n p q r t u v : Nat} {G : FinGroup n} {H : FinGroup d}
  {T : FinGroup m} {π : Fin n → Fin d} {ρ : Fin n → Fin m} {X : Fin n → Mat R r}
  {label : R → Fin q} {bits : R → Fin k → Bool} {J : Candidates.Tests R r} {B : Fin b → Block R r}
  {order : List (Fin b)}

open SWP.Restriction (Irreducible HasEigen)
open SWP.SimultaneousLinear (Embedding)
variable {E : Type} [Field E] {φ : R → E} {S : Fin a → Fin m}

variable [DecidableEq R] [DecidableEq E]

/-- The finite structural data describe the matrix group, the form tests,
the projective quotient and the chosen orthogonal basis with its local
block corrections. The length exponent depends only on the exponent in
the probe count and the constant for conjugacy class width. -/
theorem classical_reader (M : Model G H π T ρ X J S q) (basis : Basis G X B order)
    (alpha : Alphabet R q label) (onto : ∀ i, ∃ z, label z = i)
    (ext : Embedding φ) (abs : Irreducible (extend φ X) (fun g => π g = H.one))
    (split : ∀ A : Mat E r, HasEigen A) (ore : Mixed.Ore T)
    (cls : SimultaneousLinear.ClassWidth v) (hr : 0 < r) (count : a ≤ q^(c*r)) :
    ∃ z : Mixed.Word a, z.length ≤ q^(exponent c v*r) ∧ Mixed.Reader T S z := by
  have hq := alpha.two
  obtain ⟨k,kq,le,size⟩ := logs (Nat.lt_of_lt_of_le (by decide : 0 < 2) hq)
  obtain ⟨u,ur,fit,bound⟩ := logs hr
  obtain ⟨t,_,small,bits⟩ := logs M.positive
  have pk := log_pos le hq
  have cw := class_width cls M.simple (M.order_bound alpha) le
  obtain ⟨z,l,p⟩ := read M basis alpha onto ext abs split ore cw pk le hr fit small
  exact ⟨z,Nat.le_trans l (price_cap pk hr hq kq ur bound size count bits),p⟩

end SWP.ClassicalReader
