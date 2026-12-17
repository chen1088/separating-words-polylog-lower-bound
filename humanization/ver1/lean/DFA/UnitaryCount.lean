import DFA.FieldTrace
import DFA.HyperbolicForm
import DFA.OppositeBlocks

/-!
# Lower bound for projective unitary groups

On m hyperbolic pairs and a residual space of dimension j, one
unipotent subgroup has q^(m²+2mj) explicit parameters. Counting
opposite subgroups doubles the exponent.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function Classical

variable {I J K L T : Type} [Field K] [Field L] [Group T] {q : ℕ} {σ : L →+* L}

lemma skew_adjoint (e : K →+* L) (fix : ∀ x, σ (e x)=e x) (inv : Involutive σ)
    (b : L) (A : Matrix I I K) : transposeMap σ (skew e σ b A) = -skew e σ b A := by
  ext i j
  change σ (b*e (A j i) - σ b*e (A i j)) = -(b*e (A i j) - σ b*e (A j i))
  rw [_root_.map_sub,_root_.map_mul,_root_.map_mul,inv,fix,fix,neg_sub]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c : L} {D : Matrix J J L}

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
lemma cross_injective (e : K →+* L) (nz : c ≠ 0) {b : L} (tr : b+σ b=1) (diff : b≠σ b)
    (D : Matrix J J L) (x y : Matrix J I L × Matrix I I K)
    (m : cross σ c b D x.1 (skew e σ b x.2) = cross σ c b D y.1 (skew e σ b y.2))
    (eq : x.1 = y.1) : x=y := by
  refine Prod.ext eq (skew_injective e tr diff ?_)
  unfold cross at m
  rw [eq] at m
  have same := congrArg (fun A => σ c • A) m
  simpa only [smul_inv_smul₀ ((map_ne_zero σ).mpr nz), sub_left_inj] using same

theorem unitary_lower [Fintype K] [Fintype L] [Fintype T] [Nonempty I]
    (lo : 2≤q) (card : Fintype.card K=q) (degree : Fintype.card L=q^2) (e : K →+* L)
    (frob : ∀ x, σ x=x^q) (nz : c≠0) (herm : transposeMap σ D=D)
    (h : ScalarImage (isometries σ (gram I σ c D)).subtype T) :
    let m := Fintype.card I
    let j := Fintype.card J
    q^(2*m^2+4*m*j) ≤ Fintype.card T := by
  have inv := frobenius_involution degree frob
  have fix (x : K) := (frob (e x)).trans (subfield_fixed card e x)
  obtain ⟨b,tr,diff⟩ := trace_one inv (moved_element lo degree frob)
  let P := Matrix J I L × Matrix I I K
  let Z (x : P) := skew e σ b x.2
  let G := isometries σ (gram I σ c D)
  let u (x : P) : G := ⟨above (cross σ c b D x.1 (Z x)) (side σ c D x.1) x.1,
    above_pull inv nz tr herm (skew_adjoint e fix inv b x.2) _⟩
  let d (x : P) : G := ⟨below (cross σ (σ c) b D x.1 (Z x)) (side σ (σ c) D x.1) x.1,
    below_pull inv nz tr herm (skew_adjoint e fix inv b x.2) _⟩
  have count := h.count G.subtype_injective u d (fun _ : Unit => (1:G))
    (fun x => cross σ c b D x.1 (Z x)) (fun x => cross σ (σ c) b D x.1 (Z x))
    (fun x => side σ c D x.1) (fun x => side σ (σ c) D x.1)
    Prod.fst Prod.fst (fun _ => 1) (fun _ => 1)
    (fun _ => rfl) (fun _ => rfl) (fun _ => blocks_one.symm)
    (cross_injective e nz tr diff D) (cross_injective e ((map_ne_zero σ).mpr nz) tr diff D)
    (fun _ _ _ => Subsingleton.elim _ _) (Classical.arbitrary I) (fun _ => Matrix.one_apply_eq _)
  apply le_trans _ count
  simp only [P, Fintype.card_prod,Fintype.card_unit,one_mul,matrix_card,degree,card,
    ← pow_mul,← pow_add]
  exact le_of_eq (congrArg (q^·) (by ring))

end
end DFA.Verification.Models
