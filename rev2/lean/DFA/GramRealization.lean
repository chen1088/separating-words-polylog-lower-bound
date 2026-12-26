import DFA.PairedOrder

/-!
# Sesquilinear forms and their special isometry groups

Translate the matrix equation for pullback into preservation of
pairings, using the involution in the first argument.
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
open MatrixGroup
variable {I F K T : Type} [Field F] [Fintype I] [DecidableEq I]
    [Group K] [Group T] {q d : ℕ}
variable {σ : F →+* F} {M : Square I F}

def gram (σ : F →+* F) (M : Square I F) (x : V I F) : V I F →ₗ[F] F where
  toFun y := (σ ∘ x) ⬝ᵥ M *ᵥ y
  map_add' u v := by rw [mulVec_add,dotProduct_add]
  map_smul' a v := by rw [mulVec_smul,dotProduct_smul]; rfl

lemma left_axis (i : I) (v : V I F) :
    gram σ M (axis F i) v=(M *ᵥ v) i := by
  have eq : σ ∘ axis F i=Pi.single i (1:F) := by
    ext j
    change σ (axis F i j)=axis F i j
    by_cases h : j=i <;> simp [axis_val,h]
  change _ ⬝ᵥ _=_
  rw [eq,single_dotProduct,one_mul]

lemma gram_entry (i j : I) :
    gram σ M (axis F i) (axis F j)=M i j := by rw [left_axis,entry]

lemma compatible (A : SL I F) (x y : V I F) :
    gram σ (pull σ M A) x y=gram σ M (A.val *ᵥ x) (A.val *ᵥ y) := by
  have eq : σ ∘ (A.val *ᵥ x)=(SpecialLinearGroup.map σ A).val *ᵥ (σ ∘ x) :=
    funext (RingHom.map_mulVec σ A.val x)
  change (σ ∘ x) ⬝ᵥ (pull σ M A) *ᵥ y=(σ ∘ (A.val *ᵥ x)) ⬝ᵥ _
  rw [eq,Models.pull,← mulVec_mulVec,← mulVec_mulVec,Matrix.dotProduct_mulVec,vecMul_transpose]

lemma matching (H : Geometry I F) (e : H.B=gram σ M) (q : ∀ x, H.Q x=0) :
    Match (preserving H) (isometries σ M).subtype := by
  intro A
  constructor
  · intro h
    have u (x y) : gram σ (pull σ M A) x y=gram σ M x y := by
      rw [compatible,← e]
      exact h.1 x y
    have v : A∈isometries σ M := by
      change pull σ M A=M
      ext i j
      simpa only [gram_entry] using u (axis F i) (axis F j)
    exact ⟨⟨A,v⟩,rfl⟩
  rintro ⟨⟨x,hx⟩,rfl⟩
  constructor
  · intro u v
    change H.B (x.val *ᵥ u) (x.val *ᵥ v)=H.B u v
    rw [e,← compatible,show pull σ M x=M from hx]
  exact fun x => (q _).trans (q x).symm

omit [DecidableEq I] in
lemma symmetry (s : F) (invol : ∀ x, σ (σ x)=x)
    (eq : ∀ i j, M i j=s*σ (M j i)) (x y : V I F) :
    gram σ M x y=s*σ (gram σ M y x) := by
  change (σ ∘ x) ⬝ᵥ M *ᵥ y=s*σ ((σ ∘ y) ⬝ᵥ M *ᵥ x)
  simp only [dotProduct,mulVec,Function.comp_apply,Finset.mul_sum,map_sum,map_mul,invol]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl fun i _ => ?_)
  rw [eq i j]
  ring

lemma separation (inv : M*M=1 ∨ M*M= -1) (x : V I F)
    (h : ∀ y, gram σ M y x=0) : x=0 := by
  have zero : M *ᵥ x=0 := funext fun i => (left_axis (σ:=σ) i x).symm.trans (h _)
  have z : (M*M) *ᵥ x=0 := by rw [← mulVec_mulVec,zero,mulVec_zero]
  rcases inv with e|e
  · rwa [e,one_mulVec] at z
  rwa [e,neg_mulVec,one_mulVec,neg_eq_zero] at z

def gram_space (σ : F →+* F) (M : Square I F) (s : F)
    (inv : M*M=1 ∨ M*M= -1) (invol : ∀ x, σ (σ x)=x)
    (eq : ∀ i j, M i j=s*σ (M j i))
    (kind : (∀ x, gram σ M x x=0) ∨ ∃ t, t+σ t≠0) : Geometry I F :=
  ⟨σ,invol,s,gram σ M,symmetry s invol eq,separation inv,fun _ => 0,.inl ⟨fun _ => rfl,kind⟩⟩

lemma gram_pair {H : Geometry I F} (e : H.B=gram σ M) (zero : ∀ x, H.Q x=0)
    (i j : I) (a : M i i=0) (b : M j j=0) (c : M i j=1)
    (side : ∀ k, k≠i → k≠j → M i k=0 ∧ M j k=0) :
    H.Pair i j := by
  exact ⟨⟨by rw [e,gram_entry,a],zero _⟩,⟨by rw [e,gram_entry,b],zero _⟩,
    by rw [e,gram_entry,c],fun k ki kj => by rw [e,gram_entry,gram_entry]; exact side k ki kj⟩

end
end DFA.Revision.ClassicalData
