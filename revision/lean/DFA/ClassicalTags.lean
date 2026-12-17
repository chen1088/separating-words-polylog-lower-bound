import DFA.FieldCodes

/-!
# Uniqueness of the simple group described by a mark

The mark distinguishes four families. The natural dimension fixes
the split rank once we know the dimension of the residual form.
-/
namespace DFA.Revision.ClassicalData
noncomputable section
open Classical Function Matrix Sampling Verification Verification.Models
open MatrixGroup
variable {F L T U : Type} [Field F] [Field L] [Fintype F] [Fintype L]
    [Group T] [Group U] {q d k n r : ℕ} {j : Mark q}

def unitType (T F : Type) [Group T] [Field F] (q d : ℕ) :=
  ∃ b, b^2=q ∧ ∃ σ : F →+* F, (∀ x, σ x=x^b) ∧
    Verification.Models.Projective (isometries σ
      (hermitian (Coord (Models.width d)) (Fin (d%2)) F)) T

def orthType (T : Type) [Group T] (d : ℕ) (c : Fintype.card F=q) (j : Mark q) :=
  ∃ k r, r=(if j.1=3 then 1 else 2) ∧ d=2*(k+1)+r ∧
    ∃ p : r≤2, ∃ D : Square (Fin r) F, encode c p D=j.2 ∧
      Verification.Models.Projective (commutator (orthogonal (splitMatrix (Coord k) D))) T

def description (T : Type) [Group T] (d : ℕ) (c : Fintype.card F=q) (j : Mark q) :=
  if j.1=0 then Models.Linear T F d
  else if j.1=1 then unitType T F q d
  else if j.1=2 then Models.Symplectic T F (d/2)
  else orthType T d c j

def tag (T : Type) [Group T] (q d : ℕ) (j : Mark q) :=
  IsSimpleGroup T ∧ Nonabelian T ∧
    ∃ F : Type, ∃ (_ : Field F) (_ : Fintype F) (c : Fintype.card F=q), description T d c j

variable [IsSimpleGroup T] [IsSimpleGroup U]

omit [Fintype F] [Fintype L] in
lemma same_unit (na : Nonabelian U) (e : F ≃+* L)
    (a : unitType T F q d) (b : unitType U L q d) : Nonempty (T ≃* U) := by
  obtain ⟨u,hu,σ,hs,x⟩ := a
  obtain ⟨v,hv,τ,ht,y⟩ := b
  have eq : u=v := (Nat.pow_left_inj (by decide : 2≠0)).mp (hu.trans hv.symm)
  subst v
  have h (z : F) : e (σ z)=τ (e z) := by rw [hs,ht,map_pow]
  exact unique x y (formEquiv e h (herm_eq e)) na

lemma same_orth (na : Nonabelian U) {c : Fintype.card F=q} {g : Fintype.card L=q}
    (a : orthType T d c j) (b : orthType U d g j) : Nonempty (T ≃* U) := by
  obtain ⟨k,r,hr,hd,p,D,dc,x⟩ := a
  obtain ⟨m,t,ht,he,z,E,ec,y⟩ := b
  have et : r=t := hr.trans ht.symm
  clear hr ht
  subst t
  have em : m=k := by omega
  subst m
  exact unique x y (omegaEquiv (across c g) (split_eq _ (entries (dc.trans ec.symm)))) na

lemma same (na : Nonabelian U) {c : Fintype.card F=q} {g : Fintype.card L=q}
    (a : description T d c j) (b : description U d g j) : Nonempty (T ≃* U) := by
  unfold description at a b
  by_cases h0 : j.1=0
  · rw [if_pos h0] at a b
    exact unique a b (slEquiv _ (across c g)) na
  rw [if_neg h0] at a b
  by_cases h1 : j.1=1
  · rw [if_pos h1] at a b
    exact same_unit na (across c g) a b
  rw [if_neg h1] at a b
  by_cases h2 : j.1=2
  · rw [if_pos h2] at a b
    exact unique a b (formEquiv (across c g) (fun _ => rfl) (alt_eq _)) na
  rw [if_neg h2] at a b
  exact same_orth na a b

omit [IsSimpleGroup T] [IsSimpleGroup U] in
theorem tag_unique (a : tag T q d j) (b : tag U q d j) : Nonempty (T ≃* U) := by
  obtain ⟨_,_,F,_,_,c,x⟩ := a
  obtain ⟨_,na,L,_,_,g,y⟩ := b
  exact same na x y

end
end DFA.Revision.ClassicalData
