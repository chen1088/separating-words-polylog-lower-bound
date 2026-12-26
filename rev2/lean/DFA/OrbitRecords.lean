import DFA.OrbitTests

/-!
# Counting the simultaneous group by scalar observations

Matching records give the same value for an entry of every
word. For a generator this follows by transporting a column and
its image under the update. Products and inverses then preserve
the same relation on columns. We do not need representatives
of conjugacy classes in a general linear group.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix
variable {F I J K C : Type} [Field F] [Fintype I] [DecidableEq I]
    [Fintype J] [Group K] [Group C]
    {a : C →* K} {ρ : K →* Square I F}

namespace Factors
variable (D : Factors a ρ J) {p t : Point K I}

lemma apply_slice (x : K) (n : ℕ) (c : C) (v : I → F) :
    run ρ (Mixed.diag K n (a c) x) v =
      v+run ρ (x^n) ((D.U c).mulVecLin ((D.V c).mulVecLin (run ρ (x⁻¹^n) v))) := by
  change run ρ (x^n*a c*(x^n)⁻¹) v=_
  have e (w : I → F) : run ρ (a c) w=w+(D.U c).mulVecLin ((D.V c).mulVecLin w) := by
    rw [run,sub_eq_iff_eq_add'.mp (D.eq c),mulVecLin_apply,add_mulVec,one_mulVec,
      mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]
  rw [inv_pow,run_mul,run_mul,e,map_add,← run_mul,mul_inv_cancel,run_one]

lemma preserve (eq : D.record p=D.record t) (n : ℕ) (c : C)
    {v w : I → F} (h : D.Match p t v w) :
    D.Match p t (run ρ (Mixed.diag K n (a c) p.1) v)
      (run ρ (Mixed.diag K n (a c) t.1) w) := by
  have same : (D.V c).mulVecLin (run ρ (p.1⁻¹^n) v) =
      (D.V c).mulVecLin (run ρ (t.1⁻¹^n) w) :=
    funext fun j => h (some (c,j)) n
  rw [D.apply_slice,D.apply_slice,same]
  intro u m
  rw [map_add,map_add,map_add,map_add,h u m,D.columns eq n c _ u m]

variable [Fintype K]

def preserves (p t : Point K I) (y : K → K) :=
  ∀ v w, D.Match p t v w → D.Match p t (run ρ (y p.1) v) (run ρ (y t.1) w)

theorem through (eq : D.record p=D.record t) (y : K → K) (hy : y∈Orbit.system a) :
    D.preserves p t y := by
  have one : D.preserves p t 1 := by
    intro v w h
    simpa only [Pi.one_apply,run_one] using
      (show D.Match p t (run ρ 1 v) (run ρ 1 w) by rw [run_one,run_one]; exact h)
  have mul (f g : K → K) (hf : D.preserves p t f) (hg : D.preserves p t g) :
      D.preserves p t (f*g) := by
    intro v w h
    rw [Pi.mul_apply,Pi.mul_apply,run_mul,run_mul]
    exact hf _ _ (hg _ _ h)
  change y∈Subgroup.closure {u | ∃ n, ∃ c : C, u=Mixed.diag K n (a c)} at hy
  induction hy using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨n,c,rfl⟩ := hz
    exact fun _ _ => D.preserve eq n c
  | one => exact one
  | mul f g _ _ hf hg => exact mul f g hf hg
  | inv f _ hf =>
    have all (n : ℕ) : D.preserves p t (f^n) := by
      induction n with
      | zero => rw [pow_zero]; exact one
      | succ n ih => rw [pow_succ]; exact mul _ _ ih hf
    have pos : 0<Fintype.card (K → K) := Fintype.card_pos
    have id : f⁻¹=f^(Fintype.card (K → K)-1) := by
      rw [inv_eq_iff_mul_eq_one,← pow_succ',Nat.sub_add_cancel pos,pow_card_eq_one]
    rw [id]
    exact all _

def entry (ρ : K →* Square I F) (y : Orbit.system a) (p : Point K I) :=
  ρ (y.val p.1) p.2.1 p.2.2

lemma same_entry (eq : D.record p=D.record t) (y : Orbit.system a) :
    entry ρ y p=entry ρ y t := by
  have h := D.finish (D.through eq y.val y.property _ _ (D.start eq))
  rwa [run_entry,run_entry] at h

def label (y : Orbit.system a) (r : Record C J I F) :=
  if h : ∃ p, D.record p=r then entry ρ y h.choose else 0

lemma label_at (y : Orbit.system a) (p : Point K I) :
    D.label y (D.record p)=entry ρ y p := by
  unfold label
  split
  · rename_i h
    exact D.same_entry h.choose_spec y
  rename_i bad
  exact (bad ⟨p,rfl⟩).elim

lemma injective (faith : Injective ρ) : Injective D.label := by
  intro y z e
  apply Subtype.ext
  funext x
  apply faith
  ext i j
  exact (D.label_at y (x,i,j)).symm.trans
    ((congrFun e (D.record (x,i,j))).trans (D.label_at z (x,i,j)))

def countRate (s m : ℕ) := 4*(s*m+1)^2

lemma record_card (C J I F : Type) [Fintype C] [Fintype J] [Fintype I] [Fintype F] :
    Nat.card (Record C J I F) =
      Fintype.card F^(countRate (Fintype.card C) (Fintype.card J)*Fintype.card I) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Record,Port,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,← pow_mul]
  unfold countRate
  congr 1
  ring

include D in
theorem card [Fintype C] [Fintype F] (faith : Injective ρ) :
    Fintype.card (Orbit.system a) ≤ Fintype.card F^
      (Fintype.card F^(countRate (Fintype.card C) (Fintype.card J)*Fintype.card I)) := by
  letI : Fintype (Record C J I F) := Fintype.ofFinite _
  have cnt := record_card C J I F
  rw [Nat.card_eq_fintype_card] at cnt
  apply (Fintype.card_le_of_injective D.label (D.injective faith)).trans
  rw [Fintype.card_fun,cnt]

end Factors
end
end DFA.Revision.MatrixGroup
