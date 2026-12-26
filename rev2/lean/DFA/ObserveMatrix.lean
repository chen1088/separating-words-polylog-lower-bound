import DFA.ProjectiveLift
import DFA.ShortMatrix
import DFA.OutputValues

/-!
# Observing conjugation on the natural module

Lift a conjugate of a small rank change by using a table on its
class. The class generates, so all other lifts are products
up to a fixed scalar. Compress those products before using
balanced matrix products and a balanced sum.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix Sampling Circuit
variable {F I J K T : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype J]
    [Group K] [Group T] {ρ : K →* Square I F} {p : K →* T} {s : T → K}
    {A : Input T} {d e b : ℕ} {z : K}

def viewed (ρ : K →* Square I F) (s : T → K) (M : Square I F) (y : T) :=
  ρ (s y)*M*ρ (s y)⁻¹

omit [Group T] in
lemma viewed_point (ρ : K →* Square I F) (s : T → K) (z : K) (y : T) :
    viewed ρ s (ρ z) y=ρ (watch s z y).val := by
  change _ = ρ (s y*z*(s y)⁻¹)
  rw [viewed,map_mul,map_mul]

def byConj (ρ : K →* Square I F) (x : K) : K →* Square I F :=
  ρ.comp (MulAut.conj x).toMonoidHom

omit [Group T] in
lemma viewed_prod (ρ : K →* Square I F) (s : T → K) (l : List K) (y : T) :
    viewed ρ s (ρ l.prod) y=(l.map (fun i => viewed ρ s (ρ i) y)).prod := by
  simp only [viewed_point]
  exact MonoidHom.map_list_prod (byConj ρ (s y)) l

omit [Group T] in
lemma viewed_sum {X : Type} [Fintype X] (ρ : K →* Square I F) (s : T → K) (M : X → Square I F)
    (y : T) : viewed ρ s (∑ i, M i) y=∑ i, viewed ρ s (M i) y := by
  simp only [viewed,Finset.mul_sum,Finset.sum_mul]

omit [Group T] in
lemma viewed_scale (ρ : K →* Square I F) (s : T → K) (c : F) (M : Square I F) (y : T) :
    viewed ρ s (c • M) y=c • viewed ρ s M y := by
  rw [viewed,viewed,Matrix.mul_smul,Matrix.smul_mul]

omit [Group T] in
lemma seen_scale {M : Square I F} (c : F) (h : Entries A d (viewed ρ s M)) :
    Entries A d (viewed ρ s (c • M)) := by
  intro i j
  apply ((h i j).map (c • ·)).transport
  intro y
  simp only [viewed_scale,Matrix.smul_apply]

def feeBase (q m r d : ℕ) := Lookup.price (q^(2*m*r)) d 1+1

lemma separate (m : Projective ρ p) [Fintype F] (lift : RightInverse s p)
    (large : 2*Fintype.card J<Fintype.card I) (hz : Update J (ρ z)) :
    Lookup.Separates (probes T) 1 (watch s z) := by
  intro x y diff
  refine ⟨fun u => p u.val,fun h => diff (m.works large hz h),Sampling.Cost.letter ?_⟩
  have eq : (fun u : conjugates z => p u.val) ∘ watch s z=Mixed.diag T (0+1) (p z) :=
    funext (watched lift z)
  rw [eq]
  exact Mixed.diag_mem 0 1 (by decide) _

lemma short_product (m : Projective ρ p) (nonzero : p z≠1) (diam : ClassDiameter T d)
    (x : K) : ∃ l : List K, l.length ≤ d ∧
      (∀ y∈l, y∈conjugates z ∨ y⁻¹∈conjugates z) ∧ ∃ c : F, ρ x=c • ρ l.prod := by
  have inc : conjugates (p z) ⊆ p '' conjugates z := by
    rintro _ ⟨g,rfl⟩
    obtain ⟨u,rfl⟩ := m.onto g
    exact ⟨_,⟨u,rfl⟩,under_conj p _ _⟩
  obtain ⟨_,⟨l,rfl,h,k⟩,e⟩ := lift_one p (Sampling.Cost.mono (diam _ nonzero (p x)) inc)
  exact ⟨l,h,k,(m.scalar _ _).mp e.symm⟩

variable [Fintype F] [Fintype K] [IsSimpleGroup T]

def observed (F I J T : Type) [Fintype F] [Fintype I] [Fintype J] [Group T] (d : ℕ) :=
  sensor T (feeBase (Fintype.card F) (Fintype.card J) (Fintype.card I) d)

lemma small_view (m : Projective ρ p) (lift : RightInverse s p)
    (large : 2*Fintype.card J<Fintype.card I) (hz : Update J (ρ z))
    (base : Lookup.Basis (probes T) d) :
    Entries (observed F I J T d) 1 (viewed ρ s (ρ z)) := by
  have cheap := Lookup.table base (separate m lift large hz) (by decide) (hz.class_size m.faith)
  have h := computed (cheap.weaken (Nat.le_succ _))
  intro i j
  apply (h.map (fun u => ρ u.val i j)).transport
  intro y
  rw [viewed_point]

lemma all_views (m : Projective ρ p) (lift : RightInverse s p)
    (large : 2*Fintype.card J<Fintype.card I) (hz : Update J (ρ z)) (nz : p z≠1)
    (base : Lookup.Basis (probes T) d) (depth : 4*bits I≤b) (x : K) :
    Entries (observed F I J T d) (1+b*pace I F) (viewed ρ s (ρ x)) := by
  obtain ⟨l,_,allowed,c,hc⟩ := short_product m nz base.diameter x
  rw [hc]
  apply seen_scale
  have each (u : K) (hu : u∈conjugates z) : Update J (ρ u) := by
    obtain ⟨g,rfl⟩ := hu
    exact hz.conjugate g
  obtain ⟨X,_,f,w,card,len,good,eq⟩ := compress ρ _ l allowed
  have size : Fintype.card I*Fintype.card I≤2^(2*bits I) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul (bits_cap I) (bits_cap I)
  have term (i : X) : Entries (observed F I J T d) (1+2*bits I*pace I F)
      (viewed ρ s (w i • ρ (f i).prod)) := by
    apply seen_scale
    have one (u : K) (hu : u∈f i) : Entries (observed F I J T d) 1 (viewed ρ s (ρ u)) := by
      apply small_view m lift large _ base
      rcases good i _ hu with h|h
      · exact each _ h
      simpa only [inv_inv] using (each _ h).inverse
    have product := Entries.product (u:=fun u => viewed ρ s (ρ u))
      (by decide : 1≤1) (f i) ((len i).trans size) one
    exact product.transport (viewed_prod ρ s (f i))
  rw [← eq]
  have h := Entries.add_on (u:=fun i => viewed ρ s (w i • ρ (f i).prod))
    (by omega) Finset.univ (by rw [Finset.card_univ]; exact card.trans size :
      (Finset.univ : Finset X).card≤2^(2*bits I)) (fun i _ => term i)
  apply (h.transport (viewed_sum _ _ _)).more
  have le : bits F+3≤pace I F := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have a := Nat.mul_le_mul_left (2*bits I) le
  have b' := Nat.mul_le_mul_right (pace I F) depth
  nlinarith

end
end DFA.Revision.MatrixGroup
