import DFA.CubicCorrection

/-!
# Correcting many kernel orbits at the price of the most expensive one

We combine independently chosen lifts by a balanced commutator tree.
No recursive diameter estimate is paid for a second time at a merge.
-/
namespace DFA.DiameterProof.Cubic
noncomputable section
open Classical Equiv Perm Finset Sampling
variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  {S : Set (Perm E)} {H : Subgroup (Perm E)} {Y : Set H} {k m n b d : ℕ}
  {π : H →* alternatingGroup F} {x : E} {D : Finset F} {U V : Finset E}

def actual (π : H →* alternatingGroup F) (D : Finset F) : above π D →* H where
  toFun a := a.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

def Kills (π : H →* alternatingGroup F) (D : Finset F) (U : Finset E) (g : above π D) :=
  target π D g ≠ 1 ∧ ∀ x ∈ U, ∀ h : Respects π D x, restrictAbove h g=1

lemma Kills.single {v : alternatingGroup (↥D)} {a : H} (e : π a=incl D v)
    (ne : v ≠ 1) (fix : Fixed (orbit π x) a.val) :
    Kills π D {x} ⟨(a,v),e⟩ := by
  refine ⟨ne,?_⟩
  intro y hy h
  rw [mem_singleton] at hy
  subst y
  apply Perm.ext
  intro z
  exact Subtype.ext (fix _ z.property)

omit [Fintype E] [DecidableEq E] in
lemma Chart.represent (h : Chart S k H Y π) (D : Finset F) (v : alternatingGroup (↥D)) :
    ∃ g : above π D, Sampling.Cost Y 1 (actual π D g) ∧ target π D g=v := by
  obtain ⟨a,c,e⟩ := h.lift (incl D v)
  exact ⟨⟨(a,v),e⟩,Sampling.Cost.letter c,rfl⟩

lemma Chart.combine (h : Chart S k H Y π) (many : 8 ≤ D.card)
    {g u : above π D} (cx : Sampling.Cost Y m (actual π D g))
    (cy : Sampling.Cost Y n (actual π D u)) (hx : Kills π D U g) (hy : Kills π D V u) :
    ∃ z, Sampling.Cost Y (2*m+2*(2+n)) (actual π D z) ∧ Kills π D (U ∪ V) z := by
  have size : 8 ≤ Fintype.card (↥D) := by rwa [Fintype.card_coe]
  letI := Alt.alt_simple size
  obtain ⟨t,ht⟩ := conjugate_noncommuting simple_diameter (Alt.alt_nonab (by omega)) hx.1 hy.1
  obtain ⟨a,ca,e⟩ := h.represent D t
  refine ⟨Sampling.bracket g (a*u*a⁻¹),?_,?_,?_⟩
  · rw [bracket_map,map_mul,map_inv,map_mul]
    exact cost_bracket cx (ca.conjugate cy)
  · rwa [bracket_map,map_mul,map_inv,map_mul,e]
  intro x tx r
  rw [bracket_map,bracket_eq]
  rcases mem_union.mp tx with t|t
  · rw [hx.2 _ t r]
    exact Commute.one_left _
  · rw [map_mul,map_inv,map_mul,hy.2 _ t r,mul_one,mul_inv_cancel]
    exact Commute.one_right _

lemma Chart.leaf (h : Chart S k H Y π) (many : 8 ≤ D.card)
    (price : LocalBound (Fintype.card E) b d) (small : ∀ x, 2^b*(orbit π x).card ≤ Fintype.card E)
    (ok : ∀ x ∈ U, Correctable π D x) (one : U.card ≤ 1) :
    ∃ g, Sampling.Cost Y (d*3+1) (actual π D g) ∧ Kills π D U g := by
  letI := alternatingGroup.nontrivial_of_three_le_card (α:=↥D) (by rw [Fintype.card_coe]; omega)
  obtain ⟨v,ne⟩ := exists_ne (1 : alternatingGroup (↥D))
  by_cases r : U.Nonempty
  · obtain ⟨x,hx⟩ := r
    obtain ⟨g,c,e,f⟩ := h.correct price (small x) (ok x hx) v
    have eq : U={x} := eq_of_subset_of_card_le (by
      intro y hy
      exact mem_singleton.mpr (card_le_one_iff.mp one hy hx))
      (by rw [card_singleton]; exact card_pos.mpr ⟨x,hx⟩)
    rw [eq]
    exact ⟨⟨(g,v),e⟩,c,Kills.single e ne f⟩
  obtain ⟨g,c,e⟩ := h.represent D v
  exact ⟨g,c.weaken (by omega),by rw [e]; exact ne,fun _ hx => (r ⟨_,hx⟩).elim⟩

theorem Chart.merge (h : Chart S k H Y π) (many : 8 ≤ D.card)
    (price : LocalBound (Fintype.card E) b d) (small : ∀ x, 2^b*(orbit π x).card ≤ Fintype.card E)
    (ok : ∀ x ∈ U, Correctable π D x) (r : ℕ) (cap : U.card ≤ 2^r) :
    ∃ m g, m+2 ≤ 4^r*(d*3+3) ∧ Sampling.Cost Y m (actual π D g) ∧ Kills π D U g := by
  induction r generalizing U with
  | zero =>
    rw [pow_zero] at cap
    obtain ⟨g,c,t⟩ := h.leaf many price small ok cap
    exact ⟨_,g,by rw [pow_zero,one_mul],c,t⟩
  | succ r ih =>
    obtain ⟨V,sub,l,r'⟩ := halve U cap
    rw [Subsingleton.elim (fun a b : E => propDecidable (a=b)) (inferInstance : DecidableEq E)] at r'
    obtain ⟨a,g,n,c,t⟩ := ih (fun x e => ok x (sdiff_subset e)) r'
    obtain ⟨j,v,i,p,q⟩ := ih (fun x e => ok x (sub e)) l
    obtain ⟨z,w,f⟩ := h.combine many c p t q
    rw [sdiff_union_of_subset sub] at f
    refine ⟨_,z,?_,w,f⟩
    rw [pow_succ',mul_assoc]
    omega


lemma Kills.nontrivial {g : above π D} (w : Kills π D U g) :
    (actual π D g).val ≠ 1 := by
  intro e
  have z : actual π D g=1 := Subtype.ext e
  have eq : π (actual π D g)=incl D (target π D g) := g.property
  apply w.1
  apply incl_injective
  rw [←eq,z,map_one,map_one]

lemma Kills.small {g : above π D} (w : Kills π D U g)
    (ok : ∀ x ∈ U, Correctable π D x) :
    (actual π D g).val.support.card ≤ Uᶜ.card := by
  apply card_le_card
  intro y hy
  apply mem_compl.mpr
  intro h
  have e := w.2 y h (ok y h).respects
  apply mem_support.mp hy
  exact congrArg Subtype.val (DFunLike.congr_fun e (⟨y,self_orbit π y⟩ : ↥(orbit π y)))

/-- The orbits can be corrected without multiplying distinct orbit diameters. -/
theorem Chart.descend (h : Chart S k H Y π) (babai : AlternatingQuotients)
    (width : 1000*bits (Fintype.card E) ≤ Fintype.card F)
    (p : 2 ≤ bits (Fintype.card E)) (pos : 0 < Fintype.card E)
    (price : LocalBound (Fintype.card E) b d)
    (small : ∀ x, 2^b*(orbit π x).card ≤ Fintype.card E) :
    Witness S (4^bits (Fintype.card E) * (d*3+3) * k) := by
  obtain ⟨D,U,num,miss,ok⟩ := common_set babai width pos p h.onto
  obtain ⟨m,g,t,c,z⟩ := h.merge num.ge price small ok _
    ((card_le_univ U).trans (bits_up _).le)
  refine ⟨_,h.price (c.weaken ((Nat.le_add_right m 2).trans t)),z.nontrivial,?_⟩
  have l := z.small ok
  omega

end
end DFA.DiameterProof.Cubic
