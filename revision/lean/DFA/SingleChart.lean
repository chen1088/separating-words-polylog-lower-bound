import DFA.OrbitLoss

/-!
# Selecting a single eight-point chart

Pass to the inverse image of one direct factor by Schreier generators.
The kernel is unchanged. Every orbit correction and commutator can now
use the single-quotient lemmas.
-/
namespace DFA.DiameterProof.Packing
noncomputable section
open Classical Function Equiv Perm Subgroup Sampling Descent Cubic Finset
abbrev Eight := alternatingGroup (Fin 8)

variable {E I : Type} {H : Subgroup (Perm E)} {S : Set (Perm E)} {Y : Set H}
  {p : H →* (I → Eight)} {i : I} {k d b : ℕ}

def embedAxis (p : H →* (I → Eight)) (i : I) : axis p i →* Perm E :=
  H.subtype.comp (axis p i).subtype

lemma below (p : H →* (I → Eight)) (i : I) : (embedAxis p i).range ≤ H := by
  rintro _ ⟨g,rfl⟩
  exact g.val.property

def into (p : H →* (I → Eight)) (i : I) := Subgroup.inclusion (below p i)

def part (p : H →* (I → Eight)) (i : I) : (embedAxis p i).range →* Eight :=
  (coord p i).comp (into p i)

lemma into_mem (p : H →* (I → Eight)) (i : I) (g : (embedAxis p i).range) :
    into p i g ∈ axis p i := by
  obtain ⟨a,h⟩ := g.property
  have e : into p i g=a.val := Subtype.ext h.symm
  exact e.symm ▸ a.property

lemma into_ker (p : H →* (I → Eight)) (i : I) {g : (embedAxis p i).range}
    (m : g ∈ (part p i).ker) : p (into p i g)=1 :=
  axis_ker (into_mem _ _ _) m

structure Multi (S : Set (Perm E)) (k : ℕ) (Y : Set H) (p : H →* (I → Eight)) : Prop where
  gen : Subgroup.closure Y=⊤
  short : ∀ g ∈ Y, Sampling.Cost S k g.val
  lift : ∀ a, ∃ g ∈ Y, p g=a

lemma Multi.onto (h : Multi S k Y p) : Surjective p := by
  intro a
  obtain ⟨g,_,e⟩ := h.lift a
  exact ⟨g,e⟩

lemma Multi.chart (h : Multi S k Y p) (i : I) :
    ∃ Z, Chart S (3*k) (embedAxis p i).range Z (part p i) := by
  let m := (embedAxis p i).rangeRestrict
  let A := schreier Y (axis p i) 1
  have gen : Subgroup.closure A=⊤ := by
    apply schreier_generates h.gen
    intro g
    obtain ⟨a,c,e⟩ := h.lift (p g)
    exact ⟨a,Sampling.Cost.letter c,axis_of_ker p i (by
      rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel])⟩
  refine ⟨m '' A,?_,?_,?_⟩
  · rw [← MonoidHom.map_closure,gen,←MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr (embedAxis p i).rangeRestrict_surjective
  · rintro _ ⟨g,a,rfl⟩
    have c : Sampling.Cost Y 3 g.val := a
    apply (c.project H.subtype).bind
    rintro _ ⟨u,hu,rfl⟩
    exact h.short _ hu
  intro z
  obtain ⟨g,c,e⟩ := h.lift (Pi.mulSingle i z)
  have l : g ∈ axis p i := fun j ne => by rw [e]; exact Pi.mulSingle_eq_of_ne ne _
  let v : axis p i := ⟨g,l⟩
  have a : v ∈ A := (Sampling.Cost.letter c).weaken (by decide : 1≤3)
  exact ⟨m v,⟨v,a,rfl⟩,show p g i=z by rw [e]; exact Pi.mulSingle_eq_same _ _⟩

variable [Fintype E] [DecidableEq E] [Fintype I]

omit [Fintype I] in
lemma axis_correction {x : E} (h : FixesBlock p H.subtype x i) :
    Correctable (part p i) univ x := by
  intro v
  obtain ⟨g,a,t,u⟩ := h (incl univ v)
  let w : axis p i := ⟨g,a⟩
  refine ⟨(embedAxis p i).rangeRestrict w,t,?_⟩
  intro y hy
  obtain ⟨z,l,rfl⟩ := mem_orbit.mp hy
  exact u (into p i z) (into_ker p i l)

theorem Multi.choose (h : Multi S k Y p) (len : CoarseLength)
    (pos : 0<Fintype.card E) (width : 1000*bits (Fintype.card E) ≤ Fintype.card I)
    {A : Finset E} (fix : ∀ g ∈ p.ker, Fixed A g.val) :
    ∃ (U : Subgroup (Perm E)) (Z : Set U) (q : U →* Eight),
      Chart S (3*k) U Z q ∧ (∀ g ∈ q.ker, Fixed A g.val) ∧
      ∃ V : Finset E, 50*Vᶜ.card ≤ 8*Fintype.card E ∧
        ∀ x ∈ V, Correctable q univ x := by
  haveI := Alt.alt_simple (E:=Fin 8) (by simp)
  obtain ⟨i,V,c,t⟩ := one_good len (Alt.alt_nonab (E:=Fin 8) (by simp))
    h.onto H.subtype pos width
  rw [Subsingleton.elim (fun a b : E => propDecidable (a=b)) (inferInstance : DecidableEq E)] at c
  obtain ⟨Z,z⟩ := h.chart i
  exact ⟨_,_,_,z,fun g hg => fix (into p i g) (into_ker p i hg),
    V,c,fun _ hx => axis_correction (t _ hx)⟩

omit [Fintype I] in
theorem descend {q : H →* Eight} (h : Chart S k H Y q) (V : Finset E)
    (miss : 50*Vᶜ.card ≤ 8*Fintype.card E) (ok : ∀ x ∈ V, Correctable q univ x)
    (price : LocalBound (Fintype.card E) b d)
    (small : ∀ x, 2^b*(orbit q x).card ≤ Fintype.card E) :
    Witness S (4^bits (Fintype.card E) * (d*3+3) * k) := by
  obtain ⟨m,g,t,c,z⟩ := h.merge (by simp) price small ok _
    ((card_le_univ V).trans (bits_up _).le)
  refine ⟨_,h.price (c.weaken ((Nat.le_add_right m 2).trans t)),z.nontrivial,?_⟩
  have := z.small ok
  omega

end
end DFA.DiameterProof.Packing
