import DFA.QuotientBlocks
import DFA.CubicLength

/-!
# Counting simple quotients of a transitive group

For the diameter proof one can pack disjoint eight-point sets before
taking any quotient. Thus only the number of independent quotients
matters. The composition length estimate on primitive groups suffices.
-/

namespace DFA.DiameterProof.Packing
open Classical Function Equiv Subgroup Descent Sampling Finset Cubic.Factors
noncomputable section

variable {G T B I : Type} [Group G] [Group T] [Group B]
  {s t : Finset I} {p : I → G →* T} {c n d : ℕ}

/-- Count a kernel only once. -/
structure Separate (p : I → G →* T) (s : Finset I) : Prop where
  onto : ∀ i ∈ s, Surjective (p i)
  apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ (p i).ker ≤ (p j).ker

lemma Separate.sub (h : Separate p s) (le : t ⊆ s) : Separate p t :=
  ⟨fun _ e => h.onto _ (le e),fun _ e _ f => h.apart _ (le e) _ (le f)⟩

lemma Separate.pass (h : Separate p s) (f : G →* B)
    (le : ∀ i ∈ s, f.ker ≤ (p i).ker) :
    ∃ q : I → f.range →* T, Separate q s := by
  have lift (i : I) : ∃ q : f.range →* T, i ∈ s →
      Surjective q ∧ ∀ g, q (f.rangeRestrict g) = p i g := by
    by_cases a : i ∈ s
    · obtain ⟨q,r⟩ := factors (h.onto i a) (le i a)
      exact ⟨q,fun _ => r⟩
    exact ⟨1,fun e => (a e).elim⟩
  choose q good using lift
  refine ⟨q,fun i e => (good i e).1,?_⟩
  intro i a j b ne inc
  apply h.apart i a j b ne
  intro g hg
  rw [MonoidHom.mem_ker,← (good j b).2 g]
  exact inc (show f.rangeRestrict g ∈ (q i).ker from
    ((good i a).2 g).trans (MonoidHom.mem_ker.mp hg))

variable [IsSimpleGroup T]

/-- Restricting to a normal subgroup preserves distinctness among
the kernels whose maps still have nontrivial image. -/
lemma Separate.still (h : Separate p s) (na : Nonabelian T)
    (M : Subgroup G) [M.Normal] (L : Subgroup G) (ml : M ≤ L)
    (live : ∀ i ∈ s, ¬ M ≤ (p i).ker) :
    Separate (fun i => (p i).comp L.subtype) s := by
  have full (i) (a : i ∈ s) := (either (h.onto i a) M).resolve_left (live i a)
  constructor
  · intro i a y
    obtain ⟨g,t⟩ := full i a y
    exact ⟨⟨g.val,ml g.property⟩,t⟩
  intro i a j b ne le
  have sj := h.onto j b
  have pass := (either sj (p i).ker).resolve_left (h.apart i a j b ne)
  obtain ⟨z,nz⟩ := exists_ne (1 : T)
  obtain ⟨g,e⟩ := meet sj na (full j b) pass z
  have v : (⟨g.val,ml g.property.1⟩ : L) ∈ ((p i).comp L.subtype).ker := g.property.2
  exact nz (e.symm.trans (MonoidHom.mem_ker.mp (le v)))

theorem series_count (na : Nonabelian T) (series : Descent.Factors G c)
    (h : Separate p s) : s.card ≤ c := by
  induction series generalizing s with
  | trivial G =>
    by_contra! lt
    obtain ⟨i,hi⟩ := card_pos.mp lt
    haveI : Subsingleton T := ⟨fun x y => by
      obtain ⟨a,rfl⟩ := h.onto _ hi x
      obtain ⟨b,rfl⟩ := h.onto _ hi y
      rw [Subsingleton.elim a b]⟩
    exact false_of_nontrivial_of_subsingleton T
  | @next G S _ _ _ _ f onto c _ ih =>
    let t := s.filter fun i => f.ker ≤ (p i).ker
    have sub : t ⊆ s := filter_subset _ _
    have eq (i) (a : i ∈ t) : (p i).ker = f.ker := by
      obtain ⟨b,le⟩ := mem_filter.mp a
      apply le_antisymm _ le
      rcases either onto (p i).ker with x|x
      · exact x
      obtain ⟨z,nz⟩ := exists_ne (1 : T)
      obtain ⟨g,eg⟩ := h.onto i b z
      obtain ⟨k,ek⟩ := x (f g)
      have e : g*k.val⁻¹ ∈ f.ker := by
        rw [MonoidHom.mem_ker,map_mul,map_inv,show f k.val=f g from ek,mul_inv_cancel]
      have v := MonoidHom.mem_ker.mp (le e)
      rw [map_mul,map_inv,eg,MonoidHom.mem_ker.mp k.property,inv_one,mul_one] at v
      exact (nz v).elim
    have one : t.card ≤ 1 := by
      apply card_le_one.mpr
      intro i a j b
      by_contra ne
      exact h.apart _ (sub a) _ (sub b) ne (by rw [eq i a,eq j b])
    have tail := (h.sub (sdiff_subset (t:=t))).still na f.ker f.ker le_rfl
      (fun i a le => (mem_sdiff.mp a).2 (mem_filter.mpr ⟨(mem_sdiff.mp a).1,le⟩))
    have := ih tail
    have := card_sdiff_add_card_eq_card sub
    omega


variable {u : G →* Descent.Sym n} {r : G →* Descent.Sym d} {b : Fin n → Fin d}

omit [IsSimpleGroup T] in
lemma on_any_block {p : G →* T} (tr : Descent.Transitive u)
    (eq : Commutes u r b) (onto : Surjective b) (i j : Fin d)
    (inc : (restrict eq i).ker ≤ (p.comp r.ker.subtype).ker) :
    (restrict eq j).ker ≤ (p.comp r.ker.subtype).ker := by
  obtain ⟨x,hx⟩ := onto i
  obtain ⟨y,hy⟩ := onto j
  obtain ⟨g,hg⟩ := tr x y
  have e : r g i=j := by rw [←hx,←eq,hg,hy]
  intro a ha
  let a' : r.ker := ⟨g⁻¹*a.val*g,r.normal_ker.conj_mem' _ a.property g⟩
  have f : restrict eq i a'=1 := by
    apply Perm.ext
    intro z
    have m : b (u g z.val)=j := by rw [eq,z.property,e]
    let v : {x // b x=j} := ⟨_,m⟩
    have t : u a.val (u g z.val) = u g z.val :=
      congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp ha) v)
    apply Subtype.ext
    change u (g⁻¹*a.val*g) z.val=z.val
    rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,t,Perm.inv_apply_self]
  have a'1 : p (g⁻¹*a.val*g)=1 := inc (show a' ∈ (restrict eq i).ker from f)
  rw [map_mul,map_mul,map_inv,mul_assoc,inv_mul_eq_one] at a'1
  change p a.val=1
  exact mul_right_cancel (b:=p g) (by rw [one_mul]; exact a'1.symm)

lemma all_factors_block (tr : Descent.Transitive u) (inj : Injective u)
    (eq : Commutes u r b) (onto : Surjective b) (na : Nonabelian T) (i : Fin d)
    (h : Separate p s) (live : ∀ j ∈ s, ¬ r.ker ≤ (p j).ker) :
    ∃ q : I → (number (inside eq i)).range →* T, Separate q s := by
  have h' := h.still na r.ker _ (in_keep r i) live
  apply h'.pass
  intro j a
  have full := (either (h.onto j a) r.ker).resolve_left (live j a)
  obtain ⟨t,inc⟩ := one_factor full na (fun t => (restrict eq t).ker)
    (fun _ => inferInstance) (Cubic.Factors.detects eq inj)
  intro g hg
  exact inside_kernel na eq full i (on_any_block tr eq onto t i inc)
    ((number_one _ g).mp hg)

lemma range_trans (tr : Descent.Transitive u) : Descent.Transitive u.range.subtype := by
  intro x y
  obtain ⟨g,hg⟩ := tr x y
  exact ⟨u.rangeRestrict g,hg⟩

lemma numbered_trans {E : Type} [Fintype E] {f : G →* Perm E}
    (tr : ∀ x y : E, ∃ g : G, f g x=y) : Descent.Transitive (number f) := by
  let e := Fintype.equivFin E
  intro x y
  obtain ⟨g,h⟩ := tr (e.symm x) (e.symm y)
  exact ⟨g,show e (f g (e.symm x))=y by rw [h,e.apply_symm_apply]⟩

lemma block_trans (tr : Descent.Transitive u)
    (eq : Commutes u r b) (i : Fin d) : Descent.Transitive (number (inside eq i)) := by
  apply numbered_trans
  intro x y
  obtain ⟨g,hg⟩ := tr x.val y.val
  have e : r g i=i := by rw [← x.property,←eq,hg,y.property,x.property]
  exact ⟨⟨g,e⟩,Subtype.ext hg⟩

/-- A transitive group of degree n has at most 128 log₂ n distinct
kernels of maps onto a fixed nonabelian simple group. No condition
on transitivity of the individual kernels is needed. -/
theorem count (len : CoarseLength) (na : Nonabelian T) {U : Subgroup (Descent.Sym n)}
    (tr : Descent.Transitive U.subtype) {p : I → U →* T} (h : Separate p s) :
    s.card ≤ 128*Nat.log 2 n := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases small : n ≤ 1
    · have e : Fintype.card U ≤ 1 := by
        have := Fintype.card_le_of_injective _ U.subtype_injective
        rw [Fintype.card_perm,Fintype.card_fin] at this
        exact this.trans (Nat.factorial_le small)
      letI := Fintype.card_le_one_iff_subsingleton.mp e
      exact (series_count na (.trivial U) h).trans (Nat.zero_le _)
    by_cases blk : HasBlocks U.subtype
    · obtain ⟨d,lo,hi,r,b,onto,eq⟩ := blk
      let i : Fin d := ⟨0,by omega⟩
      let t := s.filter fun j => r.ker ≤ (p j).ker
      have sub : t ⊆ s := filter_subset _ _
      obtain ⟨q,w⟩ := (h.sub sub).pass r (fun _ a => (mem_filter.mp a).2)
      have tr' : Descent.Transitive r := by
        intro x y
        obtain ⟨v,rfl⟩ := onto x
        obtain ⟨z,rfl⟩ := onto y
        obtain ⟨g,eg⟩ := tr v z
        exact ⟨g,by rw [←eq,eg]⟩
      have l := ih d hi (range_trans tr') w
      have z := pieces tr onto eq i
      have pos : 0 < piece b i := Nat.pos_of_ne_zero fun a => by rw [a,mul_zero] at z; omega
      have lt : piece b i < n := by nlinarith
      obtain ⟨v,w'⟩ := all_factors_block tr U.subtype_injective eq onto na i
        (h.sub (sdiff_subset (t:=t))) (fun j a le =>
          (mem_sdiff.mp a).2 (mem_filter.mpr ⟨(mem_sdiff.mp a).1,le⟩))
      have m := ih (piece b i) lt (range_trans (block_trans tr eq i)) w'
      have a := log_product (by omega : 0<d) pos
      rw [z] at a
      rw [← card_sdiff_add_card_eq_card sub]
      exact (Nat.add_le_add m l).trans (by rw [←mul_add,add_comm]; exact Nat.mul_le_mul_left _ a)
    obtain ⟨c,hc,series⟩ := len _ U (by omega) ⟨tr,blk⟩
    exact (series_count na series h).trans hc

end
end DFA.DiameterProof.Packing
