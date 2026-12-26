import DFA.BlockLift
import DFA.SeedList

/-!
# Generators detected by a normal core

It suffices to generate a subgroup containing all conjugates of
one nonscalar element. We keep count of the elements we use in
the full group, before passing to the projective quotient.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function Matrix

variable {G K T Q : Type} [Group G] [Group K] [Group T] [Group Q]
  {J L : Subgroup G} {a b : ℕ} {P R : Subgroup G → Prop}

def Forces (J : Subgroup G) (a : ℕ) (P : Subgroup G → Prop) :=
  ∃ s : Finset G, s.card≤a ∧ (↑s : Set G) ⊆ J ∧ ∀ L : Subgroup G, (↑s : Set G) ⊆ L → P L

lemma Forces.empty (h : ∀ L, P L) : Forces J a P := by
  exact ⟨∅,by simp,by simp,fun L _ => h L⟩

lemma Forces.of_one {g : G} (mem : g∈J) (h : ∀ L : Subgroup G, g∈L → P L) :
    Forces J 1 P := by
  exact ⟨{g},by simp,by simpa,fun L hL => h L (hL (by simp))⟩

lemma Forces.use (w : Forces J a P) (h : ∀ L, P L → R L) : Forces J a R := by
  obtain ⟨s,k,m,v⟩ := w
  exact ⟨s,k,m,fun L hs => h L (v L hs)⟩

lemma Forces.raise (w : Forces J a P) (h : a≤b) : Forces J b P := by
  obtain ⟨s,k,m,v⟩ := w
  exact ⟨s,k.trans h,m,v⟩

lemma Forces.both (w : Forces J a P) (u : Forces J b R) :
    Forces J (a+b) (fun L => P L ∧ R L) := by
  obtain ⟨s,k,m,v⟩ := w
  obtain ⟨t,l,n,z⟩ := u
  refine ⟨s∪t,(Finset.card_union_le s t).trans (Nat.add_le_add k l),?_,?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset m n
  intro L h
  rw [Finset.coe_union,Set.union_subset_iff] at h
  exact ⟨v L h.1,z L h.2⟩

lemma Forces.family {X : Type} [Fintype X] {D : X → Subgroup G → Prop}
    (w : ∀ i, Forces J a (D i)) : Forces J (Fintype.card X*a) (fun L => ∀ i, D i L) := by
  choose s k m v using w
  refine ⟨Finset.univ.biUnion s,Finset.card_biUnion_le.trans ?_,?_,?_⟩
  · simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
      (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => k i))
  · intro x hx
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hx
    exact m i h
  intro L hs i
  exact v i L (fun _ hx => hs (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩))

variable {I F : Type} [Field F] [Fintype I] [DecidableEq I]
  {τ : G →* Square I F} {ρ : K →* Square I F} {p : K →* T} {π : G →* Q}

def Draw (τ : G →* Square I F) (L : Subgroup G) (M : Op I F) :=
  ∃ g∈L, run τ g=M

lemma draw_mat {M : Op I F} {g : G} (h : τ g=mat M) : run τ g=M := by
  apply LinearMap.ext
  intro x
  rw [run,h,mulVecLin_apply,mat_apply]

lemma runs_equal (inj : Injective τ) {x y : G} (h : run τ x=run τ y) : x=y := by
  apply inj
  ext i j
  rw [← run_entry,← run_entry,h]

lemma Draw.seed {M : Op I F} (w : Draw τ J M) : Forces J 1 (fun L => Draw τ L M) := by
  obtain ⟨g,hg,e⟩ := w
  exact Forces.of_one hg (fun _ h => ⟨g,h,e⟩)

lemma Draw.mul {M N : Op I F} (w : Draw τ L M) (u : Draw τ L N) :
    Draw τ L (M*N) := by
  obtain ⟨g,hg,rfl⟩ := w
  obtain ⟨h,hh,rfl⟩ := u
  exact ⟨g*h,L.mul_mem hg hh,LinearMap.ext (run_mul τ g h)⟩

lemma Draw.difference {M N P : Op I F} (w : Draw τ L M) (u : Draw τ L N)
    (h : ∀ x, M x=P (N x)) : Draw τ L P := by
  obtain ⟨g,hg,rfl⟩ := w
  obtain ⟨t,ht,rfl⟩ := u
  refine ⟨g*t⁻¹,L.mul_mem hg (L.inv_mem ht),LinearMap.ext fun x => ?_⟩
  rw [run_mul,h,← run_mul,mul_inv_cancel,run_one]

lemma Draw.identity : Draw τ L 1 :=
  ⟨1,L.one_mem,LinearMap.ext (run_one τ)⟩

lemma Draw.obtain_mem {g : G} (inj : Injective τ) (w : Draw τ L (run τ g)) : g∈L := by
  obtain ⟨x,hx,e⟩ := w
  exact runs_equal inj e ▸ hx

def Strong (τ : G →* Square I F) (L : Subgroup G) :=
  ∃ g∈L.normalCore, ¬∃ a : F, ∀ v, run τ g v=a • v

lemma project_seeds [IsSimpleGroup T] (cov : Cover ρ τ π) (proj : Projective ρ p)
    (w : Forces π.ker 11 (Strong τ)) : Seeds T := by
  obtain ⟨s,num,mem,good⟩ := w
  choose u hu using fun x : s => (cov.ker x.val).mp (mem x.property)
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le (α:=↥s) (β:=Fin 11)
    (by rw [Fintype.card_coe,Fintype.card_fin]; exact num)
  let z := extend i (p ∘ u) (fun _ => 1)
  let H := Subgroup.closure (Set.range z)
  let L := (H.comap p).map cov.embed
  have hl : (↑s : Set G) ⊆ L := by
    intro x h
    let t : s := ⟨x,h⟩
    refine ⟨u t,Subgroup.subset_closure ?_,hu t⟩
    exact ⟨i t,i.injective.extend_apply _ _ t⟩
  obtain ⟨g,hg,nonscalar⟩ := good L hl
  let N := L.normalCore.comap cov.embed
  have mono : N.map p ≤ H := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,e⟩ := L.normalCore_le (show cov.embed x ∈ L.normalCore from hx)
    have same : y=x := proj.faith (by rw [← cov.agree,← cov.agree,e])
    subst y
    exact hy
  refine ⟨z,top_unique ?_⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ ((inferInstance : N.Normal).map p proj.onto)
      with bot|top
  · obtain ⟨x,_,rfl⟩ := L.normalCore_le hg
    have m : p x ∈ N.map p := ⟨x,hg,rfl⟩
    rw [bot,Subgroup.mem_bot] at m
    obtain ⟨a,ha⟩ := (proj.scalar x 1).mp (m.trans (map_one p).symm)
    exfalso
    apply nonscalar
    refine ⟨a,fun v => ?_⟩
    rw [run,cov.agree,ha,map_one,mulVecLin_apply,← Absolute.imageAt_apply,map_smul,
      Absolute.imageAt_apply,one_mulVec]
  exact top.ge.trans mono

end
end DFA.Revision.MatrixGroup
