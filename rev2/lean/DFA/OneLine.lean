import DFA.CoreGenerators

/-!
# A rank-one operator and a spanning orbit

If the product of two differences has image a line, and translates
of the line and of the defining functional both span, then the
representation is irreducible with scalar commutant.
-/
namespace DFA.Revision.MatrixGroup
noncomputable section
open Classical Function

variable {I F G Q K T : Type} [Field F] [Fintype I] [DecidableEq I] [Group G] [Group Q]
  [Group K] {τ : G →* Square I F} {ρ : K →* Square I F} {π : G →* Q} {L : Subgroup G}

def StableUnder (τ : G →* Square I F) (L : Subgroup G) (W : Submodule F (V I F)) :=
  ∀ g∈L, ∀ v∈W, run τ g v ∈ W

def OneLine (τ : G →* Square I F) (L : Subgroup G) :=
  ∃ (e : V I F) (f : V I F → F) (M N : Op I F), e≠0 ∧ Draw τ L M ∧ Draw τ L N ∧
    (∀ x, M (N x-x)-(N x-x)=f x • e) ∧
    (∀ v, v≠0 → ∃ g∈L, f (run τ g v)≠0) ∧
    (∀ W : Submodule F (V I F), StableUnder τ L W → e∈W → W=⊤)

lemma stable_of_cover (cov : Cover ρ τ π) (W : Submodule F (V I F))
    (h : ∀ x : K, ∀ v∈W, run ρ x v∈W) : StableUnder τ π.ker W := by
  intro g hg v hv
  obtain ⟨x,rfl⟩ := (cov.ker g).mp hg
  simpa only [run,cov.agree] using h x v hv

lemma OneLine.absolute (cov : Cover ρ τ π) (h : OneLine τ π.ker) : Absolute ρ := by
  obtain ⟨e,f,M,N,nz,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,move,see,span⟩ := h
  constructor
  · intro W hw
    have H := stable_of_cover cov W hw
    by_cases all : ∀ v∈W, v=0
    · exact .inl (bot_unique fun v hv => by rw [Submodule.mem_bot]; exact all v hv)
    push_neg at all
    obtain ⟨v,hv,ne⟩ := all
    obtain ⟨g,hg,d⟩ := see v ne
    have hw := H g hg v hv
    have m := W.sub_mem (H y hy _ hw) hw
    have n := W.sub_mem (H x hx _ m) m
    rw [move] at n
    exact .inr (span W H ((W.smul_mem_iff d).mp n))
  intro A c
  have comm (g : G) (hg : g∈π.ker) (v) : A (run τ g v)=run τ g (A v) := by
    obtain ⟨k,rfl⟩ := (cov.ker g).mp hg
    simpa only [run,cov.agree] using c k v
  obtain ⟨g,hg,d⟩ := see e nz
  let v := run τ g e
  have key : f v • A e=f (A v) • e := by
    rw [← map_smul,← move,← move,map_sub,comm x hx,map_sub,comm y hy]
  let a := (f v)⁻¹*f (A v)
  have ae : A e=a • e := by
    unfold a
    rw [mul_smul,← key,inv_smul_smul₀ d]
  let W := LinearMap.ker (A-a • (1 : Module.End F (V I F)))
  have mem (w) : w∈W ↔ A w=a • w := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
      sub_eq_zero]
  have top : W=⊤ := by
    apply span W _ ((mem _).mpr ae)
    intro z hz u hu
    rw [mem,comm z hz,(mem u).mp hu,map_smul]
  exact ⟨a,fun u => (mem u).mp (by rw [top]; exact Submodule.mem_top)⟩

def Enough (τ : G →* Square I F) (L : Subgroup G) :=
  Strong τ L ∧ OneLine τ L

lemma discharge [Group T] [IsSimpleGroup T] {p : K →* T}
    (cov : Cover ρ τ π) (proj : Projective ρ p)
    (w : Forces π.ker 11 (Enough τ)) : Seeds T ∧ Absolute ρ := by
  refine ⟨project_seeds cov proj (w.use fun _ h => h.1),?_⟩
  obtain ⟨_,_,m,h⟩ := w
  exact (h π.ker m).2.absolute cov

end
end DFA.Revision.MatrixGroup
