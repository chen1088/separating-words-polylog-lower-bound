import DFA.FixedPairs

/-!
# Every coset has a representative fixing all but two pairs
-/
namespace DFA.Revision.MatrixGroup.Geometry.Frame
noncomputable section
open Classical Function Matrix
variable {F I G Q : Type} [Field F] [Fintype I] [DecidableEq I] [Group G] [Group Q]
  {τ : G →* Square I F} {π : G →* Q} {L : Subgroup G} {H : Geometry I F}
  {e f v w u r t : V I F} {a b : F} {m : ℕ}

open Block
variable (D : H.Frame τ π)

variable [Fintype F]

lemma local_f (l : 3≤m) (iv : H.Isotropic v) (pv : H.Perp (D.later m) v)
    (unit : H.B D.e v=1) :
    ∃ g∈D.localGroup m, run τ g D.e=D.e ∧ run τ g D.f=v := by
  apply D.companion iv unit
  intro a ev iso
  apply D.local_root l _ ev iso
  intro i hi
  rw [map_sub,pv i hi,(D.both l).2 i hi,sub_self]

lemma local_e (l : 3≤m) (iv : H.Isotropic v) (pv : H.Perp (D.later m) v)
    (nv : v≠0) : ∃ x∈D.localGroup m, run τ x D.e=v := by
  have S := D.swing l
  have see : ∃ g∈D.localGroup m, H.B D.e (run τ g v)≠0 := by
    apply D.detects v nv S
    intro i hi p
    have free : i∉D.later m := fun y => p (pv i y)
    obtain ⟨a,h⟩ := root_exists D.iso D.dual_iso D.unit (D.side hi).1 (D.side hi).2
    exact ⟨a,D.local_root l (fun _ h => D.split m _ h _ free) (D.side hi).1 h⟩
  obtain ⟨g,hg,z⟩ := see
  obtain ⟨s,hs,swap⟩ := S
  let a := H.B D.e (run τ g v)
  have perp : H.Perp (D.later m) (a⁻¹ • run τ g v) := by
    intro i hi
    rw [map_smul,D.preserve hg.2 pv i hi,smul_zero]
  have pair : H.B D.e (a⁻¹ • run τ g v)=1 := by rw [map_smul]; exact inv_mul_cancel₀ z
  obtain ⟨y,hy,_,ey⟩ := D.local_f l (iso_smul _ (H.preserves D.full g _ iv)) perp pair
  obtain ⟨t,ht,et⟩ := D.multiply_first l z
  let J := D.localGroup m
  refine ⟨_,J.mul_mem (J.inv_mem hg) (J.mul_mem (J.mul_mem hy hs) ht),?_⟩
  apply run_injective τ g
  rw [← run_mul,mul_inv_cancel_left,run_mul,et,map_smul,run_mul,swap,ey,smul_inv_smul₀ z]

lemma pair_fix (l : 3≤m) {g : G} (h : g∈D.locked m) :
    ∃ y∈D.locked m, π y=π g ∧ ∀ c, run τ y (axis F (D.u (origin D.hn,c)))=
      axis F (D.u (origin D.hn,c)) := by
  obtain ⟨x,hx,xe⟩ := D.local_e l (H.preserves D.full g _ D.iso)
    (D.preserve h (D.both l).1) (nonzero τ g D.i)
  let z := x⁻¹*g
  have hz : z∈D.locked m := (D.locked m).mul_mem ((D.locked m).inv_mem hx.2) h
  have ze : run τ z D.e=D.e := by
    unfold z
    rw [run_mul,← xe,← run_mul,inv_mul_cancel,run_one]
  have unit : H.B D.e (run τ z D.f)=1 := by
    have a := (D.full.1 z).1 D.e D.f
    rwa [ze,D.unit] at a
  obtain ⟨y,hy,ye,yf⟩ := D.local_f l (H.preserves D.full z _ D.dual_iso)
    (D.preserve hz (D.both l).2) unit
  refine ⟨_,(D.locked m).mul_mem ((D.locked m).inv_mem hy.2) hz,?_,?_⟩
  · unfold z
    rw [map_mul,map_mul,map_inv,map_inv,MonoidHom.mem_ker.mp hx.1,MonoidHom.mem_ker.mp hy.1]
    simp
  intro b
  apply run_injective τ y
  rw [← run_mul,mul_inv_cancel_left]
  cases b
  · exact ze.trans ye.symm
  exact yf.symm

lemma clean (l : 2≤m) (u : m<D.n) {g : G} (h : g∈D.locked (m+1)) :
    ∃ y∈D.locked m, π y=π g := by
  obtain ⟨y,hy,p,fix⟩ := D.pair_fix (by omega : 3≤m+1) h
  obtain ⟨x,hx,move⟩ := D.cycle_fix (m:=m+1) (by omega) ⟨m,u⟩ l (by simp)
  refine ⟨x*y*x⁻¹,?_,by rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp hx.1,p]; simp⟩
  rintro _ ⟨j,le,b,rfl⟩
  by_cases v : j.val=m
  · rw [show j=⟨m,u⟩ from Fin.ext v,run_mul,← move,← run_mul τ x⁻¹,inv_mul_cancel,run_one,
      run_mul,fix]
  have k : x*y*x⁻¹∈D.locked (m+1) :=
    (D.locked _).mul_mem ((D.locked _).mul_mem hx.2 hy) ((D.locked _).inv_mem hx.2)
  exact k _ ⟨j,by omega,b,rfl⟩

lemma clear (onto : Surjective π) (a : Q) : ∃ g∈D.locked 2, π g=a := by
  apply Nat.decreasingInduction' (P:=fun m => ∃ g∈D.locked m, π g=a)
    _ (by have := D.hn; omega : 2≤D.n)
  · obtain ⟨g,h⟩ := onto a
    refine ⟨g,?_,h⟩
    rintro _ ⟨j,hj,_,_⟩
    omega
  intro k hk l p
  obtain ⟨g,hg,e⟩ := p
  obtain ⟨y,m,t⟩ := D.clean l hk hg
  exact ⟨y,m,t.trans e⟩

end
end DFA.Revision.MatrixGroup.Geometry.Frame
