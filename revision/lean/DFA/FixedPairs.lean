import DFA.RootOrbit

/-!
# Correcting one hyperbolic pair while fixing a suffix

The original pair and two auxiliary pairs must be available.
All changes used for the correction lie in the kernel.
-/
namespace DFA.Revision.MatrixGroup.Geometry.Frame
noncomputable section
open Classical Function Matrix
variable {F I G Q : Type} [Field F] [Fintype I] [DecidableEq I] [Group G] [Group Q]
  {τ : G →* Square I F} {π : G →* Q} {L : Subgroup G} {H : Geometry I F}
  {e f v w u r t : V I F} {a b : F} {m : ℕ}

open Block
variable (D : H.Frame τ π)

def later (m : ℕ) : Set I := {i | ∃ j : Fin D.n, m≤j.val ∧ ∃ b, D.u (j,b)=i}

lemma not_later {j : Fin D.n} (lo : j.val<m) (b : Bool) : D.u (j,b)∉D.later m := by
  rintro ⟨k,e,c,h⟩
  have : k=j := congrArg Prod.fst (D.u.injective h)
  omega

lemma split (m : ℕ) : H.Split (D.later m) := by
  rintro _ ⟨j,e,b,rfl⟩ k hk
  exact paired_zero D.paired j b k (fun z => hk ⟨j,e,false,z.symm⟩)
    (fun z => hk ⟨j,e,true,z.symm⟩)

lemma both (l : 3≤m) : H.Perp (D.later m) D.e ∧ H.Perp (D.later m) D.f := by
  have sm : (origin D.hn).val<m := by simp [origin]; omega
  exact ⟨fun _ h => D.split m _ h _ (D.not_later sm _),
    fun _ h => D.split m _ h _ (D.not_later sm _)⟩

def locked (m : ℕ) : Subgroup G where
  carrier := {g | ∀ i∈D.later m, run τ g (axis F i)=axis F i}
  one_mem' := fun _ _ => run_one _ _
  mul_mem' := by
    intro g h hg hh i hi
    rw [run_mul,hh i hi,hg i hi]
  inv_mem' := by
    intro g hg i hi
    apply run_injective τ g
    rw [← run_mul,mul_inv_cancel,run_one,hg i hi]

abbrev localGroup (m : ℕ) := π.ker ⊓ D.locked m

lemma preserve {g : G} (mem : g∈D.locked m) (perp : H.Perp (D.later m) v) :
    H.Perp (D.later m) (run τ g v) := by
  intro i hi
  have h := (D.full.1 g).1 (axis F i) v
  rwa [mem i hi,perp i hi] at h

lemma avoids (l : 3≤m) {i : Fin D.n} (far : m ≤ i.val) (b : Bool) :
    D.Other (D.u (i,b)) :=
  D.outside_pair (by intro h; rw [h] at far; simp [origin] at far; omega) b

lemma cycle_fix (l : 3≤m) (i : Fin D.n) (lo : 2 ≤ i.val) (hi : i.val<m) :
    ∃ g∈D.localGroup m, ∀ c, run τ g (axis F (D.u (origin D.hn,c)))=axis F (D.u (i,c)) := by
  let k := initial D.hn 0
  have q : k.val=1 := rfl
  have a : (origin D.hn).val=0 := rfl
  obtain ⟨g,hg,move,keep⟩ := cycle D.rot (origin D.hn) i k (by omega) (by omega) (by omega)
  refine ⟨g,⟨hg,?_⟩,move⟩
  intro j hj
  exact keep _ (fun b e => D.not_later (a.trans_lt (by omega)) b (e ▸ hj))
    (fun b e => D.not_later hi b (e ▸ hj))
    (fun b e => D.not_later (q.trans_lt (by omega)) b (e ▸ hj))

lemma balance_first (l : 3≤m) {g : G} (acts : ∀ i, D.Other i → run τ g (axis F i)=axis F i) :
    ∃ x∈D.localGroup m, run τ x D.e=run τ g D.e := by
  let i : Fin D.n := ⟨2,by have := D.hn; omega⟩
  obtain ⟨h,hh,mv⟩ := D.cycle_fix l i le_rfl l
  have off : D.Other (D.u (i,false)) := D.outside_pair (by simp [i,origin]) _
  have a : run τ g (run τ h D.e)=run τ h D.e := by rw [mv,acts _ off]
  have mem : g∈D.locked m := by
    rintro _ ⟨j,hj,b,rfl⟩
    exact acts _ (D.avoids l hj b)
  refine ⟨_,⟨bracket_right (g:=g) (π.ker.inv_mem hh.1),?_⟩,balanced_move a⟩
  have n := (D.locked m).inv_mem hh.2
  rw [commutatorElement_def]
  exact (D.locked m).mul_mem ((D.locked m).mul_mem ((D.locked m).mul_mem mem n)
    ((D.locked m).inv_mem mem)) ((D.locked m).inv_mem n)

lemma swing (l : 3≤m) : ∃ g∈D.localGroup m, run τ g D.e=D.f := by
  have ne : H.B D.f D.e≠0 := by rw [reverse D.unit]; exact D.nz
  obtain ⟨g,hg⟩ := D.full.2 _ (H.reflect_iso D.iso D.dual_iso ne)
  obtain ⟨x,hx,e⟩ := D.balance_first (g:=g) l (by
    intro i o
    rw [draw_mat hg,H.reflect_fix (D.side o).1 (D.side o).2])
  exact ⟨x,hx,by rw [e,draw_mat hg,H.reflect_move D.iso ne]⟩

lemma multiply_first (l : 3≤m) (ne : a≠0) : ∃ g∈D.localGroup m, run τ g D.e=a • D.e := by
  obtain ⟨g,hg⟩ := D.full.2 _ (D.scale_iso ne)
  obtain ⟨x,hx,e⟩ := D.balance_first (g:=g) l (by
    intro i o
    rw [draw_mat hg,weights_axis,D.scale_other o,one_smul])
  exact ⟨x,hx,by rw [e,draw_mat hg,weights_axis,D.scale_first]⟩

lemma local_root [Fintype F] (l : 3≤m) (perp : H.Perp (D.later m) v)
    (ev : H.B D.e v=0) (iso : H.Isometry (H.root D.e v a)) :
    Draw τ (D.localGroup m) (H.root D.e v a) := by
  obtain ⟨_,_,mem,r⟩ := D.radical
  obtain ⟨x,hx,eq⟩ := r π.ker mem v a ev iso
  refine ⟨x,⟨hx,?_⟩,eq⟩
  intro i hi
  rw [eq,root_fix (orth ((D.both l).1 i hi)) (orth (perp i hi))]

end
end DFA.Revision.MatrixGroup.Geometry.Frame
