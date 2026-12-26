import DFA.AxisCycles
import DFA.RootBracket

/-!
# An ordered set of pairs and at most two further axes
-/
namespace DFA.Revision.MatrixGroup.Geometry
noncomputable section
open Classical Function Matrix
variable {F I G Q : Type} [Field F] [Fintype I] [DecidableEq I] [Group G] [Group Q]
  {τ : G →* Square I F} {π : G →* Q} {L : Subgroup G} {H : Geometry I F}
  {v w u r t : V I F} {a b : F}

open Block

structure Frame (H : Geometry I F) (τ : G →* Square I F) (π : G →* Q) where
  n : ℕ
  hn : 8≤n
  u : (Fin n × Bool) ↪ I
  paired : Paired H u
  tail : ∃ j : Bool → I, ∀ i, i∈Set.range u ∨ i∈Set.range j
  rot : Rotations τ π u
  full : H.Full τ

lemma frame [IsSolvable Q] {n : ℕ} (d : Hyperbolic H n) (hn : 8≤n)
    (faith : Injective τ) (full : H.Full τ) : Nonempty (Frame H τ π) := by
  let u := place d le_rfl
  have h : Paired H u := paired d le_rfl
  refine ⟨⟨n,hn,u,h,?_,rotations hn faith (fun x => full.2 _ (isometry h x)),full⟩⟩
  obtain ⟨s,t,cover⟩ := d.order.tail
  refine ⟨fun b => if b then t else s,fun i => ?_⟩
  rcases cover i with ⟨k,hk,rfl⟩|rfl|rfl
  · left
    let j : Fin n := ⟨k/2,by omega⟩
    rcases (show k=2*j.val ∨ k=2*j.val+1 by simp [j]; omega) with e|e
    · exact ⟨(j,false),congrArg d.order.name e.symm⟩
    exact ⟨(j,true),congrArg d.order.name e.symm⟩
  · exact .inr ⟨false,rfl⟩
  exact .inr ⟨true,rfl⟩

namespace Frame
variable (D : Frame H τ π)

abbrev i := D.u (origin D.hn,false)
abbrev j := D.u (origin D.hn,true)
abbrev e := axis F D.i
abbrev f := axis F D.j
abbrev Other (k : I) := Off D.u D.hn k

lemma base : H.Pair D.i D.j := D.paired (origin D.hn)
lemma iso : H.Isotropic D.e := D.base.first
lemma dual_iso : H.Isotropic D.f := D.base.second
lemma unit : H.B D.e D.f=1 := D.base.dual
include D in
lemma nz : H.sign≠0 := sign_ne D.unit
lemma apart : D.i≠D.j := by simp [i,j]

lemma other {k : I} (l : k≠D.i) (r : k≠D.j) : D.Other k := by
  intro b
  cases b
  · exact l
  exact r

lemma side {k : I} (ok : D.Other k) : H.B D.e (axis F k)=0 ∧ H.B D.f (axis F k)=0 :=
  D.base.side k (ok false) (ok true)

lemma outside_pair {l : Fin D.n} (ne : l≠origin D.hn) (b : Bool) : D.Other (D.u (l,b)) :=
  fun _ => D.u.injective.ne (fun h => ne (congrArg Prod.fst h))

abbrev extra := initial D.hn 0

lemma away : D.extra≠origin D.hn := by simp [extra,initial,origin]

lemma spare {k : I} (hk : D.Other k) (c : F) :
    ∃ i j, D.Other i ∧ H.Spare τ π D.e D.f (axis F i) (axis F j) (c • axis F k) := by
  obtain ⟨p⟩ := twins D.rot D.hn
  obtain ⟨b,keep⟩ := p.avoid k hk
  obtain ⟨l,ne,act⟩ := p.away b
  have d := D.paired l
  have dk (z : Bool) : k≠D.u (l,z) := by
    intro bad
    have same := run_injective τ (p.g b) (keep.trans ((congrArg (axis F) bad).trans (act z).symm))
    have h := congrFun same k
    simp [axis_val,hk z] at h
  have m := D.outside_pair ne false
  have n := D.outside_pair ne true
  have h := d.side k (dk false) (dk true)
  exact ⟨_,_,m,d.first,d.second,d.dual,(D.side m).1,(D.side n).1,(D.side n).2,
    by rw [map_smul,h.1,smul_zero],by rw [map_smul,h.2,smul_zero],
    p.g b,p.mem b,act false,by rw [map_smul,keep]⟩

lemma in_kernel {k : I} (hk : D.Other k) (c : F)
    (iso : H.Isometry (H.root D.e (c • axis F k) a)) :
    Draw τ π.ker (H.root D.e (c • axis F k) a) := by
  let w := c • axis F k
  have ew : H.B D.e w=0 := by unfold w; rw [map_smul,(D.side hk).1,smul_zero]
  have fw : H.B D.f w=0 := by unfold w; rw [map_smul,(D.side hk).2,smul_zero]
  obtain ⟨i,j,hi,S⟩ := D.spare hk c
  have first := S.draw D.full D.iso D.dual_iso D.unit ew fw iso
  obtain ⟨x,y,_,T⟩ := D.spare hi (-a)
  have ei : H.B D.e ((-a) • axis F i)=0 :=
    by rw [map_smul,(D.side hi).1,smul_zero]
  have fi : H.B D.f ((-a) • axis F i)=0 :=
    by rw [map_smul,(D.side hi).2,smul_zero]
  have second := T.split D.full D.iso D.dual_iso D.unit ei fi (iso_smul _ S.ir)
  have h := second.mul first
  have z : H.B D.e (w+a • axis F i)=0 := by
    rw [map_add,ew,map_smul,S.er,smul_zero,zero_add]
  rw [root_mul D.iso ei z,H.scale_left,map_add,S.rv,map_smul,S.ir.1,
    smul_zero,zero_add (0 : F),mul_zero,zero_div,sub_zero,zero_add,neg_smul,
    add_comm (-_),add_neg_cancel_right] at h
  exact h

lemma central {a : F} (iso : H.Isometry (H.root D.e 0 a)) :
    Draw τ π.ker (H.root D.e 0 a) := by
  simpa only [zero_smul] using D.in_kernel (D.outside_pair D.away false) 0
    (by rw [zero_smul]; exact iso)
end Frame

end
end DFA.Revision.MatrixGroup.Geometry
