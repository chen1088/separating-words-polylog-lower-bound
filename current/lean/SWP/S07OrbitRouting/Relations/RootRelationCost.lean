import SWP.S07OrbitRouting.Relations.RootRelationComplete

/-! # Total original-alphabet length of the simultaneous relations -/
namespace SWP.RootRelations.Context
open SWP.PositiveWalk
open SWP.Gate (Bound)
open SWP.Probability (sumFin)
variable {X : Context} {a r v L M U f d K Q c h t : Nat} {I : Type}

theorem Force.enumerate {P : X.View → Prop} (p : X.Force M c P) :
    ∃ l, ∃ W : Fin l → SignedWord X.b, (∀ i, X.Rel (W i)) ∧
      sumFin l (fun i => (W i).length) ≤ c*M ∧
      ∀ x : X.View, (∀ i, x.val (W i) = x.T.one) → P x := by
  obtain ⟨s,le,valid,ok⟩ := p
  let e := s.equivFin
  let W := fun i => (e.symm i).val
  refine ⟨s.card,W,fun i => (valid _ (e.symm i).property).1,?_,?_⟩
  · exact Nat.le_trans (Probability.sumFin_const_le (M:=M)
      (fun i => (valid _ (e.symm i).property).2)) (Nat.mul_le_mul_right _ le)
  intro x all
  apply ok x
  intro w hw
  have a := all (e ⟨w,hw⟩)
  unfold W at a
  rwa [e.symm_apply_apply] at a

namespace Data
variable {D : Data X a r v U L} {B : Hashes r v K f d}

structure Small (D : Data X a r v U L) (Q : Nat) : Prop where
  big : 2 ≤ Q
  models : X.s ≤ Q
  generators : a ≤ Q
  positions : r ≤ Q
  letters : v ≤ Q
  table : U ≤ Q
  length : D.len ≤ Q

theorem Small.fit [Fintype I] (p : D.Small Q) (C : D.Cells I)
    (few : Fintype.card I ≤ Q^2) : X.Force (Q^5*L) (Q^42) C.Fits := by
  have big := p.big
  have pos : 0 < Q := by omega
  have one : Bound Q 0 1 := ⟨Nat.le_refl _⟩
  have a' : Bound Q 1 a := ⟨by simpa using p.generators⟩
  have c' : Bound Q 2 (Fintype.card I) := ⟨few⟩
  have r' : Bound Q 1 r := ⟨by simpa using p.positions⟩
  have v' : Bound Q 1 v := ⟨by simpa using p.letters⟩
  have l' : Bound Q 1 D.len := ⟨by simpa using p.length⟩
  have u' : Bound Q 1 U := ⟨by simpa using p.table⟩
  have table := u'.prod one
  have pair := u'.prod table
  have e := (c'.prod table).plus (c'.prod (r'.prod (v'.prod table))) big
  have g := (e.plus (c'.prod (c'.prod pair)) big).plus
    (c'.prod (c'.prod (r'.prod (v'.prod (r'.prod (v'.prod pair)))))) big
  have j := (g.plus (c'.prod (r'.prod (v'.prod (v'.prod pair)))) big).plus
    (c'.prod (r'.prod table)) big
  have count : Cells.cost (Fintype.card I) r v U + a*1 ≤ Q^42 :=
    (j.plus (a'.prod one) big).le
  refine Force.weaken (C.fit ?_ ?_ ?_) count
  · exact Nat.mul_le_mul_right _ (Nat.le_trans (Bound.num big (i:=2) (by decide : 4 ≤ 2^2)).le
      (Nat.pow_le_pow_right pos (by decide)))
  · rw [show ∀ z, L+z*L = (1+z)*L from fun z => by rw [Nat.add_mul,Nat.one_mul]]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (one.plus v' big).le
      (Nat.pow_le_pow_right pos (by decide)))
  rw [← Nat.mul_assoc,← Nat.mul_assoc,show ∀ z, L+z*L = (1+z)*L from fun z => by rw [Nat.add_mul,Nat.one_mul]]
  exact Nat.mul_le_mul_right _ (one.plus ((l'.prod c').prod v') big).le

namespace Family
variable (F : D.Family B)

theorem force (p : D.Small Q) (few : f ≤ Q) (width : d ≤ Q) :
    X.Force (Q^5*L) (Q^130) F.Fits := by
  have base := p.fit F.base (by
    rw [Fintype.card_fin]
    exact Nat.le_trans p.models (Nat.le_self_pow (by decide) Q))
  have split := Force.fin (fun t => p.fit (F.split t) (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.pow_two]
    exact Nat.mul_le_mul p.models p.letters))
  have hashed := Force.fin (fun i => p.fit (F.hashed i) (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.pow_two]
    exact Nat.mul_le_mul p.models width))
  have r' : Bound Q 1 r := ⟨by simpa using p.positions⟩
  have f' : Bound Q 1 f := ⟨by simpa using few⟩
  have c : Bound Q 42 (Q^42) := ⟨Nat.le_refl _⟩
  exact (base.pair (split.pair hashed)).weaken
    (c.plus ((r'.prod c).plus (f'.prod c) p.big) p.big).le

include F in
theorem relators (p : D.Small Q) (few : f ≤ Q) (width : d ≤ Q) :
    ∃ l, ∃ W : Fin l → SignedWord X.b, (∀ i, X.Rel (W i)) ∧
      sumFin l (fun i => (W i).length) ≤ Q^135*L ∧
      ∀ x : X.View, x.Onto → x.m ≤ 2^(2*K^2) → CosetWords.SignedGenerates x.T (D.tuple x) →
        ∀ z, Compression.Closure x.T (fun i => x.val (W i)) z ↔
          CellProof.Residual x.T X.mods z := by
  obtain ⟨l,W,live,le,ok⟩ := (F.force p few width).enumerate
  rw [← Nat.mul_assoc,← Nat.pow_add] at le
  exact ⟨l,W,live,le,fun _ => F.complete live ok⟩

include F in
theorem relations [DecidablePred X.H] {A : RootPairs.Family X.G K}
    (p : D.Small Q) (few : f ≤ Q) (width : d ≤ Q)
    (y : RootPairs.ListAt A X.S X.H h t) (same : y.a = a)
    (words : ∀ i, y.Y i = D.Y (Fin.cast same i)) {c : Nat} (le : Q^135*L ≤ c*t) :
    RootPairs.Relations y X.sub X.mods c := by
  obtain ⟨l,W,live,bound,all⟩ := F.relators p few width
  refine ⟨l,W,live,Nat.le_trans bound le,?_⟩
  intro i
  let b := A.images X.sub i
  let x : X.View := ⟨_,b.T,b.π,b.maps.hom⟩
  apply all x b.maps b.small
  have gen := b.generates y.joint (fun j => (y.words j).1)
  subst a
  have e : y.Y = D.Y := funext words
  rw [e] at gen
  exact gen

end Family
end Data
end SWP.RootRelations.Context
