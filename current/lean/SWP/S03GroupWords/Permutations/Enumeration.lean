import SWP.S03GroupWords.SimpleGroups.PairCounting

/-! # Counting permutations and indexing the symmetric group -/

namespace SWP.Gain

open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Support (Action)
open SWP.Extract (pack)
variable {n m d a b c k i j e P : Nat} {W : Type} [Zero W] [One W] [Add W] [Mul W] [LE W]
  {D h z prev : W}

variable {G : FinGroup n} {A : Action G d} {x : Fin k → Fin d} {g : Fin n}

section

open SWP.Support (Injective)

theorem vectors (d k : Nat) :
    ∃ n, ∃ f : Fin n → Fin k → Fin d, (∀ a b, (∀ i, f a i = f b i) → a = b) ∧
      ∀ y : Fin k → Fin d, ∃ a, ∀ i, f a i = y i := by
  induction k with
  | zero =>
    refine ⟨1,fun _ i => i.elim0,?_,fun _ => ⟨⟨0,Nat.zero_lt_one⟩,fun i => i.elim0⟩⟩
    intro a b _
    exact Fin.ext ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ b.isLt)).symm)
  | succ k prev =>
    obtain ⟨n,f,inj,onto⟩ := prev
    obtain ⟨D⟩ := pairs n d
    refine ⟨n*d,fun z => Coord.extend (f (D.left z)) (D.right z),?_,?_⟩
    · intro a b h
      dsimp only at h
      apply D.inj
      · apply inj
        intro i
        have e := h i.castSucc
        rwa [Coord.extend_old,Coord.extend_old] at e
      · have e := h (Fin.last k)
        rwa [Coord.extend_last,Coord.extend_last] at e
    · intro y
      obtain ⟨a,eq⟩ := onto (fun i => y i.castSucc)
      refine ⟨pack a (y (Fin.last k)),?_⟩
      intro i
      dsimp only
      rw [D.fst,D.snd]
      rcases Coord.split i with rfl|⟨j,rfl⟩
      · exact Coord.extend_last _ _
      rw [Coord.extend_old,eq]

theorem permutations (d : Nat) :
    ∃ n, ∃ f : Fin n → Fin d → Fin d, (∀ a b, (∀ i, f a i = f b i) → a = b) ∧
      (∀ a, Injective (f a)) ∧ ∀ y : Fin d → Fin d, Injective y → ∃ a, ∀ i, f a i = y i := by
  obtain ⟨n,f,inj,onto⟩ := vectors d d
  let P := fun i => Injective (f i)
  let _ : DecidablePred P := fun i => inferInstanceAs (Decidable (∀ x y, f i x = f i y → x = y))
  obtain ⟨ι,h⟩ := Section.enumerate P
  refine ⟨_,fun a => f (ι a),fun _ _ e => h.inj _ _ (inj _ _ e),h.valid,?_⟩
  intro y hy
  obtain ⟨a,ha⟩ := onto y
  have ok : P a := fun x z e => hy x z ((ha x).symm.trans (e.trans (ha z)))
  obtain ⟨b,hb⟩ := h.cover _ ok
  exact ⟨b,by dsimp only; rw [hb]; exact ha⟩

theorem symmetric (d : Nat) :
    ∃ n, ∃ (G : FinGroup n) (A : Action G d), (∀ a b, (∀ i, A.act a i = A.act b i) → a = b) ∧
      ∀ y : Fin d → Fin d, Injective y → ∃ a, ∀ i, A.act a i = y i := by
  obtain ⟨n,f,inj,good,onto⟩ := permutations d
  obtain ⟨e,id⟩ := onto (fun x => x) (fun _ _ h => h)
  obtain ⟨mul,mul_eq⟩ := CosetWords.finite_selection
    (fun g (m : Fin n → Fin n) => ∀ h i, f (m h) i = f g (f h i)) (by
      intro g
      apply CosetWords.finite_selection (fun h y => ∀ i, f y i = f g (f h i))
      intro h
      exact onto (fun i => f g (f h i)) (fun _ _ eq => good h _ _ (good g _ _ eq)))
  obtain ⟨inv,iv⟩ := CosetWords.finite_selection
    (fun g h => (∀ i, f h (f g i) = i) ∧ ∀ i, f g (f h i) = i) (by
      intro g
      obtain ⟨ss,_,eq⟩ := Support.decompose (good g)
      obtain ⟨h,law⟩ := onto _ (Support.run_injective (Support.backwards ss))
      have left (i) : f h (f g i) = i := by rw [law,← eq,Support.run_backwards]
      exact ⟨h,left,fun i => good h _ _ (left (f h i))⟩)
  let G : FinGroup n := {
    mul := mul, one := e, inv := inv
    mul_assoc := fun a b c => inj _ _ fun i => by rw [mul_eq,mul_eq,mul_eq,mul_eq]
    mul_one := fun a => inj _ _ fun i => by rw [mul_eq,id]
    one_mul := fun a => inj _ _ fun i => by rw [mul_eq,id]
    mul_inv := fun a => inj _ _ fun i => by rw [mul_eq,(iv a).2,id]
    inv_mul := fun a => inj _ _ fun i => by rw [mul_eq,(iv a).1,id] }
  exact ⟨n,G,⟨f,id,mul_eq⟩,inj,onto⟩

end

end SWP.Gain
