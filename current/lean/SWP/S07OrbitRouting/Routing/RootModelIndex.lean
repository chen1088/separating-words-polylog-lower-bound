import SWP.S08OrbitComparisons.Root.IdleLevel

/-! # A common index of the simple models at all levels

First enumerate representatives in the composition-factor roster. A
catalogue entry remembers an actual epimorphism, which is an isomorphism
by simplicity. This gives one model number for each isomorphism class,
including in the small-degree range where the prime attribute is one. -/
namespace SWP.RootModels

open SWP.PositiveWalk
open SWP.Schedule (Step Model)
open SWP.Earlier (Orbit)
open SWP.OrbitBudget (Fee Different)
open SWP.ModelList (Equivalent)

variable {n r K C N E D : Nat} {G : FinGroup n} {gen : Fin 2 → Fin n} {steps : List Step}
  {O : Fin r → Orbit G steps} {lab : Nat → Model → Nat} {ys zs : List Fee}

def model (o : Orbit G steps) : Model := ⟨o.node.d, o.node.T, o.node.coord.simple⟩

structure Index (K C : Nat) (O : Fin r → Orbit G steps) where
  size : Nat
  bound : size ≤ K^C
  fee : Fin size → Fee
  fit : ∀ j, (fee j).degree ≤ K
  distinct : ∀ i j, i ≠ j → Different (fee i).model (fee j).model
  index : Fin r → Fin size
  iso : ∀ x, Equivalent (model (O x)) (fee (index x)).model

def Index.number (p : Index K C O) (x : Fin r) : Fin (K^C) := Fin.castLE p.bound (p.index x)

theorem Index.same (p : Index K C O) (x y) :
    p.number x = p.number y ↔ Equivalent (model (O x)) (model (O y)) := by
  constructor
  · intro h
    have eq : p.index x = p.index y := Fin.ext (congrArg (@Fin.val (K^C)) h)
    have hx := p.iso x
    rw [eq] at hx
    exact hx.trans (p.iso y).symm
  intro h
  have eq : p.index x = p.index y := by
    apply Classical.byContradiction
    intro ne
    exact p.distinct _ _ ne ((p.iso x).symm.trans (h.trans (p.iso y)))
  exact congrArg (Fin.castLE p.bound) eq

theorem enumerate {F : Degree.Family}
    (classify : ModelBounds.ListInput F ModelList.Alt N E)
    (degree : Degree.DegreeInput F D) (big : 2 ≤ K)
    (budget : TypePrimes.modelDegreeExponent D N ≤ C)
    (joint : Reduce.Separating G gen K) (ls : ModelList.Lists G ys zs)
    (valid : ∀ x, Catalogue.Valid lab (O x)) : Nonempty (Index K C O) := by
  obtain ⟨xs, roster, clean, part⟩ := ls.data
  obtain ⟨Z, mem, cover, inj⟩ := FirstTag.Roster.enumerate_nodup xs
    (FirstTag.Roster.list_nodup clean)
  have fit (i) := ls.fit joint (part.complete (mem i))
  have distinct : ∀ i j, i ≠ j → Different (Z i).model (Z j).model :=
    fun i j ne bad => ne (inj i j (clean.unique (mem i) (mem j) bad))
  have bound := ModelBounds.models classify degree big Z fit distinct
  have pick (x) : ∃ i, Equivalent (model (O x)) (Z i).model := by
    obtain ⟨_, T, p, _, onto, _, _, _, _, f, epi⟩ := valid x
    have occurs : ModelList.Occurs G T :=
      ⟨_, p, .step .top (Schedule.term_normal _ _ _), onto⟩
    obtain ⟨fee, h, equiv⟩ := roster.complete T occurs
    obtain ⟨i, rfl⟩ := cover _ h
    exact ⟨i, (show Equivalent (model (O x)) T from ⟨f, epi⟩).trans equiv⟩
  exact ⟨⟨xs.length, Nat.le_trans bound (Nat.pow_le_pow_right (by omega) budget),
    Z, fit, distinct, fun x => Classical.choose (pick x), fun x => Classical.choose_spec (pick x)⟩⟩

end SWP.RootModels
