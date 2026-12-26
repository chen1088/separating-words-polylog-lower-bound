import SWP.S08OrbitComparisons.Root.Marked

/-! # Recording the point and action directory

Use one entry for every point number and one for every tuple of a
model, point, letter and probe. The list of probes is fixed before
the gates are installed. -/
namespace SWP.RootRequests

open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.RootCitations (Parameters Inputs)
open SWP.Earlier (Orbit)
open SWP.RootLevel
open SWP.RootModels (Index)
variable {n b K h R r C e t m : Nat} {G : FinGroup n} {p : Parameters} {S : Fin b → Fin n}
  {steps : List Step} {O : Fin r → Orbit G steps} {M : Index K C O} {T : FinGroup m}

theorem Offers.count (v : Offers T K e) : v.a ≤ K^e := by
  let _ := v.cases
  obtain ⟨_,bound,data⟩ := v.data.reader
  exact Nat.le_trans data.count bound

def Offers.pad (v : Offers T K e) (z : Fin (K^e)) :=
  if h : z.val < v.a then v.probes ⟨_,h⟩ else T.one

theorem Offers.padded (v : Offers T K e) (i : Fin v.a) :
    v.pad (i.castLE v.count) = v.probes i := by
  unfold pad
  rw [dite_eq_left (show (i.castLE v.count).val < v.a from i.isLt)]
  rfl

def extraPower (C h e : Nat) := 2 + (C + (2 + (h + e))) + 1

def extraCost (p : Parameters) (h : Nat) := indexCost p h + 2 + 2 + actionRate p h

abbrev Feature (M : Index K C O) (b e : Nat) :=
  Fin (K^2) ⊕ (Fin M.size × Fin (K^2) × Fin b × Fin (K^e))

def length (M : Index K C O) (b e : Nat) := Fintype.card (Feature M b e)

theorem length_le (M : Index K C O) (e : Nat) (big : 2 ≤ K) (fit : b ≤ K^h) :
    length M b e ≤ K^extraPower C h e := by
  have j : Gate.Bound K C M.size := ⟨M.bound⟩
  have k : Gate.Bound K h b := ⟨fit⟩
  have d : Gate.Bound K 2 (K^2) := ⟨Nat.le_refl _⟩
  have z : Gate.Bound K e (K^e) := ⟨Nat.le_refl _⟩
  simp only [length, Feature, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  exact (d.plus (j.prod (d.prod (k.prod z))) big).le

variable (l : Labels M) (S : Fin b → Fin n) (F : ∀ j, Offers (group M j) K e)

def fact (x : Fin r) : Feature M b e → Prop
  | .inl i => i.val < (O x).node.b
  | .inr (j,i,k,z) => reports l x j i.val (S k) ((F j).pad z)

noncomputable def flags (x : Fin r) (i : Fin (length M b e)) : Bool := by
  classical
  exact decide (fact l S F x ((Fintype.equivFin (Feature M b e)).symm i))

theorem flag (x : Fin r) (f : Feature M b e) :
    flags l S F x (Fintype.equivFin _ f) = true ↔ fact l S F x f := by
  simp only [flags, decide_eq_true_eq, Equiv.symm_apply_apply]

variable {S l} {u' : System p K h R G S steps}

theorem readable (a : Atlas u' O) (inp : Inputs p) (fit : Fits steps K) :
    ReadsBits u' O (flags (a.labels M) S F) (extraCost p h) := by
  intro i
  obtain ⟨f,rfl⟩ := (Fintype.equivFin (Feature M b e)).surjective i
  intro s j
  rcases f with i | ⟨m,i,k,z⟩
  · apply ((a.present i.val s j).mono (Nat.le_add_right _ _)).congr
    exact fun v => (flag (a.labels M) S F v.x (.inl i)).symm
  apply ((a.reports_read M inp fit m i.val k ((F m).pad z) s j).mono
    (Nat.le_add_left _ _)).congr
  exact fun v => (flag (a.labels M) S F v.x (.inr (m,i,k,z))).symm

structure Book.Indexed (a : Book l e t) (S : Fin b → Fin n) : Prop where
  point : ∀ i : Fin (K^2), ∃ z, ∀ x, a.bits x z = true ↔ i.val < (O x).node.b
  action : ∀ m (i : Fin (K^2)) k (y : Fin (a.offers m).a), ∃ z, ∀ x,
    a.bits x z = true ↔ reports l x m i.val (S k) ((a.offers m).probes y)

theorem indexed (a : Book l e t)
    (embed : ∀ i, ∃ z, ∀ x, a.bits x z = flags l S a.offers x i) : a.Indexed S := by
  constructor
  · intro i
    obtain ⟨z,hz⟩ := embed (Fintype.equivFin _ (.inl i))
    refine ⟨z, fun x => ?_⟩
    rw [hz]
    exact flag l S a.offers x (.inl i)
  intro m i k y
  let f : Feature M b e := .inr (m,i,k,y.castLE (a.offers m).count)
  obtain ⟨z,hz⟩ := embed (Fintype.equivFin _ f)
  refine ⟨z, fun x => ?_⟩
  rw [hz, flag]
  simp only [f, fact, Offers.padded]

end SWP.RootRequests
