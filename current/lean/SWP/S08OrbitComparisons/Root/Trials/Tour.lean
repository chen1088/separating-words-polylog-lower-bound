import SWP.S08OrbitComparisons.Root.Batch

/-! # Turning the successful trials into a covering row -/

namespace SWP.RootBatch
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.OneSplit (live shared Offered)
open SWP.AtRows (projection)
open SWP.ExtraCalls (Keys)
open SWP.RootWords (Cost)
variable {n l b q r t K C e L : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {I : Dictionary l l} {a : Book lab e t} {own : Fin r → Prop} {J : Keys O q} {A : Fin q → Prop}
  {j : Fin M.size} {x : Fin r} {o : Orbit G steps}

section

namespace Trial

open SWP.Batch.Sum (left parts)
open SWP.Row (signal offer)
variable (p : Fin b → Trial M l t) {W : PositiveWord (b+l)} (st : Row.Slots W)

def refs (p : Fin b → Trial M l t) : Dictionary l b := fun h => (p h).ref

def puts (j : Fin M.size) (bit : Option (Fin t)) (h : Fin b) := (p h).put j bit

def value (j bit) (i : Fin W.length) (z) :=
  offer (refs p) (puts p j bit) st i z

def Complete (S : Fin l → Fin n) (own : Fin r → Prop) (lab : Labels M) :=
  ∀ x, own x → ∃ h i, (p h).Hit S lab (x:=x) rfl i

variable {p} (ok : ∀ h, (p h).Valid S J A own a)

include ok in
theorem supply (pos : 0 < K) (j bit i) (y : Fin (a.offers j).a) :
    Offered O (live J A) S (shared J A) (Row.ref (refs p) W) (K^e)
      (value p st j bit i ((a.offers j).probes y)) := by
  let f := a.offers j
  let _ := f.cases
  refine ⟨_,group M j,f.D y,f.probes y,value p st j bit i,K^2,Nat.pow_pos pos,
    f.data.offers.group y,f.data.offers.contains y,rfl,?_,?_,?_⟩
  · exact fun l h => f.data.offers.moves y _ _ (Nat.le_trans f.price h)
  · intro z _
    exact ⟨Row.balanced (fun h => (ok h).balance j bit) st i z,
      RootRows.keep_offer (OneSplit.subgroup J A) (fun h => (ok h).keep j bit) st i z⟩
  intro x hx
  refine ⟨lab.small x,?_⟩
  rcases parts (st.label i) with ⟨h,e⟩ | ⟨h,e⟩
  · apply AtRows.transported (g:=evalPositive G S (Row.before (refs p) st.toStops i))
      ((ok h).requested (j:=j) hx bit _)
    intro z _
    change (O x).ψ (signal G S (refs p) (puts p j bit) st i z) = _
    rw [Row.active _ _ _ _ _ e,(O x).node.action.conj]
    rfl
  left
  intro z _
  change (O x).ψ (signal G S (refs p) (puts p j bit) st i z) = _
  rw [Row.inactive _ _ _ _ _ e,(O x).node.action.one]

include ok in
theorem gate (hx : live J A x) (j bit i z) :
    projection (O x) S (Row.ref (refs p) W) (value p st j bit i z) =
      if flag (a.bits x) bit then projection (O x) S (Row.ref (refs p) W)
        (value p st j none i z) else (O x).A.one := by
  change (O x).ψ (signal G S (refs p) (puts p j bit) st i z) =
    if flag (a.bits x) bit then (O x).ψ (signal G S (refs p) (puts p j none) st i z)
      else (O x).A.one
  rcases parts (st.label i) with ⟨h,e⟩ | ⟨h,e⟩
  · rw [Row.active _ _ _ _ _ e,Row.active _ _ _ _ _ e,
      (O x).node.action.conj,(O x).node.action.conj]
    have eq : (O x).ψ (Row.trialValue G S (refs p) (puts p j bit) h z) =
        if flag (a.bits x) bit then
          (O x).ψ (Row.trialValue G S (refs p) (puts p j none) h z)
        else (O x).A.one := (ok h).gate j x hx bit z
    rw [eq]
    split
    · rfl
    exact conjugate_identity _ _
  rw [Row.inactive _ _ _ _ _ e,Row.inactive _ _ _ _ _ e,(O x).node.action.one,ite_self]

include ok st in
theorem covering (pos : 0 < K) (cross : Row.Crosses (K^2) W) (gen : EdgeRead.Generated G S)
    (act : ∀ x, own x → live J A x) (hits : Complete p S own lab) :
    Cover S J A own a (Row.ref (refs p) W) W.length := by
  intro j
  let Y := (a.offers j).probes
  refine ⟨fun bit i y => value p st j bit i (Y y),supply st ok pos j,?_,?_,?_⟩
  · intro x hx eq
    subst j
    let u := Naming.atOrbit lab (x:=x) rfl
    let Z := fun h y => (p h).put (M.index x) none (Y y)
    apply Row.cover (o:=u.node) (F:=refs p) (Z:=Z) (S:=S) cross st (lab.small x)
      (Row.navigation u.node gen)
    · exact fun h => (ok h).sound (act x hx) rfl
    obtain ⟨h,i,f⟩ := hits x hx
    exact ⟨h,i,id,f.auto,fun y => f.member _,fun y => f.on _,fun k ne y => f.off k ne _⟩
  · exact fun x hx _ bit i y => gate st ok (act x hx) j bit i (Y y)
  intro x hx miss bit i y
  exact Row.quiet (o:=(O x).node) (S:=S) (F:=refs p) (Z:=puts p j bit)
    (fun h => (ok h).quiet hx miss bit) st i (Y y)

end Trial

end

section
variable {h d : Nat}

/-! ## Paying once for the tour of the trials -/

def Tests (d : Nat) (S : Fin l → Fin n) (I : Dictionary l l)
    (J : Keys O q) (A : Fin q → Prop) (own : Fin r → Prop)
    (a : Book lab e t) (L : Nat) :=
  ∃ b, b ≤ K^d ∧ ∃ p : Fin b → Trial M l t,
    (∀ i, (p i).Valid S J A own a) ∧
    (∀ i, Cost I (p i).ref (K^d * L)) ∧ Trial.Complete p S own lab

def testDegree (d h : Nat) := Row.tourDegree d h + d

theorem Tests.cover (tests : Tests d S I J A own a L)
    (big : 2 ≤ K) (letters : l ≤ K^h) (ne : 0 < l)
    (gen : EdgeRead.Generated G S) (act : ∀ x, own x → live J A x)
    (small : ∀ i, Cost I [i] L) :
    ∃ b R, b ≤ K^testDegree d h ∧ Cost I R (K^testDegree d h * L) ∧
      Cover S J A own a R b := by
  obtain ⟨b,size,p,ok,cost,hits⟩ := tests
  obtain ⟨W,len,_,cross⟩ := Row.tour big letters size ne
  obtain ⟨st⟩ := Row.slots W
  have pos : 0 < K := by omega
  refine ⟨_,_,Nat.le_trans len (Nat.pow_le_pow_right pos (Nat.le_add_right _ d)),?_,
    Trial.covering st ok pos cross gen act hits⟩
  rw [testDegree,Nat.pow_add,Nat.mul_assoc]
  apply RootWords.cost_slots _ len
  intro z
  rcases Batch.Sum.parts z with ⟨i,eq⟩ | ⟨i,eq⟩
  · rw [eq,Row.alphabet,Row.first]
    exact cost i
  rw [eq,Row.alphabet,Row.last]
  exact (small i).mono (Nat.le_mul_of_pos_left _ (Nat.pow_pos pos))

end

end SWP.RootBatch
