import SWP.S08OrbitComparisons.Root.Trials.Fix

/-! # Using a single model in a mixed trial -/

namespace SWP.RootMix
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)

section
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.OneSplit (live shared)
open SWP.ExtraCalls (Keys Balanced diff)
open SWP.RootBatch (Naming)
variable {n l q r t K C e h z p : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {a : Book lab e t} {J : Keys O q} {A : Fin q → Prop} {j : Fin M.size} {x : Fin r}
open SWP.RootBatch (flag)
variable {own : Fin r → Prop}
variable {H : PositiveWord l}
open SWP.RootBatch (Trial)
open SWP.OneSplit (Keeps)
variable {i : Fin p}
variable {out : Option (Fin t) → Fin (M.fee j).model.size → PositiveWord l}

def single (M : Index K C O) (j : Fin M.size) (H : PositiveWord l)
    (out : Option (Fin t) → Fin (M.fee j).model.size → PositiveWord l) : Trial M l t :=
  ⟨H,fun k bit z => if eq : k = j then out bit (eq ▸ z) else H⟩

theorem home (bit z) : (single M j H out).put j bit z = out bit z := by
  simp only [single,dite_true]

theorem elsewhere {k : Fin M.size} (no : k ≠ j) (bit z) :
    (single M j H out).put k bit z = H := by
  simp only [single,dite_eq_right no]

def Meets (S : Fin l → Fin n) (lab : Labels M) (H : PositiveWord l)
    (out : Option (Fin t) → Fin (M.fee j).model.size → PositiveWord l) (x : Fin r) :=
  ∃ hx : M.index x = j, ∃ i, Row.Focus (Naming.atOrbit lab hx).node id
    (fun z => diff G S (out none z) H) i id

theorem changed (S : Fin l → Fin n) (bit) :
    (single M j H out).change S j bit = fun z => diff G S (out bit z) H := by
  funext z
  rw [Trial.change,home]
  rfl

theorem meets_hit (h : Meets (j:=j) S lab H out x) :
    ∃ i, (single M j H out).Hit S lab (x:=x) rfl i := by
  obtain ⟨hx,i,hi⟩ := h
  subst j
  refine ⟨i,?_⟩
  rw [Trial.Hit,changed]
  exact hi

theorem single_valid
    (bal : ∀ bit z, ExtraCalls.Balanced (out bit z) H)
    (keep : ∀ bit z, Keeps G S (shared J A) (out bit z) H)
    (signal : ∀ x, live J A x →
      (∀ z, (O x).ψ (diff G S (out none z) H) = (O x).A.one) ∨
        (own x ∧ Meets (j:=j) S lab H out x))
    (gate : ∀ x, live J A x → ∀ bit z, (O x).ψ (diff G S (out bit z) H) =
      if flag (a.bits x) bit then (O x).ψ (diff G S (out none z) H) else (O x).A.one) :
    (single M j H out).Valid S J A own a := by
  constructor
  · intro k bit z
    by_cases eq : k = j
    · subst k
      rw [home]
      exact bal _ _
    rw [elsewhere eq]
    exact fun _ => rfl
  · intro k bit z
    by_cases eq : k = j
    · subst k
      rw [home]
      exact keep _ _
    rw [elsewhere eq]
    exact OneSplit.unchanged (OneSplit.subgroup J A) _ _
  · intro k x hx
    by_cases eq : k = j
    · subst k
      rcases signal x hx with miss|⟨on,h,i,hit⟩
      · exact .inl (fun z => by rw [Trial.change,home]; exact miss z)
      refine .inr ⟨on,h,i,?_⟩
      rw [Trial.Hit,changed]
      exact hit
    exact .inl (fun z => (ExtraCalls.passed (O x).node.action).mpr (by rw [elsewhere eq]; rfl))
  intro k x hx bit z
  by_cases eq : k = j
  · subst k
    rw [Trial.change,Trial.change,home,home]
    exact gate _ hx _ _
  rw [Trial.change,Trial.change,elsewhere eq,elsewhere eq]
  change (O x).ψ (diff G S H H) = if _ then (O x).ψ (diff G S H H) else _
  rw [Row.unchanged,(O x).node.action.one,ite_self]

end

section
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.ExtraCalls (Keys diff)
variable {n l m b q r t K C e L h s z d p N : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {I : Dictionary l l} {a : Book lab e t} {J : Keys O q} {A : Fin q → Prop} {j : Fin M.size}
  {x : Fin r} {T : FinGroup m} {V : PositiveWord l}
variable {own : Fin r → Prop}
open SWP.ReadingShift (singleton)
open SWP.TailRead (Plan)
open SWP.Names (Cycle Vec)
variable {σ : Cycle p} {xs : Fin p → Fin d}
variable {H : PositiveWord l} {claim : Fin r → Prop}
  {Z : Option (Fin t) → Vec (M.fee j).model.size p → PositiveWord l}
open SWP.Isolate (ground program)
open SWP.RootBatch (Trial)
variable {code : Names.Code m p b} {i : Fin p}
variable {out : Option (Fin t) → Fin (M.fee j).model.size → PositiveWord l}
variable {book : Names.Code (M.fee j).model.size p b} {rows : Dictionary b (M.fee j).model.size}

/-! ## Point trials from the common family of segments -/

def Result (S : Fin l → Fin n) (I : Dictionary l l) (J : Keys O q) (A : Fin q → Prop)
    (own : Fin r → Prop) (a : Book lab e t) (claim : Fin r → Prop)
    (L d : Nat) (T : Trial M l t) :=
  T.Valid S J A own a ∧ Paid K I L d T.ref ∧
    ∀ x, claim x → ∃ i, T.Hit S lab (x:=x) rfl i

theorem point_trial (family : Family S J A own a j claim σ H Z)
    (plan : Isolate.Plan (group M j) σ book
      (fun z => singleton (group M j) i z) s N rows)
    (paid : Paid K I L d (ground H (p*s) N)) :
    ∃ T, Result S I J A own a claim L d T := by
  let out := fun bit => program book rows s H (Z bit)
  let ref := ground H (p*s) N
  have active (x) (h : claim x) : own x ∧ Meets (j:=j) S lab ref out x := by
    obtain ⟨on,hj,xs,sig⟩ := family.active x h
    exact ⟨on,hj,xs i,isolate_point sig plan⟩
  refine ⟨single M j ref out,?_,paid,fun x h => meets_hit (active x h).2⟩
  apply single_valid
  · exact fun bit z => (plan.costs z (Z₁:=Z bit) (fun _ _ => family.balance _ _)).1
  · intro bit z
    unfold ref out program
    rw [← (plan.valid z).1]
    exact emit_keeps _ plan.block (fun _ => family.keep _ _)
  · intro x hx
    by_cases hit : claim x
    · exact .inr (active x hit)
    exact .inl (fun z => plan.quiet (V:=H) (Z₁:=Z none) (S:=S) z (O x).node.action
      (fun _ _ => family.quiet x hx hit _))
  intro x hx bit z
  split
  · rename_i on
    have eq : (O x).ψ (evalPositive G S (out bit z)) = (O x).ψ (evalPositive G S (out none z)) := by
      apply emit_equal
      intro k
      rw [family.gate _ hx,ite_eq_left on]
    rw [diff,diff,(O x).node.action.map_mul,(O x).node.action.map_mul,eq]
  · rename_i off
    exact plan.quiet (V:=H) (Z₁:=Z bit) (S:=S) z (O x).node.action
      (fun _ _ => by rw [family.gate _ hx,ite_eq_right off])

def pointDegree (e d : Nat) := Isolate.degree e 2 e + (2+3+d)

theorem Family.point (fam : Family S J A own a j claim σ H Z)
    (big : 2 ≤ K) (pos : 0 < p) (fit : p ≤ K^2) (price : Paid K I L d H) :
    ∃ T, Result S I J A own a claim L (pointDegree e d) T := by
  let _ := (a.offers j).cases
  obtain ⟨b,cost,data⟩ := (a.offers j).data.reader
  obtain ⟨k,len,f,cover⟩ := outer M j
  obtain ⟨n,⟨code⟩⟩ := Names.label (group M j) p
  let i : Fin p := ⟨0,pos⟩
  obtain ⟨s,le,rows,plan⟩ := Isolate.prepare data (a.offers j).data.powers σ pos code
    (fun z => singleton (group M j) i z) cover (Nat.le_refl _)
  have count := Isolate.polynomial big cost fit (Nat.le_refl (K^e))
  have bound : p*s ≤ K^(2+3) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul fit (Nat.le_trans le len)
  exact point_trial fam plan ((price.many bound).many count)

end

section
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.OneSplit (branch)
open SWP.ExtraCalls (Keys)
open SWP.RootBatch (Split)
variable {n l m q r t K C e L h s z v d p c : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {I : Dictionary l l} {E : Dictionary 2 l} {a : Book lab e t} {J : Keys O q} {A : Fin q → Prop}
  {tag : Fin q → Nat} {cut : Periods.Test} {j : Fin M.size} {T : FinGroup m} {early dir : Bool}
  {P V : PositiveWord l}
variable {W : Fin c → PositiveWord l}
variable {w : Spacers (G:=G) S W V p}
open SWP.TailRead (left)
variable {B : PositiveWord l} {Θ : Type} {U : Θ → PositiveWord l}
variable {Y : Θ → PositiveWord l} {θ : Θ}
open SWP.RootCycle (Candidate Valid)
variable {f : Candidate l} {wait : Nat} {y : Fin d} {R : Region M (branch J A tag cut true) j d}

/-! ## A complete trial on one candidate, wait and region -/

def trialDegree (C h s z e v : Nat) :=
  pointDegree e (segmentDegree C e v (halfDegree h s z e v) z)

theorem one_trial (u : Split K h s z v early S E I J A tag cut a L)
    (valid : Valid f K early S I O (branch J A tag cut false) (K^z*L))
    (price : Paid K I L (returnDegree h s z e v) P)
    {w : Spacers (G:=G) S W f.word f.p}
    (ready : ∀ dir, AtEnd a S E J A tag cut P w dir)
    (pos : 0 < wait) (len : wait ≤ K^10) (R : Region M (branch J A tag cut true) j d)
    (y : Fin d) :
    ∃ T, Result S I J A (branch J A tag cut true) a
      (Accepted lab (branch J A tag cut true) j S P f.word wait y f.p)
      L (trialDegree C h s z e v) T := by
  let B := half P f.word wait f.p K e v
  obtain ⟨⟨U,left⟩,served⟩ := halves u.big u.ore u.width (ready true) valid.fit pos R y
  have cost : Paid K I L (halfDegree h s z e v) B :=
    half_paid u.big price valid.short len valid.fit
  have other : Opposite S O (branch J A tag cut false) U B f.word f.p :=
    ⟨valid.prime,valid.miss,fun _ hx θ => based u.catalogue u.fam hx.1 (left.keep θ)⟩
  obtain ⟨Y,right,lc⟩ := finish_right (z:=z) u.big u.ore u.width other (ready false)
    served valid.fit cost valid.short (fun θ => (left.same θ).1)
  exact (family u.catalogue u.fam valid.prime left right).point u.big valid.prime.pos
    valid.fit (lc _)

end

section
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.RootBatch (Naming)
variable {n l m b r t K C e h z d p c : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {a : Book lab e t} {j : Fin M.size} {x : Fin r} {T : FinGroup m}
variable {own : Fin r → Prop}
open SWP.RootCycle (Candidate)
variable {y : Fin d}
variable {menu : Fin b → Candidate l} {refs : Fin b → PositiveWord l}

/-! ## Counting model, time and point choices without counting orbits -/

structure Choice (lab : Labels M) (own : Fin r → Prop) (b : Nat) where
  seed : Fin b
  clock : Fin (K^10)
  model : Fin M.size
  dim : Nat
  region : Region M own model dim
  point : Fin dim

namespace Choice

abbrev Space (M : Index K C O) (b) :=
  Fin b × Fin (K^10) × Fin M.size × Fin (K^2) × Fin (K^2)

def encode (c : Choice lab own b) : Space M b :=
  (c.seed,c.clock,c.model,⟨c.dim-1,by
    have := c.region.size lab
    have := c.region.pos lab
    omega⟩,c.point.castLE (c.region.size lab))

theorem injective : Function.Injective (encode (lab:=lab) (own:=own) (b:=b)) := by
  rintro ⟨i,l,j,d,h,y⟩ ⟨i',l',j',d',h',y'⟩ eq
  simp only [encode,Prod.mk.injEq,Fin.ext_iff,Fin.val_castLE] at eq
  obtain ⟨hi,hl,hj,hd,hy⟩ := eq
  obtain rfl := Fin.ext hj
  have e : d = d' := by
    have := h.pos lab
    have := h'.pos lab
    omega
  subst d'
  rw [Fin.ext hi,Fin.ext hl,Fin.ext hy]

def count (C z : Nat) := z+(10+(C+(2+2)))

theorem bound (lab : Labels M) (own : Fin r → Prop) (len : b ≤ K^z) :
    ∃ n, n ≤ K^count C z ∧ Nonempty (Choice lab own b ≃ Fin n) := by
  classical
  let _ : Fintype (Choice lab own b) := Fintype.ofInjective encode injective
  refine ⟨_,?_,⟨Fintype.equivFin _⟩⟩
  have a := Fintype.card_le_of_injective
    (encode (lab:=lab) (own:=own) (b:=b)) injective
  simp only [Space,Fintype.card_prod,Fintype.card_fin] at a
  apply Nat.le_trans a
  simp only [count,Nat.pow_add]
  exact Nat.mul_le_mul len (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ M.bound))

def accepts (menu : Fin b → Candidate l) (refs : Fin b → PositiveWord l)
    (S : Fin l → Fin n) (c : Choice lab own b) :=
  Accepted lab own c.model S (refs c.seed) (menu c.seed).word (c.clock.val+1) c.point (menu c.seed).p

theorem cover (big : 2 ≤ K)
    (hit : ∀ x, own x → ∀ {m d} {T : FinGroup m} (u : Naming (O x) T d), d ≤ K^2 →
      ∃ j i, Trials.Period u.act (evalPositive G S (menu j).word) i (menu j).p)
    (back : ∀ j x, own x → ∀ {m d} {T : FinGroup m} (u : Naming (O x) T d),
      Row.ReturnBound u.act (evalPositive G S (refs j)) K (menu j).p)
    (hx : own x) : ∃ c : Choice lab own b, c.accepts menu refs S x := by
  let u := Naming.atOrbit lab (x:=x) rfl
  obtain ⟨j,i,per⟩ := hit x hx u (lab.small x)
  obtain ⟨l,pos,len,ok⟩ := Row.accepted big (lab.small x) per (back j x hx u)
  have here : Here M own (M.index x) (O x).node.b x := ⟨hx,rfl,rfl⟩
  refine ⟨⟨j,⟨l-1,by omega⟩,M.index x,_,⟨x,here⟩,i⟩,here,?_⟩
  dsimp only
  rw [Nat.sub_add_cancel pos]
  exact ok

end Choice

end

end SWP.RootMix
