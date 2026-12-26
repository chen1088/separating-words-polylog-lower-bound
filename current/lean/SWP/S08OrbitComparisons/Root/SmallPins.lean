import SWP.S08OrbitComparisons.Root.StoredRows

/-! # Parity in the witnessing quotient -/

namespace SWP.RootCycle
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit Prior)

section
open SWP.Affine (gp gp_mul gp_add gp_one)
open SWP.OrderAttr (reset)
open SWP.ExtraCalls (diff)
open SWP.WordMerge (copies)
variable {n m r K p e u L k : Nat} {G : FinGroup n} {T : FinGroup m} {steps : List Step}
  {O : Fin r → Orbit G steps} {x y : Fin r} {o : Orbit G steps} {a b c v w : Fin n}
  {π : Fin n → Fin m}

theorem powers (ep : SimpleQuotients.Epi G T π) (a i) : π (gp G a i) = gp T (π a) i := by
  induction i with
  | zero => exact ep.one
  | succ i ih => rw [gp,ep.map_mul,ih]; rfl

theorem commutes (fix : conjugate G a b = b) : G.mul a b = G.mul b a := by
  have e := congrArg (fun z => G.mul z a) fix
  change G.mul (G.mul (G.mul a b) (G.inv a)) a = _ at e
  rw [G.mul_assoc,G.inv_mul,G.mul_one] at e
  exact e

theorem central (fix : conjugate G a b = b) (k) :
    conjugate G (gp G a k) b = b := by
  induction k with
  | zero => exact conjugate_one _ _
  | succ i ih => rw [gp,conjugate_mul,fix,ih]

theorem combined (fix : conjugate G a b = b) (k) :
    gp G (G.mul b a) k = G.mul (gp G b k) (gp G a k) := by
  induction k with
  | zero => exact (G.mul_one _).symm
  | succ i ih =>
    rw [gp,ih,gp,gp,← G.mul_assoc _ b a,G.mul_assoc _ (gp G a i) b,
      commutes (central fix i),← G.mul_assoc,G.mul_assoc _ (gp G a i)]

theorem involution (sq : G.mul b b = G.one) (odd : ¬2 ∣ k) : gp G b k = b := by
  have e : k = 2*(k/2)+1 := by omega
  rw [e,gp,gp_mul,show gp G b 2 = G.one from (congrArg (fun z => G.mul z b)
    (gp_one G b)).trans sq,Mixed.gp_unit,G.one_mul]

def Hits (o : Orbit G steps) (a : Fin n) (p e : Nat) :=
  ∃ L, 0 < L ∧ gp o.P (o.θ a) L = o.P.one ∧
    (∀ i, 0 < i → gp o.P (o.θ a) i = o.P.one → L ≤ i) ∧ p^(e+1) ∣ L

def Misses (o : Orbit G steps) (a : Fin n) (p e : Nat) :=
  ∃ L, 0 < L ∧ gp o.P (o.θ a) L = o.P.one ∧ ¬p^(e+1) ∣ L

theorem oddPower (pt : RecordRead.Point o K) (a : Fin n) (u) :
    Misses o (gp G a (reset K u)) 2 0 := by
  obtain ⟨l,ord⟩ := Earlier.order o.P (o.θ a)
  refine ⟨l,ord.pos,?_,TwoLeaves.odd_order ord⟩
  rw [powers o.node.point,← gp_mul]
  rw [show reset K u * l = reset K (u*l) by rw [reset,reset,Nat.mul_assoc]]
  exact (OrderAttr.odd_iff pt.small ord).mpr (Nat.dvd_mul_left _ _)

theorem image (sch : Projective.Schreier) (pr : Prior O x y)
    (ret : gp (O y).P ((O y).θ a) k = (O y).P.one) :
    gp (O x).A ((O x).ψ a) k = (O x).A.one := by
  rw [← powers (O x).node.action]
  apply Classical.byContradiction
  intro ne
  exact ExtraCalls.detects sch pr ne ((powers (O y).node.point a k).trans ret)

theorem witness (sch : Projective.Schreier) (pr : Prior O x y)
    (ne : (O x).ψ b ≠ (O x).A.one)
    (sq : (O x).A.mul ((O x).ψ b) ((O x).ψ b) = (O x).A.one)
    (fix : conjugate (O x).A ((O x).ψ a) ((O x).ψ b) = (O x).ψ b)
    (odd : Misses (O y) a 2 0) : Hits (O y) (G.mul b a) 2 0 := by
  obtain ⟨_,l,pos,ret,min,_⟩ := Earlier.order (O y).P ((O y).θ (G.mul b a))
  refine ⟨l,pos,ret,min,?_⟩
  change 2 ∣ l
  apply Classical.byContradiction
  intro no
  obtain ⟨k,_,close,nd⟩ := odd
  have two : Periods.Prime 2 := Periods.isPrime_iff.mp (by decide)
  have prod : ¬2 ∣ l*k := fun h => nd (two.cancel no h)
  have z : gp (O x).A ((O x).ψ (G.mul b a)) (l*k) = (O x).A.one := by
    rw [gp_mul,image sch pr ret,Mixed.gp_unit]
  rw [(O x).node.action.map_mul,combined fix,involution sq prod,Nat.mul_comm l k,
    gp_mul,image sch pr close,Mixed.gp_unit,(O x).A.mul_one] at z
  exact ne z

end

section
open SWP.Affine (gp gp_mul gp_add gp_one)
open SWP.OrderAttr (reset)
open SWP.ExtraCalls (diff)
open SWP.WordMerge (copies)
variable {n m r K p e u L k : Nat} {G : FinGroup n} {T : FinGroup m} {steps : List Step}
  {O : Fin r → Orbit G steps} {x y : Fin r} {o : Orbit G steps} {a b c v w : Fin n}
  {π : Fin n → Fin m}
open SWP.BaseAction (base)
open SWP.RootBatch (Naming)
open SWP.ReadingShift (singleton)
variable {d : Nat} {z : Fin m} {i : Fin d}

/-! ## The conjugacy orbit of one marked entry -/

def Few (T : FinGroup m) (z : Fin m) (L : Nat) :=
  ∃ l, l ≤ L ∧ ∃ labels : Fin l → Fin m, ∀ f, Outer.Auto T f → ∃ j, labels j = f z

def Mark (o : Orbit G steps) (g : Fin n) (L : Nat) :=
  o.ψ g ≠ o.A.one ∧ o.A.mul (o.ψ g) (o.ψ g) = o.A.one ∧
    ∀ a, ∃ s, 0 < s ∧ s ≤ L ∧
      conjugate o.A (gp o.A (o.ψ a) s) (o.ψ g) = o.ψ g

theorem collision {α : Type} [Fintype α] (f : Fin (Fintype.card α+1) → α) :
    ∃ i j, i.val < j.val ∧ f i = f j := by
  have ne : ¬Function.Injective f := by
    intro inj
    have bound := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at bound
    omega
  apply Classical.byContradiction
  intro no
  apply ne
  intro i j eq
  rcases lt_trichotomy i j with l|h|l
  · exact (no ⟨i,j,l,eq⟩).elim
  · exact h
  exact (no ⟨j,i,l,eq.symm⟩).elim

variable (u : Naming o T d)
theorem shortOrbit (few : Few T z L) (a : Fin n) (i : Fin d) :
    ∃ s, 0 < s ∧ s ≤ d*L ∧ u.act.act (gp G a s) i = i ∧ u.spin (gp G a s) i z = z := by
  obtain ⟨l,b,c,images⟩ := few
  obtain ⟨idx,hit⟩ := Classical.axiomOfChoice
    (fun k : Nat => images _ (u.wreath.auto (gp G a k) i))
  obtain ⟨p,q,lt,e⟩ := collision (α:=Fin d × Fin l)
    (fun k => (u.act.act (gp G a k.val) i,idx k.val))
  have h := congrArg Prod.fst e
  have r : u.spin (gp G a p.val) i z = u.spin (gp G a q.val) i z :=
    (hit _).symm.trans ((congrArg c (congrArg Prod.snd e)).trans (hit _))
  have le : q.val ≤ d*l := Nat.le_trans (Nat.le_of_lt_succ q.isLt) (by simp)
  refine ⟨q.val - p.val,by omega,Nat.le_trans (by omega : q.val - p.val ≤ d*l)
    (Nat.mul_le_mul_left d b),?_⟩
  have eq : gp G a q.val = G.mul (gp G a p.val) (gp G a (q.val-p.val)) := by
    rw [← gp_add,Nat.add_sub_of_le (Nat.le_of_lt lt)]
  change u.act.act (gp G a p.val) i = u.act.act (gp G a q.val) i at h
  rw [eq,u.act.mul] at h
  have fixed := u.act.inj _ _ _ h.symm
  rw [eq,u.wreath.mul,fixed] at r
  exact ⟨fixed,(u.wreath.auto _ _).inj _ _ r.symm⟩

theorem same (ha : base o a) (hb : base o b) : o.ψ a = o.ψ b ↔ ∀ j, u.π j a = u.π j b := by
  rw [BaseAction.same o ha hb]
  constructor
  · intro eq j
    unfold Naming.π
    rw [eq]
  intro eq j
  obtain ⟨k,rfl⟩ := u.order.surjective j
  rw [← u.square,← u.square,eq]

theorem mark (ha : base o a) (atPt : ∀ j, u.π j a = singleton T i z j)
    (ne : z ≠ T.one) (sq : T.mul z z = T.one) (few : Few T z L) :
    Mark o a (d*L) := by
  have idval (j) : u.π j G.one = T.one := Section.Hom.one (π:=u.π j) (u.coords.onto j).mul u.coords.normal.group
  refine ⟨?_,?_,?_⟩
  · intro h
    have e := (same u ha u.coords.normal.group.1).mp (h.trans o.node.action.one.symm) i
    rw [atPt,ReadingShift.singleton,ite_eq_left rfl,idval] at e
    exact ne e
  · rw [← o.node.action.map_mul,← o.node.action.one]
    apply (same u (u.coords.normal.group.2.1 _ _ ha ha) u.coords.normal.group.1).mpr
    intro j
    rw [(u.coords.onto j).mul _ _ ha ha,atPt,idval,ReadingShift.singleton]
    split
    · exact sq
    exact T.one_mul _
  intro g
  obtain ⟨s,pos,le,pt,fix⟩ := shortOrbit u few g i
  refine ⟨s,pos,le,?_⟩
  rw [← powers o.node.action,← o.node.action.conj]
  apply (same u (u.coords.normal.stable _ trivial _ ha) ha).mpr
  intro j
  obtain ⟨k,rfl⟩ : ∃ k, u.act.act (gp G g s) k = j := ⟨_,u.act.redo _ _⟩
  rw [← u.law _ _ a ha,atPt,atPt,ReadingShift.singleton,ReadingShift.singleton]
  by_cases h : k = i
  · subst k
    rw [pt,ite_eq_left rfl,fix]
  have off : u.act.act (gp G g s) k ≠ i := fun e => h (u.act.inj _ _ _ (e.trans pt.symm))
  rw [ite_eq_right h,ite_eq_right off]
  exact Row.auto_one (u.wreath.auto _ _)

end

section
open SWP.ExtraCalls (Keys Pin)
open SWP.RootModels (Index)
open SWP.RootRequests (Book Labels Offers group)
open SWP.RootBatch (Naming)
open SWP.AltInvert (Dictionary)
open SWP.RootWords (PinData)
variable {n m l r K C q B c s t e v k : Nat} {G : FinGroup n} {T : FinGroup m} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {J : Keys O q} {x : Fin r}
  {A : Fin q → Prop} {S : Fin l → Fin n} {R : Dictionary 2 l} {I : Dictionary l l}

/-! ## Using a small involution without adding requests to the book -/

theorem few (p : Offers T K e) :
    ∃ z, z ≠ T.one ∧ T.mul z z = T.one ∧ Few T z (K^e) := by
  let _ := p.cases
  exact p.data.small

noncomputable def marked (p : Offers T K e) : Offers T K e :=
  { p with
    mark := Classical.choose (few p)
    live := (Classical.choose_spec (few p)).1
    square := (Classical.choose_spec (few p)).2.1}

variable (a : Book lab e t)

noncomputable def markers : Book lab e t :=
  ⟨a.pts,fun j => marked (a.offers j),a.bits⟩

theorem unchanged : (markers a).req = a.req := by
  funext i
  unfold Book.req
  cases (Book.encode M e t).symm i <;> rfl

theorem atZero (pos : 0 < K) {g : Fin n} (eq : (O x).ψ g = (markers a).marker pos x) :
    Mark (O x) g (K^(2+e)) := by
  let j := M.index x
  let i : Fin (O x).node.b := ⟨0,lab.positive x⟩
  let z := (marked (a.offers j)).mark
  let u := Naming.atOrbit lab (x:=x) rfl
  have p := lab.single a.pts (x:=x) rfl (i.castLE (lab.small x)) z
  change (O x).ψ g = (a.pts.place j (i.castLE (lab.small x))).put x z at eq
  rw [← eq] at p
  have atPt (k) : u.π k g = ReadingShift.singleton (group M j) i z k := by
    unfold Naming.π
    rw [BaseAction.map _ p]
    change (lab.localMap (x:=x) rfl).back (lab.row x k)
      ((lab.localMap (x:=x) rfl).send (lab.row x k)
        (if lab.index x (lab.row x k) = i.castLE (lab.small x) then z else (group M j).one)) = _
    rw [RootBatch.Coordinates.left,lab.index_row,ReadingShift.singleton]
    by_cases eq : k = i
    · subst k
      rw [ite_eq_left rfl,ite_eq_left rfl]
    rw [ite_eq_right eq,ite_eq_right (show k.castLE (lab.small x) ≠ i.castLE (lab.small x) from
      fun h => eq (Fin.ext (congrArg (@Fin.val (K^2)) h)))]
  obtain ⟨ne,sq,h⟩ := Classical.choose_spec (few (a.offers j))
  obtain ⟨live,two,small⟩ := mark u ⟨_,p⟩ atPt ne sq h
  refine ⟨live,two,fun v => ?_⟩
  obtain ⟨d,hd,le,fix⟩ := small v
  rw [Nat.pow_add]
  exact ⟨d,hd,Nat.le_trans le (Nat.mul_le_mul_right _ (lab.small x)),fix⟩

theorem pins {sp : ExtraCalls.Split O q k}
    (pos : 0 < K) (room : e ≤ c) (width : B ≤ K^s)
    (read : ControlGate.Record sp.Z a.bits B) (ids : RootCompact.Identified M sp.Z)
    (keys : q ≤ K^c) :
    ∃ pin, PinData K c s S R sp pin a.req ∧
      ∀ x, Mark (O x) (pin x).lift (K^(2+e)) := by
  let p := markers a
  let pin := fun x => Classical.choose (p.pts.pin p.offers pos x)
  have eq : (fun x => (O x).ψ (pin x).lift) = p.marker pos :=
    funext (fun x => Classical.choose_spec (p.pts.pin p.offers pos x))
  refine ⟨pin,?_,fun x => atZero a pos (congrFun eq x)⟩
  rw [← unchanged a]
  intro i need W sol
  rw [eq]
  exact p.program pos room width read ids keys

end

section
open SWP.ExtraCalls (Keys Pin)
open SWP.RootModels (Index)
open SWP.RootRequests (Book Labels Offers group)
open SWP.RootBatch (Naming)
open SWP.AltInvert (Dictionary)
open SWP.RootWords (PinData)
variable {n m l r K C q B c s t e v k : Nat} {G : FinGroup n} {T : FinGroup m} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {J : Keys O q} {x : Fin r}
  {A : Fin q → Prop} {S : Fin l → Fin n} {R : Dictionary 2 l} {I : Dictionary l l}
open SWP.OneSplit (branch live)
open SWP.Affine (gp)
open SWP.OrderAttr (reset)
open SWP.RootWords (Cost PairCost)
open SWP.ExtraCalls (diff)
open SWP.WordMerge (copies)
variable {L H d M₀ u : Nat} {tag : Fin q → Nat} {cut : Periods.Test}

/-! ## The parity list from actual extra calls -/

def parityWord (K u : Nat) (pair : PositiveWord l × PositiveWord l) :=
  pair.1 ++ copies pair.2 (reset K u - 1)

theorem value (pos : 0 < u) (G : FinGroup n) (S : Fin l → Fin n) (P Q : PositiveWord l) :
    evalPositive G S (parityWord K u (P,Q)) =
      G.mul (diff G S P Q) (gp G (evalPositive G S Q) (reset K u)) := by
  have gt : 0 < reset K u := Nat.mul_pos (Nat.pow_pos (by decide)) pos
  have eq : 1+(reset K u-1) = reset K u := by omega
  have step := Affine.gp_add G (evalPositive G S Q) 1 (reset K u-1)
  rw [eq,Affine.gp_one] at step
  change evalPositive G S (P ++ copies Q (reset K u-1)) = _
  rw [word_eval_append,Inverse.copies_eval,diff,step,G.mul_assoc,← G.mul_assoc (G.inv _),
    G.inv_mul,G.one_mul]

theorem price (big : 2 ≤ K) {pair : PositiveWord l × PositiveWord l}
    (h : PairCost I L pair) (u : Fin (K^(2+e))) :
    Cost I (parityWord K (u.val+1) pair) (K^(3+(2+e))*L) := by
  have pos : 0 < K := by omega
  have le : reset K (u.val+1) ≤ K^(3+(2+e)) := by
    rw [reset,Nat.pow_add K 3,Nat.pow_succ K 2,Nat.mul_comm (K^2) K]
    exact Nat.mul_le_mul (Nat.le_trans (DyadicCalendar.ceilLog_upper (Nat.pow_pos pos))
      (Nat.mul_le_mul_right _ big)) u.isLt
  have gt : 0 < reset K (u.val+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
  apply (h.1.add (h.2.repeat (Nat.le_refl _))).mono
  rw [Nat.add_comm,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

variable {sp : ExtraCalls.Split O q k} {pin : ∀ x, Pin (O x)}
  {refs : Fin steps.length → PositiveWord l}
  {pairs : Fin steps.length → PositiveWord l × PositiveWord l}
  (fam : ExtraCalls.Family S R sp pin refs M₀ pairs)

include fam in
theorem quiet (cat : Earlier.Catalogue O) (pt : RecordRead.Point (O x) K)
    (side : sp.Sside x) (j : Fin steps.length) (u : Nat) (pos : 0 < u) :
    Misses (O x) (evalPositive G S (parityWord K u (pairs j))) 2 0 := by
  have same : (O x).θ (diff G S (pairs j).1 (pairs j).2) = (O x).P.one := by
    rcases ExtraCalls.needed sp j.val with h|h
    · exact Classical.byContradiction (fun ne => fam.no cat side ⟨j,h,ne⟩)
    apply (ExtraCalls.passed (O x).node.point).mpr
    rw [(fam j).2 h]
  rw [value pos G S (pairs j).1 (pairs j).2]
  unfold Misses
  rw [(O x).node.point.map_mul,same,(O x).P.one_mul]
  exact oddPower pt _ _

include fam in
theorem strike (sch : Projective.Schreier) (pt : RecordRead.Point (O x) K)
    (small : ∀ y, Mark (O y) (pin y).lift (K^(2+e))) (side : sp.R x) :
    ∃ (j : Fin steps.length) (u : Fin (K^(2+e))),
      Hits (O x) (evalPositive G S (parityWord K (u.val+1) (pairs j))) 2 0 := by
  obtain ⟨y,w⟩ := ExtraCalls.locate side
  have mark : ExtraCalls.Mark sp (O y).level (sp.Z.key y) := ⟨y,x,w,rfl,rfl⟩
  let j : Fin steps.length := ⟨_,mark.bound⟩
  obtain ⟨_,_,_,_,h⟩ := (fam j).1 ⟨_,mark⟩
  have eq := h.request y mark
  obtain ⟨ne,sq,bounded⟩ := small y
  obtain ⟨l,pos,le,fix⟩ := bounded (evalPositive G S (pairs j).2)
  let u : Fin (K^(2+e)) := ⟨l-1,by omega⟩
  refine ⟨j,u,?_⟩
  rw [show u.val + 1 = l by dsimp [u]; omega,value pos G S (pairs j).1 (pairs j).2]
  apply witness sch w.2.1 _ _ _ (oddPower pt _ _)
  · rw [eq]
    exact ne
  · rw [eq]
    exact sq
  rw [eq,powers (O y).node.action,reset,Nat.mul_comm,Affine.gp_mul]
  exact central fix _

end

section
open SWP.ExtraCalls (Keys Pin)
open SWP.RootModels (Index)
open SWP.RootRequests (Book Labels Offers group)
open SWP.RootBatch (Naming)
open SWP.AltInvert (Dictionary)
open SWP.RootWords (PinData)
variable {n m l r K C q B c s t e v k : Nat} {G : FinGroup n} {T : FinGroup m} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {J : Keys O q} {x : Fin r}
  {A : Fin q → Prop} {S : Fin l → Fin n} {R : Dictionary 2 l} {I : Dictionary l l}
open SWP.OneSplit (branch live)
open SWP.Affine (gp)
open SWP.OrderAttr (reset)
open SWP.RootWords (Cost PairCost)
open SWP.ExtraCalls (diff)
open SWP.WordMerge (copies)
variable {L H d M₀ : Nat} {tag : Fin q → Nat} {cut : Periods.Test}

/-! ## A common separating list for the first two searches -/

structure Seed (l : Nat) where
  word : PositiveWord l
  prime : Nat
  index : Nat

def Seeds (K d : Nat) (early : Bool) (S : Fin l → Fin n) (I : Dictionary l l)
    (J : Keys O q) (A : Fin q → Prop) (tag : Fin q → Nat) (cut : Periods.Test) (L : Nat) :=
  ∃ h, h ≤ K^d ∧ ∃ f : Fin h → Seed l,
    (∀ i, Cost I (f i).word (K^d*L) ∧ Periods.Prime (f i).prime ∧
      (early = true → (f i).prime = 2) ∧
      ∀ x, branch J A tag cut false x →
        Misses (O x) (evalPositive G S (f i).word) (f i).prime (f i).index) ∧
    ∀ x, branch J A tag cut true x →
      ∃ i, Hits (O x) (evalPositive G S (f i).word) (f i).prime (f i).index

def earlyDegree (e : Nat) := 6+(2+e)

theorem firstTwo {gen : Fin 2 → Fin n} {lab₀ : Nat → Schedule.Model → Nat}
    {F D : Fin r → Nat} {attr : Fin q → Nat}
    {a : Book lab e t} (frame : RootWords.Frame K s v gen lab₀ O a.req)
    (pt : ∀ x, RecordRead.Point (O x) K) (length : 2 + steps.length ≤ (2+30)*K)
    (room : e ≤ c) (width : q ≤ K^s) (read : ControlGate.Record J a.bits q)
    (ids : RootCompact.Identified M J) (parts : q ≤ K^c)
    (weights : ExtraCalls.Weights J F D attr tag) (ok : cut.Legal H)
    (p : RootWords.Below S R I J A tag cut a.req L) :
    Seeds K (earlyDegree e) true S I J A tag cut (K^RootWords.pinPower c s * L) := by
  let ac := fun x => Classical.em (live J A x)
  let sp := ExtraCalls.splitAt weights ok ac frame.prior
  obtain ⟨pin,data,small⟩ := pins a (S:=S) (R:=R) (sp:=sp) frame.pos room width read ids parts
  obtain ⟨refs,cap,ready⟩ := RootWords.prepare_calls (sp:=sp) frame width p (fun _ h => h) data
  obtain ⟨pairs,fam⟩ := ExtraCalls.choose ready
  let m := K^(2+e)
  obtain ⟨code⟩ := Gain.pairs steps.length m
  let f : Fin (steps.length*m) → Seed l :=
    fun i => ⟨parityWord K ((code.right i).val+1) (pairs (code.left i)),2,0⟩
  have len : steps.length ≤ K^6 := by
    rw [Nat.pow_succ]
    exact Nat.le_trans (by omega : steps.length ≤ (2+30)*K)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left frame.big 5))
  refine ⟨steps.length*m,?_,f,fun i => ⟨?_,show Periods.Prime 2 from Periods.isPrime_iff.mp (by decide),fun _ => rfl,?_⟩,?_⟩
  · rw [earlyDegree,Nat.pow_add]
    exact Nat.mul_le_mul_right _ len
  · exact (price frame.big (RootWords.pair_cost fam cap (code.left i)) (code.right i)).mono
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right frame.pos (by unfold earlyDegree; omega)))
  · intro x hx
    have neg : sp.Sside x := by
      refine ⟨hx.1,fun h => ?_⟩
      have eq := (ExtraCalls.answer weights ok ac frame.prior hx.1).mp ⟨hx.1,h⟩
      exact Bool.noConfusion (hx.2.symm.trans eq)
    exact quiet fam frame.cat.covers (pt x) neg _ _ (Nat.succ_pos _)
  intro x hx
  have yes : sp.R x := (ExtraCalls.answer weights ok ac frame.prior hx.1).mpr hx.2
  obtain ⟨j,u,hit⟩ := strike fam frame.sch (pt x) small yes
  refine ⟨Extract.pack j u,?_⟩
  simp only [f,code.fst,code.snd]
  exact hit

end

end SWP.RootCycle
