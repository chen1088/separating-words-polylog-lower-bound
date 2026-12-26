import SWP.S07OrbitRouting.Readers.OrderAttr

/-! # Canonical representatives of the simple kernels at one level -/

namespace SWP.RecordRead
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step Model term term_normal)
open SWP.OrbitPull (Eligible Lifted Attached)
open SWP.OrbitBudget (entry earlier)
open SWP.OrbitTests (step_eq)
open SWP.LevelNames (Inside Short Named Readers Correction Inner bracket)
open SWP.SimpleQuotients (Epi comm)
variable {a b c e f h i j l m n q r s t u v C K L M : Nat} {G : FinGroup n} {T : FinGroup m}
  {S : Fin b → Fin n} {P : FinGroup f} {θ : Fin n → Fin f} {ψ : Fin n → Fin m} {steps : List Step}
  {mods : List Model} {x y z : Fin n} {V W : SignedWord b}

section

set_option genInjectivity false in
structure Frames (G : FinGroup n) (steps : List Step) (j : Nat) where
  count : Nat
  model : Fin count → Model
  eligible : ∀ i, Eligible steps j (model i)
  valid : ∀ i, (Fin n → Fin (model i).size) → Prop
  onto : ∀ i π, valid i π → Onto G (term G steps j) (model i).group π
  covers : ∀ D : Model, Eligible steps j D → ∀ p, Onto G (term G steps j) D.group p →
    ∃ i π, valid i π ∧ ∀ z, term G steps j z → (π z = (model i).group.one ↔ p z = D.group.one)

variable (A : Frames G steps j)

def Frames.group (i) := (A.model i).group
abbrev Frames.Label := ∀ i, Fin (A.model i).size
abbrev Frames.Test := ∀ i, (Fin n → Fin (A.model i).size) → Prop

theorem Frames.hom (i π) (h : A.valid i π) :
    Hom G (term G steps j) (A.group i) π := (A.onto i π h).mul

theorem Frames.kills (i π) (h : A.valid i π) (hx : term G steps (j+1) x) :
    π x = (A.group i).one := by
  obtain ⟨ms,a,b⟩ := A.eligible i
  rw [step_eq G a] at hx
  exact hx.2 _ b π (A.onto _ _ h)

theorem Frames.pull (ep : Epi G P θ) (D : Model) (ok : Eligible steps j D)
    (p) (onto : Onto P (term P steps j) D.group p) :
    ∃ i π, A.valid i π ∧ Lifted G steps j P θ (A.group i) π ∧
      ∀ x, term G steps j x → (π x = (A.group i).one ↔ p (θ x) = D.group.one) := by
  have q := (OrbitPull.maps ep steps j).pull onto
  obtain ⟨i,π,h,e⟩ := A.covers D ok _ q
  refine ⟨i,π,h,OrbitPull.lift ep (A.onto _ _ h) ?_,e⟩
  intro y hy eq
  apply (e _ hy).mpr
  rw [eq]
  exact (show Hom P (term P steps j) D.group p from onto.mul).one (term_normal _ _ _).group

theorem Frames.pass (ep : Epi G P θ) (stage : entry steps j = some (.simple mods))
    (hx : term G steps j x)
    (clear : ∀ i π, A.valid i π → Lifted G steps j P θ (A.group i) π →
      π x = (A.group i).one) : term P steps (j+1) (θ x) := by
  rw [step_eq P stage]
  refine ⟨(OrbitPull.maps ep steps j).into x hx,?_⟩
  intro D mem p onto
  obtain ⟨i,π,h,lift,e⟩ := A.pull ep D ⟨_,stage,mem⟩ p onto
  exact (e x hx).mp (clear _ _ h lift)

end

section
variable {A : Frames G steps l}

/-! ## One correction at a simple step works in every point quotient -/

theorem pulled_inner (ep : Epi G P θ) (live : term P steps l (θ (evalWord G S V)))
    {π : Fin n → Fin m} {p : Fin f → Fin m} (onto : Onto P (term P steps l) T p)
    (matchP : ∀ x, term G steps l x → p (θ x) = π x) :
    Inner G S (term G steps l) T π V (p (θ (evalWord G S V))) := by
  intro y hy
  have z := (term_normal G steps l).stable (evalWord G S V) trivial y hy
  have hom : Hom P (term P steps l) T p := onto.mul
  rw [← matchP _ z,ep.conj,hom.conj (term_normal _ _ _).group live
    ((OrbitPull.maps ep steps l).into _ hy),matchP y hy]

theorem correct (ep : Epi G P θ) (stage : entry steps l = some (.simple mods))
    (live : term P steps l (θ (evalWord G S V))) (inside : Inside G S (term G steps l) W)
    (fix : Correction G S (term G steps l) A.group A.valid V W) :
    term P steps (l+1) (θ (evalWord G S (V ++ W))) := by
  have hw := (OrbitPull.maps ep steps l).into _ inside
  have inL : term P steps l (θ (evalWord G S (V ++ W))) := by
    rw [CosetWords.eval_append,ep.map_mul]
    exact (term_normal P steps l).group.2.1 _ _ live hw
  obtain ⟨z,hz,e⟩ := (OrbitPull.maps ep steps l).onto _ inL
  rw [← e]
  apply A.pass ep stage hz
  rintro i π valid ⟨p,onto,matchP⟩
  have hom : Hom P (term P steps l) (A.group i) p := onto.mul
  have inv := fix i π valid _ (pulled_inner ep live onto matchP)
  rw [← matchP _ hz,e,CosetWords.eval_append,ep.map_mul,hom _ _ live hw,
    matchP _ inside,inv,(A.group i).mul_inv]

def Advance (G : FinGroup n) (S : Fin b → Fin n) (steps : List Step) (l : Nat)
    (V W : SignedWord b) :=
  ∀ f (P : FinGroup f) (θ : Fin n → Fin f), Epi G P θ →
    term P steps l (θ (evalWord G S V)) → term P steps (l+1) (θ (evalWord G S (V ++ W)))

theorem factor (t M : Nat) (le : V.length ≤ L) (cost : t ≤ L) (c) :
    V.length + c*(M*LevelNames.price t V) ≤ (1+c*(M*6))*L := by
  have h : LevelNames.price t V ≤ 6*L := by
    change _ ≤ (2+4)*L
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ le) (Nat.mul_le_mul_left _ cost)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc c,Nat.mul_assoc M]
  exact Nat.add_le_add le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))

theorem advance (stage : entry steps l = some (.simple mods))
    (names : Named G S (term G steps l) A.group A.valid t) (read : Readers A.group M)
    (cost : t ≤ L) (le : V.length ≤ L) :
    ∃ W, Inside G S (term G steps l) W ∧ Advance G S steps l V W ∧
      (V ++ W).length ≤ (1+A.count*(M*6))*L := by
  obtain ⟨W,clean,fix⟩ := LevelNames.correction names (term_normal _ _ _) read V
  refine ⟨W,clean.1.1,fun _ _ _ ep live => correct ep stage live clean.1.1 fix,?_⟩
  rw [List.length_append]
  exact Nat.le_trans (Nat.add_le_add_left clean.1.2 _) (factor _ _ le cost _)

end

section
variable (A : Frames G steps j)

/-! ## Initial witness prescriptions and the simultaneous free-orbit condition -/

def Writes (S : Fin b → Fin n) (R : A.Test) (a : A.Label) (W : SignedWord b) :=
  ∀ i π, A.valid i π →
    (R i π → π (evalWord G S W) = a i) ∧ (¬R i π → π (evalWord G S W) = (A.group i).one)

def Free (R : A.Test) (P : FinGroup f) (θ : Fin n → Fin f) :=
  ∀ i π, A.valid i π → Lifted G steps j P θ (A.group i) π → ¬R i π

def Match (R : A.Test) (P : FinGroup f) (θ : Fin n → Fin f) :=
  ∃ i π, A.valid i π ∧ Lifted G steps j P θ (A.group i) π ∧ R i π

def Prescribe (S : Fin b → Fin n) (R : A.Test) (L : Nat) :=
  ∀ a, ∃ W, Short G S (term G steps j) L W ∧ Writes A S R a W

def Reached (S : Fin b → Fin n) (R : A.Test) (l : Nat) (W : SignedWord b) :=
  ∀ f (P : FinGroup f) (θ : Fin n → Fin f), Epi G P θ → Free A R P θ →
    term P steps l (θ (evalWord G S W))

def Lift (S : Fin b → Fin n) (R : A.Test) (l L : Nat) :=
  ∀ a, ∃ W, Short G S (term G steps j) L W ∧ Writes A S R a W ∧ Reached A S R l W

variable {A : Frames G steps j} {R : A.Test} {a₀ a₁ a₂ : A.Label}

theorem free_iff : Free A R P θ ↔ ¬Match A R P θ :=
  ⟨fun p ⟨i,π,a,b,c⟩ => p i π a b c,fun p i π a b c => p ⟨i,π,a,b,c⟩⟩

theorem start (stage : entry steps j = some (.simple mods)) (names : Prescribe A S R L) :
    Lift A S R (j+1) L := by
  intro a
  obtain ⟨W,len,ok⟩ := names a
  refine ⟨W,len,ok,?_⟩
  intro f P θ ep free
  exact A.pass ep stage len.1 (fun i π v q => (ok i π v).2 (free _ _ v q))

theorem Writes.preserve (ok : Writes A S R a₀ V) (p : Inside G S (term G steps j) V)
    (q : Inside G S (term G steps l) W) (le : j+1 ≤ l) : Writes A S R a₀ (V ++ W) := by
  have u := earlier steps le q
  have v := earlier steps (Nat.le_succ j) u
  intro i π h
  rw [CosetWords.eval_append,A.hom _ _ h _ _ p v,A.kills _ _ h u,(A.group i).mul_one]
  exact ok _ _ h

theorem Writes.comm (u : Writes A S R a₁ V) (v : Writes A S R a₂ W)
    (p : Inside G S (term G steps j) V) (q : Inside G S (term G steps j) W)
    (eq : ∀ i, comm (A.group i) (a₁ i) (a₂ i) = a₀ i) :
    Writes A S R a₀ (bracket V W) := by
  intro i π h
  rw [LevelNames.bracket_eval,Schedule.comm_map (term_normal G steps j).group
    (A.hom _ _ h) p q]
  constructor
  · intro b
    rw [(u _ _ h).1 b,(v _ _ h).1 b,eq]
  intro b
  rw [(u _ _ h).2 b,Mixed.left_zero]

end

section
variable {A : Frames G steps j} {R : A.Test} {a₀ a₁ a₂ : A.Label}

/-! ## Simultaneous lifting through derived and simple steps -/

theorem split (ore : ∀ i, Mixed.Ore (A.group i)) (a : A.Label) :
    ∃ y z : A.Label, ∀ i, comm (A.group i) (y i) (z i) = a i := by
  obtain ⟨p,e⟩ := Extract.choose (X:=fun i => Fin (A.model i).size × Fin (A.model i).size)
    (fun i p => comm (A.group i) p.1 p.2 = a i) (by
      intro i
      obtain ⟨x,y,e⟩ := ore i (a i)
      exact ⟨(x,y),e⟩)
  exact ⟨fun i => (p i).1,fun i => (p i).2,e⟩

theorem Lift.cost (p : Lift A S R l t) (le : t ≤ L) : Lift A S R l L := by
  intro a
  obtain ⟨W,len,ok,r⟩ := p a
  exact ⟨W,LevelNames.bounded len le,ok,r⟩

theorem Lift.derived (p : Lift A S R l L) (ore : ∀ i, Mixed.Ore (A.group i))
    (stage : entry steps l = some .derived) : Lift A S R (l+1) (4*L) := by
  intro a
  obtain ⟨u,v,eq⟩ := split ore a
  obtain ⟨V,sV,wV,rV⟩ := p u
  obtain ⟨W,sW,wW,rW⟩ := p v
  refine ⟨bracket V W,LevelNames.bracket_short (term_normal _ _ _).group sV sW,
    wV.comm wW sV.1 sW.1 eq,?_⟩
  intro f P θ ep free
  rw [step_eq P stage,LevelNames.bracket_eval,ep.comm]
  exact Schedule.derived_mem (rV _ _ _ ep free) (rW _ _ _ ep free)

theorem Lift.simple {C : Frames G steps l} (p : Lift A S R l L) (le : j+1 ≤ l)
    (stage : entry steps l = some (.simple mods))
    (names : Named G S (term G steps l) C.group C.valid t) (read : Readers C.group M)
    (cost : t ≤ L) : Lift A S R (l+1) ((1+C.count*(M*6))*L) := by
  intro a
  obtain ⟨V,len,ok,r⟩ := p a
  obtain ⟨W,hw,pass,short⟩ := advance stage names read cost len.2
  refine ⟨V ++ W,⟨?_,short⟩,ok.preserve len.1 hw le,?_⟩
  · rw [Inside,CosetWords.eval_append]
    exact (term_normal G steps j).group.2.1 _ _ len.1
      (earlier steps (Nat.le_trans (Nat.le_succ _) le) hw)
  intro f P θ ep free
  exact pass _ _ _ ep (r _ _ _ ep free)

end

section
variable {A : Frames G steps j} {R : A.Test} {a₀ a₁ a₂ : A.Label}
variable {price : Nat → Nat}

/-! ## Adding the logarithmic costs of the detector lift -/

def spent (price : Nat → Nat) : Nat → Nat
  | 0 => 0
  | l+1 => spent price l + price l

def allowance (price : Nat → Nat) (l L : Nat) := 2^(spent price l)*L

theorem initial (price l L) : L ≤ allowance price l L :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

theorem recur (price l L) :
    allowance price (l+1) L = 2^(price l)*allowance price l L := by
  rw [allowance,spent,Nat.add_comm,Nat.pow_add,Nat.mul_assoc]
  rfl

structure Calendar (G : FinGroup n) (S : Fin b → Fin n) (steps : List Step)
    (j L : Nat) (price : Nat → Nat) : Prop where
  derived : ∀ l, j < l → l < steps.length → entry steps l = some .derived → 4 ≤ 2^(price l)
  simple : ∀ l, j < l → l < steps.length → ∀ mods, entry steps l = some (.simple mods) →
    ∃ C : Frames G steps l, ∃ t M, t ≤ L ∧ Named G S (term G steps l) C.group C.valid t ∧
      Readers C.group M ∧ 1+C.count*(M*6) ≤ 2^(price l)

theorem lift_to (data : Calendar G S steps j L price)
    (ore : ∀ i, Mixed.Ore (A.group i)) (stage : entry steps j = some (.simple mods))
    (names : Prescribe A S R L) (le : j+1 ≤ l) (fit : l ≤ steps.length) :
    Lift A S R l (allowance price l L) := by
  induction le with
  | refl => exact (start stage names).cost (initial _ _ _)
  | @step l le ih =>
    have p := ih (Nat.le_of_succ_le fit)
    obtain ⟨s,e⟩ := OrbitTests.exists_entry fit
    rw [recur]
    cases s with
    | derived =>
      exact (p.derived ore e).cost (Nat.mul_le_mul_right _ (data.derived l le fit e))
    | simple ms =>
      obtain ⟨C,t,M,b,names,read,fee⟩ := data.simple l le fit ms e
      exact (p.simple le e names read (Nat.le_trans b (initial _ _ _))).cost
        (Nat.mul_le_mul_right _ fee)

theorem total (words : L ≤ 2^(u*K)) (fees : spent price l ≤ v*K) :
    allowance price l L ≤ 2^((v+u)*K) :=
  LevelNames.combine (Nat.pow_le_pow_right (by decide) fees) words

/-! ## A word that is trivial in exactly the witness-free point quotients -/

def Ends (G : FinGroup n) (steps : List Step) :=
  ∀ z, term G steps steps.length z → z = G.one

theorem Ends.image (finish : Ends G steps) (ep : Epi G P θ) (z)
    (h : term P steps steps.length z) : z = P.one := by
  obtain ⟨x,hx,rfl⟩ := (OrbitPull.maps ep steps _).onto _ h
  rw [finish x hx,ep.one]

theorem Frames.active (A : Frames G steps j) : ∃ a : A.Label, ∀ i, a i ≠ (A.group i).one := by
  apply Extract.choose (X:=fun i => Fin (A.model i).size) (fun i z => z ≠ (A.group i).one)
  intro i
  obtain ⟨x,y,h⟩ := (A.model i).simple.1
  exact ⟨comm (A.group i) x y,fun e => h ((SimpleQuotients.comm_one _ _ _).mp e)⟩

def Detects (A : Frames G steps j) (S : Fin b → Fin n) (R : A.Test) (V : SignedWord b) :=
  ∀ f (P : FinGroup f) (θ : Fin n → Fin f), Epi G P θ →
    (θ (evalWord G S V) = P.one ↔ ¬Match A R P θ)

theorem detector (finish : Ends G steps) (p : Lift A S R steps.length L) :
    ∃ V, Short G S (term G steps j) L V ∧ Detects A S R V := by
  obtain ⟨a,nontrivial⟩ := A.active
  obtain ⟨V,len,ok,reach⟩ := p a
  refine ⟨V,len,?_⟩
  intro f P θ ep
  constructor
  · rintro eq ⟨i,π,h,lift,m⟩
    exact nontrivial i (((ok i π h).1 m).symm.trans (lift.kill len.1 eq))
  intro free
  exact finish.image ep _ (reach _ _ _ ep (free_iff.mpr free))

theorem word (finish : Ends G steps) (data : Calendar G S steps j L price)
    (ore : ∀ i, Mixed.Ore (A.group i)) (stage : entry steps j = some (.simple mods))
    (names : Prescribe A S R L) (le : j < steps.length)
    (words : L ≤ 2^(u*K)) (fees : spent price steps.length ≤ v*K) :
    ∃ V, Short G S (term G steps j) (2^((v+u)*K)) V ∧ Detects A S R V :=
  detector finish ((lift_to data ore stage names le (Nat.le_refl _)).cost (total words fees))

end

section
variable {A : Frames G steps j} {R : A.Test} {a₀ a₁ a₂ : A.Label}
open Earlier (Orbit Prior Catalogue)
variable {O : Fin r → Orbit G steps} {X : Fin r → Prop} {y₀ : Fin r}

/-! ## Matching a canonical coordinate is exactly matching an earlier prerequisite -/

def Linked (A : Frames G steps j) (R : A.Test) (O : Fin r → Orbit G steps)
    (X : Fin r → Prop) :=
  ∀ z, (O z).level = j → ∀ D : Model, ∀ p,
    Attached G (term G steps j) D.group p (O z).A (O z).ψ →
    ∀ i π, A.valid i π →
      (∀ x, term G steps j x → (π x = (A.group i).one ↔ p x = D.group.one)) →
      (R i π ↔ X z)

def Found (O : Fin r → Orbit G steps) (y : Fin r) (j : Nat) (X : Fin r → Prop) :=
  ∃ z, (O z).level = j ∧ Prior O z y ∧ X z

theorem identifies (sch : Projective.Schreier) (catalogue : Catalogue O)
    (link : Linked A R O X) (lt : j < (O y₀).level) :
    Match A R (O y₀).P (O y₀).θ ↔ Found O y₀ j X := by
  have ep := (O y₀).node.point
  constructor
  · rintro ⟨i,π,v,h,m⟩
    obtain ⟨z,e,att⟩ := catalogue j _ _ (A.eligible i) (A.onto i π v)
    refine ⟨z,e,⟨A.model i,π,?_,?_⟩,?_⟩
    · rw [e]
      exact (OrbitPull.strict_iff (O y₀).node sch).mpr ⟨lt,A.eligible i,h⟩
    · rw [e]
      exact att
    exact (link z e (A.model i) π att i π v (fun _ _ => Iff.rfl)).mp m
  rintro ⟨z,e,⟨D,p,pr,att⟩,x⟩
  rw [e] at pr att
  obtain ⟨_,mem,h⟩ := (OrbitPull.strict_iff (O y₀).node sch).mp pr
  obtain ⟨i,π,v,eq⟩ := A.covers D mem p (h.onto ep)
  exact ⟨i,π,v,OrbitPull.lift ep (A.onto i π v)
    (fun g hg p => (eq g hg).mpr (h.kill hg p)),(link z e D _ att i π v eq).mpr x⟩

theorem detect (sch : Projective.Schreier) (catalogue : Catalogue O)
    (link : Linked A R O X) (lt : j < (O y₀).level) (p : Detects A S R V) :
    (O y₀).θ (evalWord G S V) = (O y₀).P.one ↔ ¬Found O y₀ j X :=
  (p _ _ _ (O y₀).node.point).trans (not_congr (identifies sch catalogue link lt))

end

end SWP.RecordRead
