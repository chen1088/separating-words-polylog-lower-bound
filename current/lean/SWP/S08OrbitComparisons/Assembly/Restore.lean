import SWP.S08OrbitComparisons.Assembly.RestoreCost

/-! # Construct one common reference for an arbitrary finite list of requests -/

namespace SWP.Restore
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Schedule (Step Model)
open SWP.Earlier (Orbit)

section
open SWP.WordMerge (copies)
open SWP.AltInvert (Dictionary expand)
open SWP.ExtraCalls (Keys Balanced)
open SWP.LastTree (Family Solution)
open SWP.TwoLeaves (Rest)
open SWP.ControlGate (Place Values)
open SWP.Prepare (blank combine)
variable {a b c d e h i j l m n p q r s t v w B K L M N Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {x z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {gen : Fin 2 → Fin n}
  {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q} {A : Fin q → Prop}
  {R : Dictionary 2 b} {V W Y Z U : PositiveWord b} {F : Values O} {I I' : List Bool}
variable {place : Place O T} {bit : Fin r → Bool} {req : Fin N → Values O}
variable {Y₀ : Fin a → Fin m}
open SWP.SimultaneousLinear (ClassWidth)
open SWP.ControlGate (Slot Stock Record Board context)
open SWP.CosetReader (Wire)

def firstRequests (O : Fin r → Orbit G steps) (req : Fin N → Values O) (l : Nat) (i : Fin N) :=
  if i.val < l then req i else blank O

theorem collect (start : Can S R J A V M (fun _ : Fin N => blank O))
    (all : ∀ j, Adds S R J A V L (req j)) : Can S R J A V (M+N*L) req := by
  have run (l) (le : l ≤ N) : Can S R J A V (M+l*L) (firstRequests O req l) := by
    induction l with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero]
      exact start.map (fun i _ _ => by rw [firstRequests,ite_eq_right (Nat.not_lt_zero i.val)])
    | succ l ih =>
      let j : Fin N := ⟨l,le⟩
      have p := all j j (ih (Nat.le_trans (Nat.le_succ _) le))
      rw [Nat.succ_mul,← Nat.add_assoc]
      apply p.map
      intro i x _
      unfold add firstRequests
      by_cases e : i = j
      · subst i
        rw [ite_eq_left rfl,ite_eq_right (Nat.lt_irrefl l),ite_eq_left (Nat.lt_succ_self l),
          combine,blank,(O x).A.one_mul]
      rw [ite_eq_right e]
      by_cases b : i.val < l
      · rw [ite_eq_left b,ite_eq_left (Nat.lt_succ_of_lt b)]
      have n : ¬ i.val < l+1 := fun t => e (Fin.ext
        (Nat.le_antisymm (Nat.le_of_lt_succ t) (Nat.le_of_not_lt b)))
      rw [ite_eq_right b,ite_eq_right n]
  exact (run N (Nat.le_refl _)).map (fun i _ _ => by rw [firstRequests,ite_eq_left i.isLt])

/-! ## From the offered subgroup addresses in the reduced request list -/

/-- Existence of the requested probe addresses. The same point and model
are used at every entry in an offered subgroup. No control or slot word
is supplied in these data. -/
def Addresses (Γ : Board O q Q) (K c : Nat) (p : Place O T) (Y : Fin a → Fin m)
    (D : Fin r → Fin t → Bool) :=
  ∃ interval : Nat → Nat, interval (K^2) ≤ K^c ∧
    ∃ U : Fin a → Fin m → Prop, ∃ dec : ∀ i, DecidablePred (U i),
      @ClassicalData.ProbeData a m T Y U dec (K^c) interval ∧
      (∀ i, Slot Γ p (U i) (fun _ => true)) ∧
      ∀ j i, Slot Γ p (U i) (fun x => D x j)

theorem Addresses.stock {Γ : Board O q Q} {D : Fin r → Fin t → Bool}
    (p : Addresses Γ K c place Y₀ D)
    (price : Γ.span = K^c) (pos : 0 < K) (small : ∀ x, (O x).node.b ≤ K^2) :
    ModelProbes.Ready T K c Y₀ ∧ Stock Γ place Y₀ D := by
  obtain ⟨interval,h,U,dec,data,full,bits⟩ := p
  exact ⟨⟨interval,h,U,dec,data⟩,
    ControlGate.supply data pos small (Nat.le_trans h (Nat.le_of_eq price.symm)) full bits⟩

def Request (Γ : Board O q Q) (K c s : Nat) (F : Values O) :=
  (∀ x, F x = (O x).A.one) ∨
    ∃ m a t B, ∃ T : FinGroup m, ∃ Y : Fin a → Fin m,
      ∃ p : Place O T, ∃ D : Fin r → Fin t → Bool, ∃ bit : Fin r → Bool, ∃ z : Fin m,
        SimpleQuotients.NonabelianSimple T ∧ Addresses Γ K c p Y D ∧ B ≤ K^s ∧ Record Γ.Z D B ∧
        Wire D 0 (fun x => bit x = true) ∧ ∀ x, letter p z bit x = F x

theorem Request.always {Γ : Board O q Q} {D : Fin r → Fin t → Bool}
    (simple : SimpleQuotients.NonabelianSimple T) (p : Addresses Γ K c place Y₀ D)
    (l : B ≤ K^s) (a : Record Γ.Z D B) (z : Fin m) :
    Request Γ K c s (place.constant z) :=
  .inr ⟨_,_,_,_,T,Y₀,place,D,fun _ => true,z,simple,p,l,a,Wire.constant _ _ (true = true),
    fun _ => rfl⟩

theorem Request.onBit {Γ : Board O q Q} {D : Fin r → Fin t → Bool}
    (simple : SimpleQuotients.NonabelianSimple T) (p : Addresses Γ K c place Y₀ D)
    (l : B ≤ K^s) (a : Record Γ.Z D B) (z : Fin m) (j : Fin t) :
    Request Γ K c s (letter place z (fun x => D x j)) :=
  .inr ⟨_,_,_,_,T,Y₀,place,D,fun x => D x j,z,simple,p,l,a,Wire.bit D j,fun _ => rfl⟩

def copiesNeeded (K c v s : Nat) := Operands.count K (K^c) c v 0 s

theorem Scheme.one {red : Fin Q → Values O}
    (p : Scheme K gen lab J A I I') (sch : Projective.Schreier)
    (big : 2 ≤ K) (keys : q ≤ K^s) (inputs : ModelProbes.SimpleInputs) (cls : ClassWidth v)
    (sol : Solution S R J (Rest J A) red V) (id : Prepare.Identity J (Rest J A) red)
    (r : Request (context S J (Rest J A) red V (K^c)) K c s F) :
    Adds S R J A (copies V (copiesNeeded K c v s)) (perRequest K c (width I)) F := by
  rcases r with blank | ⟨m,a,t,B,T,Y,place,D,bit,z,simple,addr,l,rec₀,w,e⟩
  · exact inactive blank
  have pos : 0 < K := Nat.lt_of_lt_of_le (by decide) big
  obtain ⟨ready,stock⟩ := addr.stock rfl pos (fun x => OrbitPoint.count p.joint (p.cat.valid x))
  exact Adds.map (p.letters sch big l keys (d:=0) (Nat.zero_le _) simple ready
    (inputs simple).2.2 cls sol id stock rec₀ w z) e

end

section
open SWP.WordMerge (copies)
open SWP.AltInvert (Dictionary expand)
open SWP.ExtraCalls (Keys Balanced)
open SWP.LastTree (Family Solution)
open SWP.TwoLeaves (Rest)
open SWP.ControlGate (Place Values)
open SWP.Prepare (blank combine)
variable {a b c d e h i j l m n p q r s t v w B K L M N Q : Nat} {G : FinGroup n} {T : FinGroup m}
  {x z : Fin n} {steps : List Step} {O : Fin r → Orbit G steps} {gen : Fin 2 → Fin n}
  {S : Fin b → Fin n} {lab : Nat → Model → Nat} {J : Keys O q} {A : Fin q → Prop}
  {R : Dictionary 2 b} {V W Y Z U : PositiveWord b} {F : Values O} {I I' : List Bool}
variable {place : Place O T} {bit : Fin r → Bool} {req : Fin N → Values O}
variable {Y₀ : Fin a → Fin m}
open SWP.SimultaneousLinear (ClassWidth)
open SWP.ControlGate (Slot Stock Record Board context)
open SWP.CosetReader (Wire)

/-! ## One uniform polynomial for masks, sweep, requests and operand preparation -/

def widthPower := 2+(2+(2+7))+1

def requestPower (c : Nat) :=
  c+(bound c+(bound c+(bound c+widthPower)+1))

def factorPower (c v s : Nat) :=
  widthPower+(s+requestPower c)+1+(Operands.power c v 0 (Operands.extent s c)+c+1)

theorem width_bound (masks : AuxSums.Masks K (true::I) (false::I')) (big : 2 ≤ K) :
    Gate.Bound K widthPower (width I) := by
  have four : Gate.Bound K 2 4 := Gate.Bound.num big (by decide)
  have three : Gate.Bound K 2 3 := Gate.Bound.num big (by decide)
  have seven : Gate.Bound K 7 (K^7) := ⟨Nat.le_refl _⟩
  exact ⟨Nat.le_trans (span_bound masks) (four.plus (three.prod (four.prod seven)) big).le⟩

theorem request_bound (masks : AuxSums.Masks K (true::I) (false::I')) (big : 2 ≤ K) (c) :
    Gate.Bound K (requestPower c) (perRequest K c (width I)) := by
  have t : Gate.Bound K (bound c) (cap K c) := ⟨Nat.le_refl _⟩
  have d : Gate.Bound K c (K^c) := ⟨Nat.le_refl _⟩
  exact d.prod (t.prod (t.plus (t.prod (width_bound masks big)) big))

theorem polynomial (masks : AuxSums.Masks K (true::I) (false::I')) (big : 2 ≤ K)
    (size : N ≤ K^s) (c v) :
    (width I+N*perRequest K c (width I))*copiesNeeded K c v s ≤ K^factorPower c v s := by
  have n : Gate.Bound K s N := ⟨size⟩
  have p : Gate.Bound K (Operands.power c v 0 (Operands.extent s c)+c+1)
      (copiesNeeded K c v s) := ⟨(Operands.payment big (Nat.le_refl (K^c)) c v 0 s).2⟩
  exact (((width_bound masks big).plus (n.prod (request_bound masks big c)) big).prod p).le

theorem scheme (big : 2 ≤ K) (joint : Reduce.Separating G gen K)
    (cat : Catalogue.Ready lab O) (fam : Family J A) : ∃ I I', Scheme K gen lab J A I I' := by
  obtain ⟨_,_,w⟩ := AuxSums.masks big
  obtain ⟨I,I',rfl,rfl⟩ := w.first
  exact ⟨I,I',w,joint,cat,fam⟩

/-! ## Restore all removed tests with one positive reference of polynomial cost -/

/-- The cost is a single number of copies of the reduced reference, even
at the level of symbol multiplicities. In particular the same estimate
applies before and after expanding the alphabet. -/
theorem restore_balanced {red : Fin Q → Values O}
    (big : 2 ≤ K) (keys : q ≤ K^s) (size : N ≤ K^s)
    (sch : Projective.Schreier) (inputs : ModelProbes.SimpleInputs) (cls : ClassWidth v)
    (joint : Reduce.Separating G gen K) (cat : Catalogue.Ready lab O) (fam : Family J A)
    (sol : Solution S R J (Rest J A) red V) (id : Prepare.Identity J (Rest J A) red)
    (requests : ∀ j, Request (context S J (Rest J A) red V (K^c)) K c s (req j)) :
    ∃ i W, i ≤ K^factorPower c v s ∧ ExtraCalls.Balanced W (copies V i) ∧
      Solution S R J A req W := by
  obtain ⟨I,I',p⟩ := scheme big joint cat fam
  have letters := fun j => p.one sch big keys inputs cls sol id (requests j)
  obtain ⟨_,_,dummy⟩ := p.initial sch sol id (K^c) (K^Operands.power c v 0 (Operands.extent s c))
  have base : Can S R J A (copies V (copiesNeeded K c v s)) (width I)
      (fun _ : Fin N => blank O) := ⟨_,_,Nat.le_refl _,start dummy N⟩
  obtain ⟨t,W,le,b⟩ := collect base letters
  refine ⟨copiesNeeded K c v s*t,W,?_,?_,b.answer⟩
  · rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _ le) (polynomial p.masks big size c v)
  rw [← copies_mul]
  exact b.balance

theorem lengths (h : ExtraCalls.Balanced W (copies V i)) (l : i ≤ L) (R : Dictionary 2 b) :
    W.length ≤ L*V.length ∧ (expand R W).length ≤ L*(expand R V).length := by
  rw [h.length,h.width,WordMerge.copies_length,Prepare.expanded_copies]
  exact ⟨Nat.mul_le_mul_right _ l,Nat.mul_le_mul_right _ l⟩

theorem restore {red : Fin Q → Values O}
    (big : 2 ≤ K) (keys : q ≤ K^s) (size : N ≤ K^s)
    (sch : Projective.Schreier) (inputs : ModelProbes.SimpleInputs) (cls : ClassWidth v)
    (joint : Reduce.Separating G gen K) (cat : Catalogue.Ready lab O) (fam : Family J A)
    (sol : Solution S R J (Rest J A) red V) (id : Prepare.Identity J (Rest J A) red)
    (requests : ∀ j, Request (context S J (Rest J A) red V (K^c)) K c s (req j)) :
    ∃ W, W.length ≤ K^factorPower c v s * V.length ∧
      (expand R W).length ≤ K^factorPower c v s * (expand R V).length ∧
      Solution S R J A req W := by
  obtain ⟨_,W,le,h,w⟩ := restore_balanced big keys size sch inputs cls joint cat fam sol id requests
  obtain ⟨l,e⟩ := lengths h le R
  exact ⟨W,l,e,w⟩

end

end SWP.Restore
