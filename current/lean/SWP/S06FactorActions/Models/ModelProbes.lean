import SWP.S06FactorActions.Dictionaries.LocalActions
import SWP.S06FactorActions.Models.ModelProbesMatch

/-! # All alternating probe data with a common bound -/

namespace SWP.ModelProbes
open SWP.PositiveWalk SWP.Counting
open SWP.ClassicalData (ProbeData Admits)
open SWP.ReadingInterval (cost)
open SWP.SimpleQuotients (NonabelianSimple)
variable {n m a b d e h t k q s u p l r v c w : Nat} {T : FinGroup m} {G : FinGroup n}
  {F : FinGroup a} {Y : Fin a → Fin m} {R : Fin s → Int → Fin a → Fin m}
  {E : Fin s → Fin n → Fin m} {B : Int → Fin a → Fin n} {D : Fin m → Prop} {S : Fin a → Fin m}
  {x : Fin n} {i j : Int}

section
open SWP.Pure (Alternating)
open SWP.Support (Action)
variable {A : Action T d} {z : Fin m} {f : Fin d → Fin d}
set_option exponentiation.threshold 15000

def altCost : Nat := 396*37

theorem raise (big : 2 ≤ d) (low : u ≤ v) (h : w ≤ d^u) : w ≤ d^v :=
  Nat.le_trans h (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) big) low)

theorem to_cost (big : 2 ≤ d) (low : u ≤ altCost) (h : w ≤ d^u) : w ≤ d^altCost :=
  raise big low h

theorem alt_words (simple : NonabelianSimple T) (two : 2 ≤ d)
    (data : Mixed.Data T S (d^395)) : ClassicalPowers.Uniform T (d^altCost) := by
  obtain ⟨z,len,read⟩ := data.reads
  have src : Integer.Source T S z := ⟨simple,data.distinct,data.normal,read⟩
  have l : a+z.length ≤ d^396 := Integer.sum_le two data.count len
  have p := Nat.pow_le_pow_left l 37
  rw [← Nat.pow_mul] at p
  exact ClassicalPowers.uniform (fun i => (Integer.polynomial src i).mono p)

theorem alt_sample (big : 10 ≤ d) (alt : Alternating A) (list : Cycles.Listing A S) :
    ∃ j, 0 < j ∧ j ≤ d^altCost ∧ ClassicalSampling.Hits T S j (d^altCost) := by
  have two := Nat.le_trans (by decide : 2 ≤ 10) big
  obtain ⟨i,le,_,p⟩ := AltSample.sampling big alt list
  obtain ⟨z,e⟩ := list.unit
  have one := (p z).2
  rw [e] at one
  have hits : ClassicalSampling.Hits T S (PowerHit.exponent i) (60*d^4) :=
    ⟨one,fun i => (p i).2⟩
  have sixty : 60 ≤ d^2 := Nat.le_trans (by decide : 60 ≤ 10^2) (Nat.pow_le_pow_left big _)
  have bound := Integer.product_le sixty (Nat.le_refl (d^4))
  have b := to_cost two (by decide : 1 ≤ altCost) (Nat.le_of_eq (Nat.pow_one d).symm)
  exact ⟨_,Nat.succ_pos _,Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 3) le) b,
    ClassicalData.hits_mono hits (to_cost two (by decide : 2+4 ≤ altCost) bound)⟩

theorem alternating (big : 10 ≤ d) (alt : Alternating A) (simple : NonabelianSimple T) :
    Admits T (d^altCost) (altSpan d) := by
  have nine := Nat.le_trans (by decide : 9 ≤ 10) big
  have two := Nat.le_trans (by decide : 2 ≤ 10) big
  obtain ⟨a,S,list,data⟩ := Clique.alternating_data big alt
  obtain ⟨U,h⟩ := alt_offers nine alt simple list
  have reader := to_cost two (by decide : 395 ≤ altCost) (Nat.le_refl (d^395))
  have sub := to_cost two (by decide : 395+5 ≤ altCost)
    (Integer.product_le data.count (Nat.le_refl (d^5)))
  have inv := to_cost two (by decide : 395+395 ≤ altCost)
    (Integer.product_le data.count data.count)
  exact ⟨a,S,subgroups A U,fun _ => inferInstance,
    invariant nine alt list,⟨_,reader,data⟩,alt_words simple two data,
    h.mono sub (fun _ => Nat.le_refl _),alt_sample big alt list,(alt_involution nine alt list).mono inv⟩

end

section
open SWP.Integer (sum_le product_le)
open SWP.Clique (exponent_bound)
set_option exponentiation.threshold 15000

/-! ## Bounding movement on orbits of at most k squared points -/

theorem scale (_big : 2 ≤ k) (le : d ≤ k) : d ≤ k^1 := by
  rw [Nat.pow_one]
  exact le

theorem fixed (big : 2 ≤ k) (le : d ≤ 2^u) : d ≤ k^u :=
  Nat.le_trans le (Nat.pow_le_pow_left big u)

theorem alt_height (big : 2 ≤ k) (le : d ≤ k) : height (k^2) d ≤ k^68 := by
  have D := scale big le
  have b : d+1 ≤ k^2 := sum_le big D (Nat.le_refl (k^0))
  have row : Clique.rows d ≤ k^12 := product_le b (exponent_bound (q:=5) b)
  have z : k^2+1 ≤ k^3 := sum_le big (Nat.le_refl _) (Nat.le_refl (k^0))
  have s : slots (k^2) d ≤ k^66 := product_le (product_le z z) (exponent_bound (q:=5) row)
  exact product_le (product_le D D) s

theorem alt_diameter (big : 2 ≤ k) (le : d ≤ k) :
    Clique.diameter d (height (k^2) d) (Clique.reach d) ≤ k^223 := by
  have D := scale big le
  have two := fixed big (by decide : 2 ≤ 2^1)
  have four := fixed big (by decide : 12 ≤ 2^4)
  have h := alt_height big le
  have cy : 2*d^3+8 ≤ k^5 := sum_le big (product_le two (exponent_bound (q:=3) D))
    (fixed big (by decide : 8 ≤ 2^3))
  have r : Clique.reach d ≤ k^7 := product_le D (product_le cy two)
  have a : 1+10*(height (k^2) d)^2 ≤ k^141 := sum_le big (Nat.le_refl (k^0))
    (product_le (fixed big (by decide : 10 ≤ 2^4)) (exponent_bound (q:=2) h))
  have b : 2*Clique.reach d+1 ≤ k^9 := sum_le big (product_le two r) (Nat.le_refl (k^0))
  exact product_le h (product_le (product_le four D) (product_le a b))

theorem alt_length (big : 2 ≤ k) (le : d ≤ k) : altSpan d (k^2) ≤ k^364 := by
  have f := fixed big (by decide : 4 ≤ 2^2)
  have a := sum_le big (alt_diameter big le) (Nat.le_refl (k^0))
  have b := sum_le big (Nat.le_refl (k^0)) (alt_height big le)
  exact product_le (product_le f a) (exponent_bound (q:=2) b)

/-! ## Uniform cost and movement with constants fixed before the group -/

def countExponent (u : Nat) := 2+2+(u*2+u*2)

def finiteExponent (u : Nat) :=
  2 + (max (7+u+countExponent u*3+u) 0 + 1) + (max 0 (u+countExponent u) + 1)*2

theorem finite_length (big : 2 ≤ k) (le : m ≤ k^u) : span m (k^2) ≤ k^(finiteExponent u) := by
  have l := Nat.le_refl (k^2)
  have p := exponent_bound (q:=2) le
  have a : count m (k^2) ≤ k^(countExponent u) := product_le (product_le l l) (product_le p p)
  have b := product_le le a
  have v := product_le (product_le (product_le (fixed big (by decide : 90 ≤ 2^7)) le)
    (exponent_bound (q:=3) a)) le
  exact product_le (product_le (fixed big (by decide : 4 ≤ 2^2))
    (sum_le big v (Nat.le_refl (k^0))))
    (exponent_bound (q:=2) (sum_le big (Nat.le_refl (k^0)) b))

/-- One list, with the same bound on its sizes and on the interval
length required at every orbit size up to k squared. -/
def Within (T : FinGroup m) (k c : Nat) :=
  ∃ interval : Nat → Nat, Admits T (k^c) interval ∧ interval (k^2) ≤ k^c

theorem Within.mono (h : Within T k c) (big : 2 ≤ k) (le : c ≤ w) : Within T k w := by
  obtain ⟨i,a,b⟩ := h
  exact ⟨i,a.mono (raise big le (Nat.le_refl _)) (fun _ => Nat.le_refl _),raise big le b⟩

theorem within {f : Nat → Nat} (a : Admits T b f) (big : 2 ≤ k) (u : b ≤ k^r) (v : f (k^2) ≤ k^s) :
    Within T k (r+s) := by
  exact ⟨f,a.mono (raise big (Nat.le_add_right r s) u) (fun _ => Nat.le_refl _),
    raise big (Nat.le_add_left s r) v⟩

theorem uniform_small (big : 2 ≤ k) (le : m ≤ k^u) (simple : NonabelianSimple T)
    (two : Readout.Two T) (even : 2 ∣ m) (ore : Mixed.Ore T) :
    Within T k (u*10+finiteExponent u) :=
  within (small simple two even ore) big (exponent_bound le) (finite_length big le)

theorem uniform_alt {A : Support.Action T d} (big : 2 ≤ k) (le : d ≤ k)
    (size : 10 ≤ d) (alt : Pure.Alternating A) (simple : NonabelianSimple T) :
    Within T k (altCost+364) :=
  within (alternating size alt simple) big (Nat.pow_le_pow_left le _) (alt_length big le)

def classicalExponent (w u v : Nat) :=
  w * ClassicalData.exponent u v + (2+w)*ReadingInterval.exponent u v

theorem uniform_classical (big : 2 ≤ k) (bound : q^r ≤ k^w)
    (p : Admits T (q^(ClassicalData.exponent u v*r)) (ClassicalData.span q r u v)) :
    Within T k (classicalExponent w u v) := by
  have cost := exponent_bound (q:=ClassicalData.exponent u v) bound
  rw [← Nat.pow_mul,Nat.mul_comm r] at cost
  exact within p big cost (exponent_bound (q:=ReadingInterval.exponent u v)
    (product_le (Nat.le_refl (k^2)) bound))

end

section
open SWP.Pairing (Vec Mat Ambient Kind)
open SWP.ClassicalSampling (Supported Complement)
open SWP.ClassicalData (Supply Presentation Inclusion Atom Characteristic)
open SWP.Restriction (Irreducible HasEigen)

/-! ## The high-rank representation input and the rank to degree comparison -/

/-- The representation data required of a classical model of absolute
rank r over a field of size q. No probe construction is part of this input. -/
inductive Large (T : FinGroup m) (r q u v : Nat) : Prop where
  | setup {d e h l n p t : Nat} {G : FinGroup n} {H : FinGroup d} {π : Fin n → Fin d}
      {ρ : Fin n → Fin m} {s : Fin n} {R E : Type} [Field R] [Field E]
      {F : FinGroup l} {A : Pairing.Ambient F R 64 e} {L : Fin l → Prop} {τ : Fin l → Fin m}
      {Δ : Mat R 64 → R} {σ : R → R} {kind : Kind} {form : Vec R e → Vec R e → R}
      {φ : R → E} {label : R → Fin q} {Z : Fin l → Mat R (128+e)}
      {ι : Fin l → Fin n} {X : Fin n → Mat R (128+e)}
      {A₀ D₀ : Fin 128 → Vec R (128+e)} {J : Candidates.Tests R (128+e)}
      {B : Fin t → BlockReader.Block R (128+e)} {order : List (Fin t)}
      [DecidableEq R] [DecidableEq E]
      (P : Supply A L T τ Δ σ kind form Z φ label u v) (M : Presentation G H π T ρ X J q)
      (I : Inclusion F L τ G H π ρ ι) (basis : BlockReader.Basis G X B order)
      (onto : ∀ i, ∃ z, label z = i)
      (abs : Irreducible (ClassicalReader.extend φ X) (fun g => π g = H.one))
      (split : ∀ A : Mat E (128+e), HasEigen A)
      (C : Complement G X A₀ D₀ s q h)
      (support : ∀ g, Atom A g → Supported X A₀ D₀ (ι g))
      (ch : Characteristic R p) (pp : 2 ≤ p) (pq : p ∣ q) (le : p ≤ q)
      (rank : 128+e ≤ r*3) : Large T r q u v

theorem Large.within (x : Large T r q u v) (big : 2 ≤ k) (field : 2 ≤ q)
    (bound : q^r ≤ k^w) (ore : Mixed.Ore T) :
    Within T k (classicalExponent (w*3) u v) := by
  cases x with
  | setup P M I basis onto abs split C support ch pp pq le rank =>
    have p := ClassicalData.classical_bounds P M I basis onto abs split ore C support ch pp pq le
    have c := Nat.pow_le_pow_left bound 3
    rw [← Nat.pow_mul,← Nat.pow_mul] at c
    exact uniform_classical big
      (Nat.le_trans (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) field) rank) c) p

end

section
open SWP.Degree (Family DegreeInput OrderInput)
open SWP.ModelBounds (ListInput)
open SWP.OrbitBudget (Fee)
variable {Ξ : Family} {K C M E₀ cut : Nat} {o : Fee}

/-! ## Finiteness, bounded Lie rank and large representations -/

def Natural (t : Schedule.Model) (d : Nat) :=
  ∃ A : Support.Action t.group d, Pure.Alternating A

def rankCost (E₀ K C cut : Nat) := DyadicCalendar.ceilLog (E₀ + period 9) + K*(C*cut)

theorem bounded_rank (degree : DegreeInput Ξ K) (size : OrderInput Ξ C)
    (lie : Ξ o.model.group r q) (bound : r ≤ cut) (le : o.degree ≤ k) :
    o.model.size ≤ k^(K*(C*cut)) := by
  have h := degree.2 lie _ (ModelBounds.faithful o)
  have cost := size lie
  rw [Nat.pow_two,← Nat.mul_assoc,Nat.mul_comm (C*r) r,Nat.pow_mul] at cost
  have p := Nat.le_trans cost (Nat.pow_le_pow_left (Nat.le_trans h (Nat.pow_le_pow_left le K)) (C*r))
  rw [← Nat.pow_mul] at p
  have big := Nat.le_trans o.minimum.1.1 le
  exact raise big (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)) p

/-- The matrix field may be quadratic over the field parameter in the list. -/
def Classified (Ξ : Family) (M E₀ K C cut u v : Nat) :=
  ListInput Ξ Natural M E₀ ∧ DegreeInput Ξ K ∧ OrderInput Ξ C ∧
    ∀ {n r q} {T : FinGroup n}, NonabelianSimple T → Ξ T r q → cut < r →
      ∃ Q, 2 ≤ Q ∧ Q ≤ q^2 ∧ Large T r Q u v

theorem cases (classify : Classified Ξ M E₀ K C cut u v) (le : o.degree ≤ k) :
    o.model.size ≤ k^(rankCost E₀ K C cut) ∨
    (∃ d, 10 ≤ d ∧ d ≤ k ∧ Natural o.model d) ∨
    (∃ r q, 2 ≤ q ∧ q^r ≤ k^(K*2) ∧ Large o.model.group r q u v) := by
  obtain ⟨⟨P,total,_,choice⟩,degree,size,large⟩ := classify
  obtain ⟨z,h⟩ := total o.model
  have big := Nat.le_trans o.minimum.1.1 le
  have few (e : o.model.size ≤ E₀ + period 9) : o.model.size ≤ k^(rankCost E₀ K C cut) :=
    raise big (Nat.le_add_right _ _) (Nat.le_trans e (fixed big (DyadicCalendar.ceilLog_spec _).1))
  rcases choice _ _ h with ⟨_,_,e⟩|⟨p,_,act,eq⟩|⟨_,_,lie⟩
  · exact .inl (few (Nat.le_trans e (Nat.le_add_right _ _)))
  · rcases Nat.lt_or_ge z.2.1 10 with low|hi
    · left
      apply few
      rw [eq]
      exact Nat.le_trans (Label.order_le_factorial _) (Nat.le_trans
        (ModelBounds.factorial_mono (show z.2.1 ≤ 9 from Nat.le_of_lt_succ low)) (Nat.le_add_left _ _))
    exact .inr (.inl ⟨_,hi,Nat.le_trans (ModelBounds.alt_degree p eq) le,act⟩)
  rcases Nat.lt_or_ge cut z.2.1 with hi|low
  · obtain ⟨Q,two,fit,pres⟩ := large o.model.simple lie hi
    have bound := Nat.le_trans (degree.2 lie _ (ModelBounds.faithful o))
      (Nat.pow_le_pow_left le K)
    refine .inr (.inr ⟨_,Q,two,?_,pres⟩)
    apply Nat.le_trans (Nat.pow_le_pow_left fit _)
    rw [← Nat.pow_mul,Nat.mul_comm 2,Nat.pow_mul,
      Nat.pow_mul]
    exact Nat.pow_le_pow_left bound 2
  exact .inl (raise big (Nat.le_add_left _ _) (bounded_rank degree size lie low le))

end

section
open SWP.Degree (Family DegreeInput OrderInput)
open SWP.ModelBounds (ListInput)
open SWP.OrbitBudget (Fee)
variable {Ξ : Family} {K C M E₀ cut : Nat} {o : Fee}
set_option exponentiation.threshold 15050

/-! ## One exponent for the three model cases -/

def exponent (E₀ K C cut u v : Nat) :=
  let h := rankCost E₀ K C cut
  (h*10+finiteExponent h) + (altCost+364) + classicalExponent (K*2*3) u v

theorem model (classify : Classified Ξ M E₀ K C cut u v) (le : o.degree ≤ k)
    (two : Readout.Two o.model.group) (even : 2 ∣ o.model.size) (ore : Mixed.Ore o.model.group) :
    Within o.model.group k (exponent E₀ K C cut u v) := by
  have big := Nat.le_trans o.minimum.1.1 le
  rcases cases classify le with smallSize|⟨d,d₀,d₁,A,alt⟩|⟨r,q,q₀,bound,large⟩
  · exact (uniform_small big smallSize o.model.simple two even ore).mono big
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · exact (uniform_alt big d₁ d₀ alt o.model.simple).mono big
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  exact (large.within big q₀ bound ore).mono big (Nat.le_add_left _ _)

theorem from_degree (classify : Classified Ξ M E₀ K C cut u v)
    (simple : NonabelianSimple T) (deg : Section.Degree T d) (le : d ≤ k)
    (two : Readout.Two T) (even : 2 ∣ m) (ore : Mixed.Ore T) :
    Within T k (exponent E₀ K C cut u v) := by
  obtain ⟨μ,h,_⟩ := Degree.least_faithful simple.2 (Coord.nonidentity simple)
  let o : Fee := ⟨⟨m,T,simple⟩,μ,h.minimum⟩
  exact model (o:=o) classify (Nat.le_trans (h.minimum.2 d deg) le) two even ore

end

section
open SWP.Degree (Family DegreeInput OrderInput)
open SWP.ModelBounds (ListInput)
open SWP.OrbitBudget (Fee)
variable {Ξ : Family} {K C M E₀ cut : Nat} {o : Fee}

/-! ## Uniform probe lists and the signed movement equation -/

/-- Two generation, even order, and Ore's theorem on the relevant groups. -/
def SimpleInputs := ∀ {n} {T : FinGroup n}, NonabelianSimple T →
  Readout.Two T ∧ 2 ∣ n ∧ Mixed.Ore T

def Ready (T : FinGroup m) (k c : Nat) (Y : Fin a → Fin m) :=
  ∃ interval : Nat → Nat, interval (k^2) ≤ k^c ∧ ∃ D : Fin a → Fin m → Prop,
    ∃ dec : ∀ i, DecidablePred (D i), @ProbeData a m T Y D dec (k^c) interval

theorem Within.ready (p : Within T k c) : ∃ a, ∃ Y : Fin a → Fin m, Ready T k c Y := by
  obtain ⟨i,⟨a,Y,D,dec,h⟩,le⟩ := p
  exact ⟨a,Y,i,le,D,dec,h⟩

theorem lists (classify : Classified Ξ M E₀ K C cut u v) (inputs : SimpleInputs)
    (simple : NonabelianSimple T) (deg : ∃ d, Section.Degree T d ∧ d ≤ k) :
    ∃ a, ∃ Y : Fin a → Fin m, Ready T k (exponent E₀ K C cut u v) Y := by
  obtain ⟨d,h,le⟩ := deg
  obtain ⟨two,even,ore⟩ := inputs simple
  exact (from_degree classify simple h le two even ore).ready

end

section
open SWP.Degree (Family DegreeInput OrderInput)
open SWP.ModelBounds (ListInput)
open SWP.OrbitBudget (Fee)
variable {Ξ : Family} {K C M E₀ cut : Nat} {o : Fee}
open SWP.LocalActions (Dense)
open SWP.DyadicCalendar (ceilLog)

/-! ## Discharging the separate density premise in the local action dictionary -/

theorem Ready.dense (p : Ready T k c Y) :
    ∃ j, 0 < j ∧ j ≤ k^c ∧ Dense T Y j (k^c) := by
  obtain ⟨i,l,D,dec,h⟩ := p
  exact h.sample

end

section
open SWP.Degree (Family DegreeInput OrderInput)
open SWP.ModelBounds (ListInput)
open SWP.OrbitBudget (Fee)
variable {Ξ : Family} {K C M E₀ cut : Nat} {o : Fee}

/-! ## Probe data in both families -/

/-- Lemma 6.20 with explicit classification, degree, order and
representation inputs. All constants precede the model and the scale.
The movement equation is given by `signed`. Theorem `actions` applies
these lists to the simultaneous dictionary of 6.23. -/
theorem models (classify : Classified Ξ M E₀ K C cut u v) (inputs : SimpleInputs) :
    ∃ c, ∀ k m (T : FinGroup m), NonabelianSimple T →
      (∃ d, Section.Degree T d ∧ d ≤ k) →
        ∃ a, ∃ Y : Fin a → Fin m, Ready T k c Y :=
  ⟨exponent E₀ K C cut u v,fun _ _ _ simple deg => lists classify inputs simple deg⟩

end

end SWP.ModelProbes
