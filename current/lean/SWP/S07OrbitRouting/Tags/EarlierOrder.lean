import SWP.S06FactorActions.Dictionaries.Successive

/-! # Exact order attributes and finite least common multiples -/

namespace SWP.Earlier
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step term Model)
open SWP.OrbitPull (Node Attached Strict Eligible)
open SWP.OrbitTests (Radical)
open SWP.OrbitBudget (Fee)
open SWP.AltInvert (Dictionary)
open SWP.AltLoops (reading)
open SWP.Successive (Level Row error OddPart Covered)
open SWP.Affine (gp)
open SWP.WordMerge (Succeeds)
open SWP.DyadicCalendar (ceilLog)
variable {a b d e f h i j k l m n r t u v w L M H : Nat} {G : FinGroup n} {T : FinGroup m}
  {P : FinGroup f} {S : Fin a → Fin n} {W : Dictionary a r} {I J : Dictionary a a}
  {steps : List Step} {rows : List (Row a)}

section
open SWP.Periods (dvd_positive)
open Valuation (vp)

structure Lcm (R : Nat → Prop) (m : Nat) : Prop where
  pos : 0 < m
  multiple : ∀ u, R u → u ∣ m
  least : ∀ k, (∀ u, R u → u ∣ k) → m ∣ k

theorem Lcm.unique {R : Nat → Prop} (x : Lcm R i) (y : Lcm R j) : i = j :=
  Nat.le_antisymm (Nat.le_of_dvd y.pos (x.least _ y.multiple)) (Nat.le_of_dvd x.pos (y.least _ x.multiple))

theorem pair (pi : 0 < i) (pj : 0 < j) :
    ∃ w, 0 < w ∧ i ∣ w ∧ j ∣ w ∧ ∀ z, i ∣ z → j ∣ z → w ∣ z :=
  ⟨i.lcm j, Nat.lcm_pos pi pj, Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _,
    fun _ => Nat.lcm_dvd⟩

def Values {α : Type} (xs : List α) (R : α → Nat → Prop) (u : Nat) :=
  ∃ x ∈ xs, R x u

theorem finite {α : Type} (xs : List α) (R : α → Nat → Prop)
    (each : ∀ x, ∃ m, Lcm (R x) m) : ∃ m, Lcm (Values xs R) m := by
  induction xs with
  | nil =>
    exact ⟨1,Nat.succ_pos _,(fun _ ⟨_,e,_⟩ => nomatch e),fun k _ => Nat.one_dvd k⟩
  | cons x xs ih =>
    obtain ⟨i,p⟩ := each x
    obtain ⟨j,q⟩ := ih
    obtain ⟨m,pos,im,jm,min⟩ := pair p.pos q.pos
    refine ⟨m,pos,?_,?_⟩
    · rintro u ⟨y,mem,h⟩
      cases mem with
      | head => exact Nat.dvd_trans (p.multiple _ h) im
      | tail _ mem => exact Nat.dvd_trans (q.multiple _ ⟨y,mem,h⟩) jm
    intro k cover
    exact min _ (p.least _ (fun _ e => cover _ ⟨x,.head _,e⟩))
      (q.least _ (fun _ ⟨y,mem,e⟩ => cover _ ⟨y,.tail _ mem,e⟩))

def Order (P : FinGroup f) (z : Fin f) (u : Nat) :=
  ∃ e, 0 < e ∧ gp P z e = P.one ∧
    (∀ i, 0 < i → gp P z i = P.one → e ≤ i) ∧ e = 2^(vp 2 e)*u

theorem order (P : FinGroup f) (z : Fin f) : ∃ u, Order P z u := by
  obtain ⟨l,pl,ret⟩ := Minimal.power_return P z
  obtain ⟨e,⟨pe,he⟩,first⟩ := Affine.least (fun i => 0 < i ∧ gp P z i = P.one)
    (i:=l) ⟨pl,ret⟩
  obtain ⟨u,eq,_⟩ := Valuation.vp_exact (show 1 < 2 from by decide) pe
  exact ⟨u,e,pe,he,fun i pi hi => first i ⟨pi,hi⟩,eq⟩

theorem Order.pos {z : Fin f} (p : Order P z u) : 0 < u := by
  obtain ⟨e,pe,_,_,eq⟩ := p
  exact dvd_positive pe ⟨_,eq.trans (Nat.mul_comm _ _)⟩

theorem Order.unique {z : Fin f} (p : Order P z u) (q : Order P z v) : u = v := by
  obtain ⟨e,pe,he,le,eu⟩ := p
  obtain ⟨k,pk,hk,lk,kv⟩ := q
  have eq := Nat.le_antisymm (le _ pk hk) (lk _ pe he)
  subst k
  have pos := Nat.pow_pos (show 0 < 2 from by decide) (n:=vp 2 e)
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq (eu.symm.trans kv)) pos)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq (kv.symm.trans eu)) pos)

theorem Order.oddPart {z : Fin f} (p : Order P z u) (dv : u ∣ H) : OddPart P z H := by
  obtain ⟨e,pe,he,_,eu⟩ := p
  exact ⟨e,pe,he,u,eu,dv⟩

theorem tag {α : Type} (xs : List α) (keep : α → Prop) (label : α → Nat)
    (cases : ∀ x, keep x ∨ ¬keep x) (pos : ∀ x, 0 < label x) :
    ∃ m, Lcm (Values xs (fun x u => keep x ∧ u = label x)) m := by
  apply finite
  intro x
  rcases cases x with yes | no
  · exact ⟨label x,pos x,fun _ ⟨_,eq⟩ => eq.symm ▸ Nat.dvd_refl _,
      fun _ hx => hx _ ⟨yes,rfl⟩⟩
  exact ⟨1,Nat.succ_pos _,fun _ hx => (no hx.1).elim,fun k _ => Nat.one_dvd k⟩

def Attribute (P : FinGroup f) (φ : PositiveWord a → Fin f) (xs : List (PositiveWord a)) :=
  Lcm (Values xs (fun x u => Radical P (φ x) ∧ Order P (φ x) u))

theorem attribute_exists (P : FinGroup f) (φ : PositiveWord a → Fin f)
    (xs : List (PositiveWord a)) (rad : ∀ z, Radical P z ∨ ¬Radical P z) :
    ∃ h, Attribute P φ xs h := by
  apply finite
  intro x
  rcases rad (φ x) with yes | no
  · obtain ⟨u,p⟩ := order P (φ x)
    exact ⟨u,p.pos,fun v q => by rw [q.2.unique p],
      fun _ hx => hx _ ⟨yes,p⟩⟩
  exact ⟨1,Nat.succ_pos _,fun _ hx => (no hx.1).elim,fun k _ => Nat.one_dvd k⟩

end

section

/-! ## Strict simple prerequisites and the radical test -/

set_option genInjectivity false in
structure Orbit (G : FinGroup n) (steps : List Step) where
  level : Nat
  upto : level ≤ steps.length
  m : Nat
  f : Nat
  A : FinGroup m
  ψ : Fin n → Fin m
  P : FinGroup f
  θ : Fin n → Fin f
  node : Node G (term G steps level) A ψ P θ
  degree : Nat
  ell : Nat

def Orbit.good (o : Orbit G steps) (S : Fin a → Fin n) (I : Dictionary a a) :=
  Succeeds o.A (reading o.ψ S) I

def Orbit.image (o : Orbit G steps) (S : Fin a → Fin n) (w : PositiveWord a) :=
  o.θ (evalPositive G S w)

def Orbit.label (o : Orbit G steps) (L : Nat) := if o.degree ≤ L then 1 else o.ell

variable {O : Fin b → Orbit G steps} {x y z : Fin b} {xs : List (PositiveWord a)}
  {D E F : Fin b → Nat}

def Prior (O : Fin b → Orbit G steps) (x y : Fin b) :=
  ∃ N : Model, ∃ p, Strict G steps (O y).level (O y).A (O y).ψ (O x).level N p ∧
    Attached G (term G steps (O x).level) N.group p (O x).A (O x).ψ

def Catalogue (O : Fin b → Orbit G steps) :=
  ∀ j (N : Model) (p : Fin n → Fin N.size), Eligible steps j N →
    Onto G (term G steps j) N.group p →
    ∃ x, (O x).level = j ∧ Attached G (term G steps j) N.group p (O x).A (O x).ψ

theorem strict_lt {N : Model} {p : Fin n → Fin N.size} {ψ : Fin n → Fin m}
    (pr : Strict G steps i T ψ j N p) : j < i := by
  induction pr with
  | first lt _ _ => exact lt
  | prior _ _ lt _ _ ih => exact Nat.lt_trans lt ih

theorem Prior.lt (p : Prior O x y) : (O x).level < (O y).level := by
  obtain ⟨_,_,pr,_⟩ := p
  exact strict_lt pr

theorem Prior.trans (q : Prior O x y) (p : Prior O y z) : Prior O x z := by
  obtain ⟨N,f,older,act⟩ := p
  obtain ⟨M,g,pr,att⟩ := q
  refine ⟨M,g,?_,att⟩
  generalize (O x).level = j at pr ⊢
  clear att
  induction pr with
  | first lt mem lift => exact .prior older act lt mem lift
  | prior _ a lt mem lift ih => exact .prior ih a lt mem lift

theorem Orbit.kills {o : Orbit G steps} (h : o.good S I) (i) :
    o.ψ (error G S I i) = o.A.one := (Successive.project o.node.action S I i).trans (h i)

/-- Every simple coordinate pulled back to the original group occurs
in the catalogue. A successful earlier action therefore makes each
of these coordinate tests pass. -/
theorem radical (sch : Projective.Schreier) (cat : Catalogue O)
    (earlier : ∀ y, Prior O y x → (O y).good S I) (i) :
    Radical (O x).P ((O x).image S (Loops.err I i)) := by
  change Radical (O x).P ((O x).θ (error G S I i))
  apply OrbitTests.radical (O x).node.point (O x).upto (O x).node.ends
  intro j lt l e N mem q ep g hg
  have on := (OrbitPull.maps (O x).node.point steps j).pull ep
  have h : Strict G steps (O x).level (O x).A (O x).ψ j N (fun v => q ((O x).θ v)) :=
    (OrbitPull.strict_iff (O x).node sch).mpr ⟨lt,⟨l,e,mem⟩,q,ep,fun _ _ => rfl⟩
  obtain ⟨y,eq,att⟩ := cat j N _ ⟨l,e,mem⟩ on
  have pr : Prior O y x := by
    unfold Prior
    rw [eq]
    exact ⟨N,_,h,att⟩
  exact att.fixed (Orbit.kills (earlier y pr) i) on g hg

def Induced (O : Fin b → Orbit G steps) (F : Fin b → Nat) (y : Fin b) (u : Nat) :=
  ∃ x, Prior O x y ∧ u = F x

structure Tags (L : Nat) (S : Fin a → Fin n) (O : Fin b → Orbit G steps)
    (xs : List (PositiveWord a)) (D E F : Fin b → Nat) : Prop where
  attr : ∀ x, Attribute (O x).P ((O x).image S) xs (F x)
  first : ∀ y, Lcm (Induced O (fun x => (O x).label L) y) (D y)
  second : ∀ y, Lcm (Induced O F y) (E y)

def Selected (O : Fin b → Orbit G steps) (D E : Fin b → Nat) (M H : Nat) (x : Fin b) :=
  ∃ y, Prior O x y ∧ D y ∣ M ∧ E y ∣ H

theorem Selected.down (p : Selected O D E M H x) (q : Prior O z x) : Selected O D E M H z := by
  obtain ⟨y,h,dm,eh⟩ := p
  exact ⟨y,q.trans h,dm,eh⟩

theorem Tags.pays (t : Tags L S O xs D E F) (p : Selected O D E M H x) :
    (O x).label L ∣ M ∧ F x ∣ H := by
  obtain ⟨y,h,dm,eh⟩ := p
  exact ⟨Nat.dvd_trans ((t.first y).multiple _ ⟨x,h,rfl⟩) dm,
    Nat.dvd_trans ((t.second y).multiple _ ⟨x,h,rfl⟩) eh⟩

theorem Tags.orders (t : Tags L S O xs D E F) (sch : Projective.Schreier) (cat : Catalogue O)
    (p : Selected O D E M H x) (earlier : ∀ y, Prior O y x → (O y).good S I)
    (sample : ∀ i, Loops.err I i ∈ xs) (i) :
    OddPart (O x).P ((O x).θ (error G S I i)) H := by
  obtain ⟨u,hu⟩ := order (O x).P ((O x).image S (Loops.err I i))
  have dv := (t.attr x).multiple u ⟨_,sample i,radical sch cat earlier i,hu⟩
  exact hu.oddPart (Nat.dvd_trans dv (t.pays p).2)

def letters : (a : Nat) → List (Fin a)
  | 0 => []
  | a+1 => Fin.last a :: (letters a).map Fin.castSucc

theorem letters_mem (i : Fin a) : i ∈ letters a := by
  induction a with
  | zero => exact Fin.elim0 i
  | succ a ih =>
    rw [letters]
    rcases Coord.split i with rfl | ⟨j,rfl⟩
    · exact .head _
    exact .tail _ (Sweep.mem_map_of (ih j) _)

theorem letters_length (a : Nat) : (letters a).length = a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [letters,List.length_cons,List.length_map,ih]

theorem induced_tags (F : Fin b → Nat) (pos : ∀ x, 0 < F x)
    (cases : ∀ x y, Prior O x y ∨ ¬Prior O x y) :
    ∃ D : Fin b → Nat, ∀ y, Lcm (Induced O F y) (D y) := by
  apply CosetWords.finite_selection
  intro y
  obtain ⟨m,h⟩ := tag (letters b) (fun x => Prior O x y) F (fun x => cases x y) pos
  refine ⟨m,h.pos,?_,?_⟩
  · exact fun u ⟨x,q⟩ => h.multiple u ⟨x,letters_mem x,q⟩
  exact fun k cover => h.least k (fun u ⟨x,_,q⟩ => cover u ⟨x,q⟩)

theorem make_tags (L : Nat) (S : Fin a → Fin n) (O : Fin b → Orbit G steps)
    (xs : List (PositiveWord a)) (pos : ∀ x, 0 < (O x).ell)
    (cases : ∀ x y, Prior O x y ∨ ¬Prior O x y)
    (rad : ∀ x z, Radical (O x).P z ∨ ¬Radical (O x).P z) :
    ∃ D E F, Tags L S O xs D E F := by
  obtain ⟨F,attr⟩ := CosetWords.finite_selection
    (fun x h => Attribute (O x).P ((O x).image S) xs h)
    (fun x => attribute_exists _ _ _ (rad x))
  obtain ⟨E,second⟩ := induced_tags F (fun x => (attr x).pos) cases
  have lt (x) : 0 < (O x).label L := by
    unfold Orbit.label
    split
    · exact Nat.succ_pos _
    exact pos _
  obtain ⟨D,first⟩ := induced_tags _ lt cases
  exact ⟨D,E,F,attr,first,second⟩

end

section
variable {O : Fin b → Orbit G steps} {x y z : Fin b} {xs : List (PositiveWord a)}
  {D E F : Fin b → Nat}

/-! ## Decoding a run and collecting precisely the pre-step errors -/

abbrev Item := Fee × Nat

def decode (L M : Nat) : List Item → List Fee
  | [] => []
  | (v,p)::vs =>
    if L < v.degree ∧ Periods.divides p M = true then v :: decode L M vs
    else decode L M vs

theorem decoded {vs : List Item} {v : Fee} (m : (v,i) ∈ vs) (lt : L < v.degree) (dv : i ∣ M) :
    v ∈ decode L M vs := by
  induction vs with
  | nil => nomatch m
  | cons item vs ih =>
    obtain ⟨w,p⟩ := item
    cases m with
    | head =>
      rw [decode,ite_eq_left ⟨lt,(Periods.divides_iff _ _).mpr dv⟩]
      exact .head _
    | tail _ m =>
      rw [decode]
      split
      · exact .tail _ (ih m)
      exact ih m

set_option genInjectivity false in
inductive Slot where
  | derived
  | alt (vs : List Item)
  | second (vs : List Item)

def read (L M : Nat) : Slot → Level
  | .derived => .derived
  | .alt vs => .alt (decode L M vs)
  | .second vs => .second (decode L M vs)

def Simple : Level → Prop
  | .derived => False
  | .alt _ | .second _ => True

def Listed (o : Orbit G steps) (vs : List Item) :=
  ∃ v, (v,o.ell) ∈ vs ∧ o.degree = v.degree ∧ o.node.d = v.model.size

def Matches (L : Nat) (W : Dictionary a r) (S : Fin a → Fin n) (o : Orbit G steps) :
    Slot → Prop
  | .derived => False
  | .alt vs => o.degree ≤ L ∨ (Listed o vs ∧ Successive.Raw W S o.node o.degree)
  | .second vs => o.degree ≤ L ∨ Listed o vs

theorem listed {o : Orbit G steps} {vs : List Item} (p : Listed o vs)
    (lt : L < o.degree) (dv : o.label L ∣ M) :
    Successive.Included (decode L M vs) o.degree o.node.d := by
  obtain ⟨v,mem,d,m⟩ := p
  rw [Orbit.label,ite_eq_right (Nat.not_le_of_lt lt)] at dv
  exact ⟨v,decoded mem (d ▸ lt) dv,d,m⟩

theorem Matches.covers {o : Orbit G steps} {slot : Slot} (p : Matches L W S o slot)
    (dv : o.label L ∣ M) :
    Simple (read L M slot) ∧ Covered L W S o.node o.degree (read L M slot) := by
  cases slot with
  | derived => exact False.elim p
  | alt vs =>
    refine ⟨True.intro,?_⟩
    by_cases small : o.degree ≤ L
    · exact Or.inl small
    obtain ⟨q,h⟩ := Or.resolve_left p small
    exact Or.inr ⟨listed q (Nat.lt_of_not_le small) dv,h⟩
  | second vs =>
    refine ⟨True.intro,?_⟩
    by_cases small : o.degree ≤ L
    · exact Or.inl small
    exact Or.inr (listed (Or.resolve_left p small) (Nat.lt_of_not_le small) dv)

def samples : List (Row a) → List (PositiveWord a)
  | [] => []
  | (.derived,_,_)::rs => samples rs
  | (.alt _,I,_)::rs | (.second _,I,_)::rs => (letters a).map (Loops.err I) ++ samples rs

theorem samples_head {z : Level} (q : Simple z) (i) :
    Loops.err I i ∈ samples ((z,I,J)::rows) := by
  have m := Sweep.mem_map_of (letters_mem i) (Loops.err I)
  cases z with
  | derived => exact False.elim q
  | alt _ | second _ => exact Sampling.mem_append_left m _

theorem samples_tail (z : Level) {w : PositiveWord a} (m : w ∈ samples rows) :
    w ∈ samples ((z,I,J)::rows) := by
  cases z with
  | derived => exact m
  | alt _ | second _ => exact Sampling.mem_append_right _ m

theorem samples_length (rows : List (Row a)) : (samples rows).length ≤ rows.length * a := by
  induction rows with
  | nil => simp [samples]
  | cons row rows ih =>
    obtain ⟨z,I,J⟩ := row
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    cases z with
    | derived => exact Nat.le_trans ih (Nat.le_add_left _ _)
    | alt _ | second _ =>
      rw [samples,List.length_append,List.length_map,letters_length]
      exact Nat.add_le_add_left ih _

end

section
open SWP.Successive (price sum)

/-! ## The prime product pays for both kinds of simple level -/

def picked (L M : Nat) : List Item → List Nat
  | [] => []
  | (v,p)::vs =>
    if L < v.degree ∧ Periods.divides p M = true then p :: picked L M vs
    else picked L M vs

def paid (L M : Nat) : List Slot → List Nat
  | [] => []
  | .derived::ss => paid L M ss
  | .alt vs::ss | .second vs::ss => picked L M vs ++ paid L M ss

def product : List Nat → Nat
  | [] => 1
  | p::ps => p * product ps

theorem product_append (xs ys) : product (xs ++ ys) = product xs * product ys := by
  induction xs with
  | nil => rw [List.nil_append,product,Nat.one_mul]
  | cons x xs ih => rw [List.cons_append,product,ih,product,Nat.mul_assoc]

def Distinct : List Nat → Prop
  | [] => True
  | p::ps => (∀ q ∈ ps, q ≠ p) ∧ Distinct ps

theorem divides {ps} (uniq : Distinct ps) (prime : ∀ p ∈ ps, Periods.Prime p)
    (common : ∀ p ∈ ps, p ∣ M) : product ps ∣ M := by
  induction ps generalizing M with
  | nil => exact Nat.one_dvd _
  | cons p ps ih =>
    obtain ⟨k,eq⟩ := common p (.head _)
    have hp := prime p (.head _)
    have ok q h := prime q (List.Mem.tail p h)
    have dv (q) (h : q ∈ ps) : q ∣ k :=
      (ok q h).cancel ((ok q h).not_divides hp (uniq.1 q h)) (eq ▸ common q (.tail _ h))
    obtain ⟨l,hl⟩ := ih uniq.2 ok dv
    exact ⟨l,by rw [eq,hl,product,Nat.mul_assoc]⟩

def Primes (L : Nat) (vs : List Item) :=
  ∀ v p, (v,p) ∈ vs → L < v.degree → Periods.Prime p ∧ v.degree ≤ p

def Assigned (L : Nat) : List Slot → Prop
  | [] => True
  | .derived::ss => Assigned L ss
  | .alt vs::ss | .second vs::ss => Primes L vs ∧ Assigned L ss

structure Charges (M amount : Nat) (ps : List Nat) : Prop where
  bound : 2^amount ≤ (product ps)^2
  prime : ∀ p ∈ ps, Periods.Prime p
  common : ∀ p ∈ ps, p ∣ M

theorem Charges.zero (M) : Charges M 0 [] :=
  ⟨Nat.le_refl 1,(fun _ h => nomatch h),fun _ h => nomatch h⟩

theorem Charges.add {xs ys} (p : Charges M i xs) (q : Charges M j ys) :
    Charges M (i+j) (xs ++ ys) := by
  constructor
  · rw [Nat.pow_add,product_append,Nat.mul_pow]
    exact Nat.mul_le_mul p.bound q.bound
  · intro r mem
    exact (List.mem_append.mp mem).elim (p.prime r) (q.prime r)
  intro r mem
  exact (List.mem_append.mp mem).elim (p.common r) (q.common r)

theorem item {p : Nat} (pos : 0 < d) (pr : Periods.Prime p) (le : d ≤ p) (dv : p ∣ M) :
    Charges M (ceilLog d) [p] := by
  have eq (q) (h : q ∈ [p]) : q = p := by
    cases h with
    | head => rfl
    | tail _ h => nomatch h
  refine ⟨?_,fun q h => (eq q h).symm ▸ pr,fun q h => (eq q h).symm ▸ dv⟩
  rw [product,product,Nat.mul_one,Nat.pow_two]
  exact Nat.le_trans (DyadicCalendar.ceilLog_upper pos) (Nat.mul_le_mul pr.1 le)

theorem per_level {vs} (p : Primes L vs) (M) :
    Charges M (price (decode L M vs)) (picked L M vs) := by
  induction vs with
  | nil => exact Charges.zero _
  | cons a vs ih =>
    obtain ⟨v,q⟩ := a
    have other := ih (fun w r h => p w r (.tail _ h))
    rw [decode,picked]
    split
    next sel =>
      obtain ⟨pr,le⟩ := p v q (.head _) sel.1
      exact (item (Nat.lt_of_le_of_lt (Nat.zero_le _) sel.1) pr le
        ((Periods.divides_iff _ _).mp sel.2)).add other
    exact other

theorem charges {ss} (p : Assigned L ss) (M) :
    Charges M (sum (ss.map (read L M))) (paid L M ss) := by
  induction ss with
  | nil => exact Charges.zero _
  | cons slot ss ih =>
    cases slot with
    | derived =>
      rw [List.map_cons,sum,read,Level.fee,Nat.zero_add]
      exact ih p
    | alt vs | second vs => exact (per_level p.1 _).add (ih p.2)

theorem budget {ss} (p : Assigned L ss) (uniq : Distinct (paid L M ss))
    (pm : 0 < M) (le : M ≤ 2^(t*L)) :
    sum (ss.map (read L M)) ≤ (t+t)*L := by
  have q := charges p M
  have h := Nat.le_trans (Nat.le_of_dvd pm (divides uniq q.prime q.common)) le
  apply DyadicCalendar.of_two_pow_le
  rw [Nat.add_mul,Nat.pow_add]
  have bound := q.bound
  rw [Nat.pow_two] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul h h)

end

end SWP.Earlier
