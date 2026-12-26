import SWP.S08OrbitComparisons.Root.Panel
import SWP.S08OrbitComparisons.Root.Rows

/-! # Running one common tour for every simple model

Each model uses its own temporary labels and its own reader. Only the
reference tour is shared. The signed placements compensate for the
number of earlier copies, so all the readers can use the same initial
frame. The number of segments is the number of models. -/

namespace SWP.RootBatch

section
open SWP.PositiveWalk SWP.Counting
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.ExtraCalls (Keys)
open SWP.OneSplit (Rows Partition)
open SWP.AltInvert (Dictionary)
open SWP.WordMerge (copies)
variable {n b r q t m C : Nat} {G : FinGroup n} {steps : List Step} {O : Fin r → Orbit G steps}
  {J : Keys O q} {S : Fin b → Fin n} {A : Fin q → Prop} {req : Fin t → ∀ x, Fin (O x).m}
  {P : Dictionary b t} {V R : PositiveWord b}

theorem assemble (own : Fin r → Prop) (model : Fin r → Fin m) (span : Nat)
    (each : ∀ j, ∀ offset : Nat, Rows S J A req P V C (fun x => own x ∧ model x = j)
      (G.mul G.one (evalPositive G S (copies R offset))) (copies R span) 1) :
    Rows S J A req P V C own G.one (copies R (m * span)) m := by
  let take (i : Nat) (x : Fin r) := own x ∧ (model x).val < i
  have pre (i : Nat) (le : i ≤ m) :
      Rows S J A req P V C (take i) G.one (copies R (i * span)) i := by
    induction i with
    | zero =>
      rw [Nat.zero_mul]
      exact .nil (fun _ _ h => Nat.not_lt_zero _ h.2)
    | succ i ih =>
      let j : Fin m := ⟨i,le⟩
      have d : Partition (take (i+1)) (take i) (fun x => own x ∧ model x = j) := by
        constructor
        · rintro x ⟨hx,lt⟩
          by_cases low : (model x).val < i
          · refine .inl ⟨⟨hx,low⟩,fun h => ?_⟩
            rw [h.2] at low
            exact Nat.lt_irrefl _ low
          exact .inr ⟨fun h => low h.2,hx,Fin.ext (show (model x).val = i by omega)⟩
        intro x off
        refine ⟨fun h => off ⟨h.1,Nat.lt_succ_of_lt h.2⟩,fun h => off ⟨h.1,?_⟩⟩
        rw [h.2]
        exact Nat.lt_succ_self _
      rw [Nat.succ_mul,Prepare.block]
      exact .join (ih (Nat.le_of_succ_le le)) (each j (i * span)) d
  have full : take m = own := funext fun x =>
    propext ⟨fun z => z.1,fun z => ⟨z,(model x).isLt⟩⟩
  simpa only [full] using pre m (Nat.le_refl _)

end

section
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.TempLabels (Columns Model input height)
open SWP.AltInvert (Dictionary)
open SWP.Boundary (Stops)
variable {n b c K C r l e t q L v k : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {R : PositiveWord l} {a : Book lab e t} {own : Fin r → Prop} {j : Fin M.size}
  {z : Fin (a.offers j).a} {D : Fin b → Dictionary l (a.offers j).a} {w : PositiveWord c}
  {st : Stops w}

/-! ## One segment for all the owners of one model, at any tour offset -/

namespace Panel

variable (p : Panel S R a own j z D) (U : Dictionary l c) {src : Fin l → Fin c}
  (stored : ∀ i, U (src i) = [i]) (Z : Columns b (a.offers j).a st q)

open SWP.OneSplit (Rows live shared Offered Headers Plans ref repetitions)
open SWP.AtRows (projection)
open SWP.ControlGate (Based)

variable {u H span : Nat} {J : ExtraCalls.Keys O u} {A : Fin u → Prop} {tag : Fin u → Nat}
  {cut : Periods.Test} {E : Dictionary 2 l} {P : Dictionary l (Book.count M e t)}
  {V : PositiveWord l} {hdr : Fin (Book.count M e t) → Fin c} {base : Fin c}

include stored p Z in
theorem run (model : Model (group M j) (a.offers j).probes L v k)
    (fit : b ≤ 2^k) (points : K^2 ≤ 2^k) (letters : l ≤ 2^k)
    (short : w.length ≤ 2^k) (tour : Transport.Universal (K^2) w)
    {empty} (nil : U empty = []) (gen : EdgeRead.Generated G S)
    (cat : Earlier.Catalogue O) (closed : TwoLeaves.Closed J A)
    (active : ∀ x, own x → live J A x)
    (head : Headers S E J A tag cut a.req P V)
    (first : ∀ i, U (hdr i) = P i) (last : U base = V)
    (F : Option (Fin t) → Fin b → Dictionary l (a.offers j).a)
    (supply : ∀ bit h y, Offered O (live J A) S (shared J A) R H (F bit h y))
    (here : ∀ x, own x → M.index x = j → ∀ bit h y,
      projection (O x) S R (F bit h y) =
        if flag (a.bits x) bit then projection (O x) S R (D h y) else (O x).A.one)
    (off : ∀ x, live J A x → ¬ (own x ∧ M.index x = j) → ∀ bit h y,
      projection (O x) S R (F bit h y) = (O x).A.one)
    (enough : repetitions (a.offers j).a b L v k (height k) L H ≤ span)
    (offset : Nat) :
    Rows S J A a.req P V (ref U R w span).length (fun x => own x ∧ M.index x = j)
      (G.mul G.one (evalPositive G S (ref U R w offset))) (ref U R w span) 1 := by
  have based (i x) (h : own x) : Based (O x) ((O x).ψ (OneSplit.quotient G
      (evalPositive G S (U (hdr i))) (evalPositive G S (U base)))) := by
    obtain ⟨y,hy,_⟩ := OneSplit.from_child cat closed (active x h) (head i).2
    rw [first,last]
    exact ⟨y,hy⟩
  let turn i y := Classical.choose (p.acts U (based i) y)
  obtain ⟨g,code,writes⟩ := a.digits j model.data
  obtain ⟨zero,unit⟩ := model.data.unit
  let vals i := slots a j own (g i) (code i) zero
  have plans : Plans (input (p.world U) (p.values U Z)) (height k) k
      (p.directory U stored) hdr base vals turn :=
    ⟨p.data U stored Z model fit points letters short tour nil gen,
      fun i => p.digit U Z model fit (g i) (code i) zero,
      fun i y => Classical.choose_spec (p.acts U (based i) y)⟩
  obtain ⟨layout⟩ := AtRows.layout U R st
  apply Rows.later (A:=p.directory U stored) (L₀:=hdr) (o₀:=base)
    (slots:=vals) (base:=turn) (S:=p.values U Z) (J:=Gated.opening Z t)
    (st:=st) (idx:=Gated.site Z) (E:=Gated.words Z F) _ enough (Nat.le_refl _)
  refine ⟨model,Gated.bank _ _ _ model,plans,layout,fun i => supply _ _ _,
    fun x a h i => off x a h _ _ _,?_⟩
  rintro x _ ⟨h,hx⟩
  refine ⟨loc h hx,(lab.localMap hx).send,?_,?_⟩
  · exact Gated.link Z (p.world U) (bits a) (p.view x h hx) U F (loc h hx)
      (fun _ => rfl) (a.bits x) (fun _ => rfl) (here x h hx)
  intro i
  have fixed (y) := (plans.acts i (loc h hx y)).1
  have align := p.alignment U stored (m:=hdr i) (o:=base)
    h hx (g i) (code i) zero unit (writes i) fixed
  rw [first,last] at align
  rw [OneSplit.initial,OneSplit.initial,(O x).node.action.one,OneSplit.initial]
  exact align

end Panel

end

section
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.TempLabels (Columns Model input height)
open SWP.AltInvert (Dictionary)
open SWP.Boundary (Stops)
variable {n b c K C r l e t q L v k : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {R : PositiveWord l} {a : Book lab e t} {own : Fin r → Prop} {j : Fin M.size}
  {z : Fin (a.offers j).a} {D : Fin b → Dictionary l (a.offers j).a} {w : PositiveWord c}
  {st : Stops w}
open SWP.OneSplit (Rows live shared Offered Headers ref repetitions copiesPower)
open SWP.AtRows (projection)
open SWP.RootUniform (AllRaw)
open SWP.DyadicCalendar (ceilLog)
variable {u H d h f : Nat} {J : ExtraCalls.Keys O u} {A : Fin u → Prop} {tag : Fin u → Nat}
  {cut : Periods.Test} {E : Dictionary 2 l} {P : Dictionary l (Book.count M e t)}
  {V : PositiveWord l} {U : Dictionary l c} {src : Fin l → Fin c}
  {hdr : Fin (Book.count M e t) → Fin c} {base : Fin c}

/-! ## One segment per model in a common covering row -/

/-- An occurrence has a full set of gated variants and one ungated
variant per probe. On other models and on the opposite branch all
their differences are trivial. -/
def Cover (S : Fin l → Fin n) (J : ExtraCalls.Keys O u) (A : Fin u → Prop)
    (own : Fin r → Prop) (a : Book lab e t) (R : PositiveWord l) (b : Nat) : Prop :=
  ∀ j, ∃ F : Option (Fin t) → Fin b → Dictionary l (a.offers j).a,
    (∀ bit h y, Offered O (live J A) S (shared J A) R (K^e) (F bit h y)) ∧
    (∀ x, own x → ∀ hx : M.index x = j,
      Row.Covers (Naming.atOrbit lab hx).node (a.offers j).probes
          (TempLabels.delta G S R (F none))) ∧
    (∀ x, own x → M.index x = j → ∀ bit h y, projection (O x) S R (F bit h y) =
        if flag (a.bits x) bit then projection (O x) S R (F none h y) else (O x).A.one) ∧
    (∀ x, live J A x → ¬ (own x ∧ M.index x = j) → ∀ bit h y,
      projection (O x) S R (F bit h y) = (O x).A.one)

def scale (d h f e : Nat) := d+h+f+e+2

def segment (d h f e v : Nat) :=
  let w := scale d h f e
  copiesPower e e v w (8*w+12) e d e

theorem bits {s t y : Nat} (small : y ≤ K^s) (ex : s ≤ t) :
    y ≤ 2^(t * ceilLog K) :=
  Nat.le_trans small (Nat.le_trans (Successive.scale_le (DyadicCalendar.ceilLog_spec K).1 s)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ex)))

theorem Cover.assemble (cover : Cover S J A own a R b)
    (big : 2 ≤ K) (ore : ModelProbes.SimpleInputs) (width : SimultaneousLinear.ClassWidth v)
    (pick : Fin l → Fin l)
    (raw : AllRaw K e (fun i => S (pick i)) O) (ind : a.Indexed (fun i => S (pick i))) (gen : EdgeRead.Generated G S)
    (fit : b ≤ K^d) (letters : l ≤ K^h) (short : w.length ≤ K^f)
    (tour : Transport.Universal (K^2) w) (st : Stops w)
    (cat : Earlier.Catalogue O) (closed : TwoLeaves.Closed J A)
    (active : ∀ x, own x → live J A x)
    (head : Headers S E J A tag cut a.req P V)
    (stored : ∀ i, U (src i) = [i]) {empty} (nil : U empty = [])
    (first : ∀ i, U (hdr i) = P i) (last : U base = V) :
    let span := K^segment d h f e v
    Rows S J A a.req P V (ref U R w span).length own G.one
      (ref U R w (M.size * span)) M.size := by
  apply RootBatch.assemble own M.index
  intro j offset
  obtain ⟨F,supply,cov,here,off⟩ := cover j
  let p := a.offers j
  let k := scale d h f e * ceilLog K
  have simple := (M.fee j).model.simple
  let _ := p.cases
  obtain ⟨L,cost,data⟩ := p.data.reader
  have model : Model (group M j) p.probes L v k :=
    ⟨simple,data,(ore simple).2.2,width,bits p.count (by unfold scale; omega),p.data.invariant⟩
  obtain ⟨z,nz⟩ := Boundary.live simple data
  have view (x) (act : own x) (hx : M.index x = j) :
      Nonempty (Installed (lab.localMap hx) S R (F none) p.probes z) := by
    exact installNamed (Naming.atOrbit lab hx) model nz (cov x act hx)
  let panel : Panel S R a own j z (F none) :=
    ⟨pick,raw,ind,fun x act hx => Classical.choice (view x act hx)⟩
  obtain ⟨Z⟩ := TempLabels.columns b p.a st
  have rate : v ≤ K^v := (Gate.Bound.num big (Nat.le_of_lt Nat.lt_two_pow_self)).le
  have enough := OneSplit.copies_bound big p.count cost rate (Nat.le_refl k)
    (OneSplit.tables_depth big (Nat.le_refl k)) cost fit (Nat.le_refl (K^e))
  exact panel.run U stored Z model (bits fit (by unfold scale; omega))
    (bits (Nat.le_refl (K^2)) (by unfold scale; omega))
    (bits letters (by unfold scale; omega)) (bits short (by unfold scale; omega)) tour nil gen
    cat closed active head first last F supply here off enough.le offset

end

section
open SWP.PositiveWalk
open SWP.RootRows (instructions boundaryWord)
open SWP.AltInvert (Dictionary)
open SWP.RootWords (Cost mass header pinPower prefixPower header_price)
open SWP.Gate (Bound)
open SWP.WordMerge (copies)
variable {l N b K H C V₀ B L c d e f h s v m : Nat} {I : Dictionary l l} {U : Dictionary l b}
  {R V : PositiveWord l} {P : Dictionary l N} {w : PositiveWord b}

/-! ## Cost of all model segments in positive slots -/

def alphabet (s h : Nat) := s+0+1+h+1+0+1
def distance (s h : Nat) := 2 * Boundary.degree (alphabet s h)
def rowCost (C d h f e v : Nat) :=
  C + segment d h f e v + (f+1+0+1) + d

theorem walk_length (big : 2 ≤ K) (headers : N ≤ K^s) (letters : l ≤ K^h)
    (pos : 0 < K^2) :
    (boundaryWord (K^2) N l pos).length ≤ K^distance s h := by
  have one : Bound K 0 1 := Bound.num big (Nat.le_refl _)
  have a : Bound K s N := ⟨headers⟩
  have b : Bound K h l := ⟨letters⟩
  have alph : Bound K (alphabet s h) (N+1+l+1) :=
    (((a.plus one big).plus b big).plus one big)
  have le : K ≤ K^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  rw [distance,Nat.pow_mul]
  exact Nat.le_trans (RootRows.boundaryWord_length _ _ _ _)
    (Boundary.budget (Nat.le_trans big le)
      (Nat.le_trans alph.le (Nat.pow_le_pow_left le _)))

theorem instructions_cost (heads : ∀ j, Cost I (P j) L) (ref : Cost I V L)
    (letters : ∀ j, Cost I [j] L) (i) : Cost I (instructions P V i) L := by
  unfold instructions
  split
  · exact heads _
  split
  · exact ref
  split
  · exact letters _
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem tail_cost (base : Cost I R L) (entry : ∀ i, Cost I (U i) L) (w) :
    Cost I (AtRows.tail U R w) ((w.length*2+1)*L) := by
  have lead : Cost I (TwoEnds.first U R w) (w.length*2*L) := by
    induction w with
    | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | cons i w ih =>
      rw [TwoEnds.first,List.length_cons,Nat.succ_mul,Nat.add_mul,Nat.two_mul,Nat.add_comm]
      exact (base.add (entry i)).add ih
  rw [Nat.succ_mul]
  exact lead.add base

theorem paid (big : 2 ≤ K) (models : m ≤ K^C) (short : w.length ≤ K^f)
    (base : Cost I R (K^d*B)) (entry : ∀ i, Cost I (U i) (K^d*B)) (h e v : Nat) :
    Cost I (OneSplit.ref U R w (m * K^segment d h f e v))
      (K^rowCost C d h f e v * B) := by
  have wt : Bound K f w.length := ⟨short⟩
  have two : Bound K 1 2 := Bound.num big (Nat.le_refl _)
  have one : Bound K 0 1 := Bound.num big (Nat.le_refl _)
  have md : Bound K C m := ⟨models⟩
  have rep : Bound K (segment d h f e v) (K^segment d h f e v) := ⟨Nat.le_refl _⟩
  have unit : Bound K d (K^d) := ⟨Nat.le_refl _⟩
  have cost := (((md.prod rep).prod ((wt.prod two).plus one big)).prod unit).le
  apply ((tail_cost base entry w).repeat (Nat.le_refl _)).mono
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ cost

theorem prefix_le (c s : Nat) : prefixPower c s ≤ pinPower c s := by
  unfold prefixPower pinPower ControlGate.keyCost ControlGate.partCost ControlGate.charge
  omega

theorem payload_size (big : 2 ≤ K) (cost : Cost I V L) (c s : Nat) :
    Cost I (copies V (header K c s)) (K^pinPower c s*L) :=
  cost.repeat (Nat.le_trans (header_price big _ _)
    (Nat.pow_le_pow_right (by omega) (prefix_le _ _)))

theorem small_letters (big : 2 ≤ K) (letters : ∀ i, Cost I [i] L) (c s i) :
    2 * mass I [i] ≤ K^pinPower c s * L := by
  have low : 2 ≤ pinPower c s := by unfold pinPower ControlGate.partCost; omega
  have le : 4 ≤ K^pinPower c s := Nat.le_trans (Nat.pow_le_pow_left big 2)
    (Nat.pow_le_pow_right (by omega) low)
  apply Nat.le_trans _ (Nat.mul_le_mul_right L le)
  unfold mass
  have p := (letters i).plain
  have q := (letters i).inverse
  omega

end

section
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.RootRequests (Labels Book group)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.OneSplit (live shared Offered Keeps)
open SWP.AtRows (projection)
open SWP.ExtraCalls (Keys Balanced diff)
open SWP.Prepare (Requested)
open SWP.RootWords (Cost)
variable {n l m b q r t K C e L : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {I : Dictionary l l} {a : Book lab e t} {own : Fin r → Prop} {J : Keys O q} {A : Fin q → Prop}
  {j : Fin M.size} {x : Fin r} {o : Orbit G steps} {T : FinGroup m}

/-! ## Trial changes and their offered subgroups -/

theorem Naming.point_value {d : Nat} (u : Naming o T d) (v : Fin m → Fin n)
    {i} (hit : Row.Focus u.node id v i id) (z) :
    Prepare.Presents o (ReadingShift.singleton o.node.T (u.order i)
      (u.coord.send (u.order i) z)) (o.ψ (v z)) := by
  have h (k) : u.coord.send k (u.π (u.order.symm k) (v z)) =
      ReadingShift.singleton o.node.T (u.order i) (u.coord.send (u.order i) z) k := by
    obtain ⟨y,rfl⟩ := u.order.surjective k
    rw [Equiv.symm_apply_apply,ReadingShift.singleton]
    by_cases eq : y = i
    · subst y
      rw [ite_eq_left rfl,show u.π i (v z) = z from hit.on z]
    rw [ite_eq_right (fun e => eq (u.order.injective e)),
      show u.π y (v z) = T.one from hit.off y eq z,(u.coord.iso _).1.one]
  rw [← funext h]
  exact u.presents (hit.member z)

structure Trial (M : Index K C O) (l t : Nat) where
  ref : PositiveWord l
  put : ∀ j : Fin M.size,
    Option (Fin t) → Fin (M.fee j).model.size → PositiveWord l

namespace Trial
variable (p : Trial M l t)

def change (S : Fin l → Fin n) (j bit z) := diff G S (p.put j bit z) p.ref

def Hit (S : Fin l → Fin n) (lab : Labels M) (hx : M.index x = j) (i) :=
  Row.Focus (Naming.atOrbit lab hx).node id (p.change S j none) i id

structure Valid (S : Fin l → Fin n) (J : Keys O q) (A : Fin q → Prop)
    (own : Fin r → Prop) (a : Book lab e t) : Prop where
  balance : ∀ j bit z, ExtraCalls.Balanced (p.put j bit z) p.ref
  keep : ∀ j bit z, Keeps G S (shared J A) (p.put j bit z) p.ref
  signal : ∀ j x, live J A x → (∀ z, (O x).ψ (p.change S j none z) = (O x).A.one) ∨
    (own x ∧ ∃ hx : M.index x = j, ∃ i, p.Hit S lab hx i)
  gate : ∀ j x, live J A x → ∀ bit z, (O x).ψ (p.change S j bit z) =
    if flag (a.bits x) bit then (O x).ψ (p.change S j none z) else (O x).A.one

namespace Valid
variable {p} (h : p.Valid S J A own a)
include h

theorem quiet (hx : live J A x) (miss : ¬ (own x ∧ M.index x = j)) (bit z) :
    (O x).ψ (p.change S j bit z) = (O x).A.one := by
  rcases h.signal j x hx with eq | ⟨yes,e,_⟩
  · rw [h.gate j x hx,eq,ite_self]
  exact (miss ⟨yes,e⟩).elim

theorem requested (hx : live J A x) (bit) (D) :
    Requested (group M j) D (O x) (fun z => (O x).ψ (p.change S j bit z)) := by
  by_cases he : flag (a.bits x) bit = true
  · rcases h.signal j x hx with off | ⟨_,e,i,focus⟩
    · left
      intro z _
      dsimp only
      rw [h.gate j x hx,ite_eq_left he,off]
    let u := Naming.atOrbit lab e
    refine .inr ⟨_,u.coord.iso (u.order i),u.order i,fun z _ => ?_⟩
    dsimp only
    rw [h.gate j x hx,ite_eq_left he]
    exact u.point_value _ focus _
  left
  intro z _
  dsimp only
  rw [h.gate j x hx,ite_eq_right he]

theorem sound (hx : live J A x) (eq : M.index x = j) :
    Row.Silent (Naming.atOrbit lab eq).node (fun y => p.change S j none ((a.offers j).probes y)) ∨
      ∃ i, Row.Supplies (Naming.atOrbit lab eq).node (a.offers j).probes
        (fun y => p.change S j none ((a.offers j).probes y)) i := by
  rcases h.signal j x hx with off | ⟨_,_,i,f⟩
  · exact .inl (fun _ => off _)
  exact .inr ⟨i,id,f.auto,fun y => f.member _,fun y => f.on _,fun k ne y => f.off k ne _⟩

end Valid
end Trial

end

section
open SWP.PositiveWalk
open SWP.Schedule (Step)
open SWP.Earlier (Orbit)
open SWP.RootRequests (Labels Book)
open SWP.RootModels (Index)
open SWP.AltInvert (Dictionary)
open SWP.RootWords (Cost Frame pinPower header)
open SWP.OneSplit (branch Rows Headers)
open SWP.RootRows (instructions boundaryWord)
open SWP.LastTree (Family Solution)
open SWP.TwoLeaves (Ordinary)
open SWP.WordMerge (copies)
variable {n b K C r l e t L v q s c d h : Nat} {G : FinGroup n} {steps : List Step}
  {O : Fin r → Orbit G steps} {M : Index K C O} {lab : Labels M} {S : Fin l → Fin n}
  {R : PositiveWord l} {a : Book lab e t} {J : ExtraCalls.Keys O q} {A : Fin q → Prop}
  {tag : Fin q → Nat} {cut : Periods.Test} {E : Dictionary 2 l} {I : Dictionary l l}
  {gen : Fin 2 → Fin n} {names : Nat → Schedule.Model → Nat}

/-! ## From a covering row to a column of the actual root search -/

def budget (C d h s e v : Nat) := rowCost C d h (distance s h) e v + 3

def Produce (K c d s : Nat) (S : Fin l → Fin n) (E : Dictionary 2 l) (I : Dictionary l l)
    (J : ExtraCalls.Keys O q) (A : Fin q → Prop) (tag : Fin q → Nat) (cut : Periods.Test)
    {M : Index K C O} {lab : Labels M} (a : Book lab e t) (L : Nat) :=
  ∀ W, Cost I W L → Solution S E J (Ordinary J tag A cut true) a.req W →
  ∀ V, Cost I V L → Solution S E J (Ordinary J tag A cut false) a.req V →
    ∃ b R, b ≤ K^d ∧ Cost I R (K^d * (K^pinPower c s * L)) ∧
      Cover S J A (branch J A tag cut true) a R b

theorem column (frame : Frame K s v gen names O a.req)
    (pick : Fin l → Fin l)
    (raw : RootUniform.AllRaw K e (fun i => S (pick i)) O) (ind : a.Indexed (fun i => S (pick i))) (generated : EdgeRead.Generated G S)
    (alph : l ≤ K^h) (fam : Family J A) (pos : 0 < L) (small : ∀ i, Cost I [i] L)
    (room : budget C d h s e v ≤ c) (make : Produce K c d s S E I J A tag cut a L) :
    RootWords.Column K c s S E I J A tag cut a.req L := by
  intro W wl w V vl vs P head
  obtain ⟨b,R,fit,cost,cov⟩ := make W wl w V vl vs
  let N := Book.count M e t
  let B := K^pinPower c s * L
  let V₀ := copies V (header K c s)
  let U := instructions P V₀
  have big := frame.big
  have pow : 0 < K^2 := Nat.pow_pos frame.pos
  let tour := boundaryWord (K^2) N l pow
  have len : tour.length ≤ K^distance s h := walk_length big frame.size alph pow
  have rows := cov.assemble big frame.ore frame.cls pick raw ind generated fit alph len
    (RootRows.boundaryWord_universal _ _ _ _) (RootRows.boundaryStops _ _ _ _)
    frame.cat.covers fam.closed (fun _ h => h.1) head
    (U:=U) (src:=RootRows.sourceSlot N) (RootRows.instructions_source P V₀)
    (RootRows.instructions_nil P V₀) (hdr:=RootRows.requestSlot l N)
    (RootRows.instructions_request P V₀) (RootRows.instructions_reference P V₀)
  have scale : B ≤ K^d*B := Nat.le_mul_of_pos_left _ (Nat.pow_pos frame.pos)
  have prefixCost : Cost I V₀ B := payload_size big vl c s
  have le : L ≤ B := Nat.le_mul_of_pos_left _ (Nat.pow_pos frame.pos)
  have unit (i) : Cost I (U i) (K^d*B) := by
    apply Cost.mono _ scale
    exact instructions_cost (fun j => prefixCost.transfer (head j).1.1)
      prefixCost (fun j => (small j).mono le) i
  have complete := paid big M.bound len cost unit h e v
  exact ⟨_,_,_,rows,complete.slots big (Nat.mul_pos (Nat.pow_pos frame.pos) pos)
    (small_letters big small c s) room⟩

end

end SWP.RootBatch
