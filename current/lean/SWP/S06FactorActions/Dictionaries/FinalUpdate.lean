import SWP.S06FactorActions.Dictionaries.FinalUpdateMap

/-! # Positive correction on the second family and preservation in every normal quotient -/

namespace SWP.FinalUpdate
open SWP.PositiveWalk SWP.Counting
open SWP.Support (Action)
open SWP.AltInvert (Dictionary val Small expand)
open SWP.AltLoops (Preserves reading product)
open SWP.OrbitPull (Node)
open SWP.Powers (word_in)
open SWP.Affine (gp)
open SWP.WordMerge (Succeeds)
open SWP.DyadicCalendar (ceilLog ceilLog_spec)
variable {n m a b c d f l r K u v h j t q e w M N B : Nat} {G : FinGroup n} {T : FinGroup m}
  {P : FinGroup f} {S : Fin a → Fin n} {H : Fin n → Prop} {F : Action G K} {A : Action T d}
  {x y : Fin n} {ψ : Fin n → Fin m} {θ : Fin n → Fin f} {W : Dictionary a r} {I J : Dictionary a a}
set_option exponentiation.threshold 1000

section
open SWP.AltLoops (projected)
variable {U : Dictionary a c} {z : Node G H T ψ P θ} {ρ : Fin z.b → Fin n → Fin z.d}
  {ord : Fin b → Nat} {V : ∀ i, FinGroup (ord i)}
open SWP.AltLoops (invisible Frame)
variable {Φ : Bands.Fields}

theorem Plan.invisible (p : Plan K h J U) {π : Fin b → Fin n → Fin m}
    {F : Action G b} {σ : Fin n → Fin b → Fin m → Fin m}
    (frame : Frame G H T π F σ)
    (err : Loops.Errors G S H J) {P : Dictionary c c}
    (success : ∀ i, WordMerge.Succeeds T (projected G S U π i) P) (j) :
    invisible H T π (G.mul (val G S U j) (evalPositive G S (expand U (P j)))) := by
  rw [AltInvert.evaluate]
  have inside := p.inside frame.normal err
  have sub := frame.normal.1
  have mem := Powers.word_in sub inside (positiveToSigned (P j))
  rw [evalPositive_asSigned] at mem
  refine ⟨sub.2.1 _ _ (inside j) mem,fun i => ?_⟩
  rw [frame.hom i _ _ (inside j) mem,← evalPositive_asSigned,
    Triples.project sub (frame.hom i) inside,evalPositive_asSigned]
  exact success i j

def Allowed (K : Nat) {b : Nat} {ord : Fin b → Nat} (V : ∀ i, FinGroup (ord i))
    (J : Dictionary a a) (S : Fin a → Fin n) (z : Node G H T ψ P θ) :=
  CosetWords.SignedGenerates G S ∧ Detected K G ψ ∧ Loops.Errors G S (product ψ H) J ∧
    Gate.Modelled V z.T

theorem Plan.success (p : Plan K h J U) {I : Dictionary c c}
    (good : ∀ n (G : FinGroup n) S, Bands.Allowed c V n G S → Succeeds G S I)
    (ok : Allowed K V J S z) : Succeeds T (val T (reading ψ S) U) I := by
  obtain ⟨gen,det,err,model⟩ := ok
  obtain ⟨ρ,e⟩ := AltLoops.extend z
  have allow := p.allowed e gen det err model
  intro j
  have eq := e.trivial (p.invisible e.frame err (fun i => good _ _ _ (allow i)) j)
  unfold val at eq
  rw [z.action.map_mul,AltLoops.evaluate z.action,AltLoops.evaluate z.action,
    AltInvert.evaluate] at eq
  exact eq

def Solves (K : Nat) {b : Nat} {ord : Fin b → Nat} (V : ∀ i, FinGroup (ord i))
    (J B : Dictionary a a) :=
  ∀ n m f (G : FinGroup n) (H : Fin n → Prop) (T : FinGroup m) (ψ : Fin n → Fin m)
    (P : FinGroup f) (θ : Fin n → Fin f) (S : Fin a → Fin n) (z : Node G H T ψ P θ),
    Allowed K V J S z → Succeeds T (reading ψ S) B

def charge (K h v : Nat) := v + limit K h * ((K^(h+26)+1)*(v+1))

theorem correction (big : 2 ≤ K) (alpha : a ≤ K^h) (models : Models Φ K h V)
    (J : Dictionary a a) :
    ∃ B : Dictionary a a, Preserves J B ∧ Solves K V J B ∧
      ∀ v, Small J v → Small B (charge K h v) := by
  obtain ⟨c,U,⟨p⟩⟩ := plan big alpha J
  obtain ⟨I,len,good⟩ := p.inverse big alpha models
  let R := fun j => expand U (I j)
  obtain ⟨ix,correct⟩ := CosetWords.finite_selection _ (Loops.repair p.idx (.head _) R)
  refine ⟨fun i => J i ++ R (ix i),?_,?_,?_⟩
  · intro n G S N h errors i
    have mem := Powers.word_in h.1 (p.inside h errors) (positiveToSigned (I (ix i)))
    rw [evalPositive_asSigned] at mem
    dsimp only [R]
    rw [word_eval_append,AltInvert.evaluate,← G.mul_assoc]
    exact h.1.2.1 _ _ (errors i) mem
  · intro n m f G H T ψ P θ S z ok i
    apply correct i m T (reading ψ S)
    intro j
    unfold R
    rw [AltInvert.evaluate]
    exact p.success good ok j
  intro v sv i
  dsimp only [R]
  rw [List.length_append]
  exact Nat.add_le_add (sv i) (Nat.le_trans (AltInvert.expand_length (p.short v sv) _)
    (Nat.mul_le_mul_right _ (len _)))

end

section
open SWP.Successive (scale_le bump)

/-! ## Multiply one plus the incoming length at each correction -/

def factor (K C : Nat) := 2^(C*(ceilLog K*ceilLog K))

def Costs (K C : Nat) (I J : Dictionary a a) :=
  ∀ u, Small I u → ∃ v, Small J v ∧ v+1 ≤ factor K C * (u+1)

theorem Costs.trans {B : Dictionary a a} (p : Costs K d I J) (q : Costs K e J B) :
    Costs K (d+e) I B := by
  intro u hu
  obtain ⟨v,hv,h⟩ := p u hu
  obtain ⟨w,hw,h'⟩ := q v hv
  refine ⟨w,hw,Nat.le_trans h' ?_⟩
  rw [Nat.add_comm d e,factor,factor,Nat.add_mul,Nat.pow_add,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

theorem Costs.refl (K d : Nat) (I : Dictionary a a) : Costs K d I I :=
  fun u hu => ⟨u,hu,Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))⟩

theorem linear (big : 2 ≤ K) (h : Nat) : 2^(h*ceilLog K) ≤ factor K h :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_right _ (DyadicCalendar.ceilLog_positive big)))

theorem raised (big : 2 ≤ K) (pos : 0 < e) (price : e ≤ 2^(h*ceilLog K))
    (I : Dictionary a a) : Costs K h I (Successive.raise e I) := by
  intro u hu
  have bound (i) : (Successive.raise e I i).length+1 ≤ factor K h * (u+1) := by
    rw [Successive.length _ pos]
    exact Nat.mul_le_mul (Nat.le_trans price (linear big _)) (Nat.succ_le_succ (hu i))
  have p : 0 < factor K h * (u+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
  cases eq : factor K h * (u+1) with
  | zero =>
    rw [eq] at p
    exact False.elim (Nat.lt_irrefl 0 p)
  | succ w =>
    refine ⟨w,fun i => Nat.le_of_succ_le_succ ?_,Nat.le_refl _⟩
    exact Nat.le_trans (bound i) (Nat.le_of_eq eq)

theorem total (big : 2 ≤ K) {i j x y : Nat} (hi : x ≤ factor K i) (hj : y ≤ factor K j)
    (u : Nat) :
    (u + x*(y*(u+1))) + 1 ≤ factor K (i+j+1)*(u+1) := by
  have le := Nat.mul_le_mul hi hj
  unfold factor at le
  rw [← Nat.pow_add,← Nat.add_mul] at le
  have h := bump le (Nat.pow_pos (by decide) : 1 ≤ 2^((i+j)*(ceilLog K*ceilLog K)))
  have pos := DyadicCalendar.ceilLog_positive big
  have p : x*y+1 ≤ factor K (i+j+1) := by
    unfold factor
    rw [Nat.succ_mul]
    exact Nat.le_trans h (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (Nat.mul_pos pos pos) _))
  rw [← Nat.mul_assoc,Nat.add_right_comm,Nat.add_comm (u+1)]
  have t := Nat.mul_le_mul_right (u+1) p
  rw [Nat.succ_mul] at t
  exact t

def first (h : Nat) := Successive.factor h + Successive.weight h + 1
def last (h : Nat) := rate h + (h+26+1) + 1

theorem first_bound (big : 2 ≤ K) (alpha : a ≤ K^h) (u : Nat) :
    AltLoops.charge K K h a 1 u + 1 ≤ factor K (first h)*(u+1) := by
  have v := Nat.le_trans (Successive.local_cost big alpha)
    (Nat.le_trans (scale_le (ceilLog_spec K).1 _) (linear big _))
  exact total (i:=Successive.factor h) big (Nat.le_refl _) v u

theorem last_bound (big : 2 ≤ K) (h u : Nat) :
    charge K h u + 1 ≤ factor K (last h)*(u+1) := by
  have v := scale_le (ceilLog_spec K).1 (h+26)
  have p := bump v (Nat.pow_pos (by decide))
  have q : K^(h+26)+1 ≤ factor K (h+26+1) := by
    apply Nat.le_trans p
    apply Nat.le_trans _ (linear big _)
    rw [Nat.succ_mul (h+26)]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (DyadicCalendar.ceilLog_positive big) _)
  exact total (i:=rate h) big (Nat.le_refl _) q u

end

section
open SWP.Successive (Ready error Raw)
variable {z : Node G H T ψ P θ} {ord : Fin b → Nat} {V : ∀ i, FinGroup (ord i)}

/-! ## Use the given polynomial multiple of all incoming point orders -/

def Point (M : Nat) (S : Fin a → Fin n) (I : Dictionary a a)
    (_z : Node G H T ψ P θ) := ∀ i, gp P (θ (error G S I i)) M = P.one

theorem odd (pos : 0 < M) (point : Point M S I z) (i) :
    Successive.OddPart P (θ (error G S I i)) M := by
  obtain ⟨u,eq,_⟩ := Valuation.vp_exact (by decide : 1 < 2) pos
  exact ⟨M,pos,point i,u,eq,_,eq.trans (Nat.mul_comm _ _)⟩

structure Target (K M d : Nat) (W : Dictionary a r)
    {b : Nat} {ord : Fin b → Nat} (V : ∀ i, FinGroup (ord i))
    (S : Fin a → Fin n) (I : Dictionary a a) (z : Node G H T ψ P θ) : Prop where
  fit : z.b ≤ K*K
  degree : Section.Degree z.T d
  bound : d ≤ K
  input : Outer.OuterDegreeInput z.T
  point : Point M S I z
  family : Raw W S z d ∨ (CosetWords.SignedGenerates G S ∧ Detected K G ψ ∧ Gate.Modelled V z.T)

theorem Target.ready (p : Target K M d W V S I z) (pm : 0 < M) : Ready K M d S I z :=
  ⟨p.fit,p.degree,p.bound,p.input,odd pm p.point⟩

end

section
open SWP.Successive (Alphabet base Timing Raw clock)
variable {ord : Fin b → Nat} {V : ∀ i, FinGroup (ord i)}

/-! ## Power and alternating correction leave the second errors in the normal image -/

def Staged (K M : Nat) (W : Dictionary a r) {b : Nat} {ord : Fin b → Nat}
    (V : ∀ i, FinGroup (ord i)) (I J : Dictionary a a) :=
  ∀ n m f d (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H] (T : FinGroup m)
    (ψ : Fin n → Fin m) (P : FinGroup f) (θ : Fin n → Fin f) (S : Fin a → Fin n)
    (z : Node G H T ψ P θ), Target K M d W V S I z →
      Succeeds T (reading ψ S) J ∨ Allowed K V J S z

theorem alternating (alpha : Alphabet K h W) (J : Dictionary a a) :
    ∃ B, Preserves J B ∧ AltLoops.Solves K K W J B ∧ Costs K (first h) J B := by
  by_cases large : 10 ≤ K
  · obtain ⟨B,keep,solve,len⟩ := AltLoops.correction large (Nat.le_refl _)
      alpha.letters alpha.words W J
    exact ⟨B,keep,solve,fun u hu =>
      ⟨_,len 1 u alpha.embedded hu,first_bound alpha.big alpha.letters u⟩⟩
  refine ⟨J,Successive.refl J,?_,Costs.refl _ _ _⟩
  intro n m f G H T ψ P θ S z ok
  obtain ⟨_,_,_,_,_,_,_,big,le,_⟩ := ok
  exact False.elim (large (Nat.le_trans big le))

theorem stages (alpha : Alphabet K h W) (pm : 0 < M)
    (time : Timing (ceilLog K) M c h) (I : Dictionary a a) :
    ∃ J, Preserves I J ∧ Staged K M W V I J ∧ Costs K (clock h + first h) I J := by
  obtain ⟨J,keep,solve,cost⟩ :=
    alternating alpha (Successive.raise (base (ceilLog K) M c) I)
  refine ⟨J,Successive.trans (Successive.preserves time.pos I) keep,?_,
    (raised alpha.big time.pos time.price I).trans cost⟩
  intro n m f d G H inst T ψ P θ S z ok
  have err := (ok.ready pm).errors (ceilLog_spec K).1 time
  rcases ok.family with ⟨big,gen,l,A,Y,alt,list,raw⟩|⟨gen,det,model⟩
  · exact Or.inl (solve n m f G H T ψ P θ S z
      ⟨ok.fit,gen,err,d,l,A,Y,big,ok.bound,alt,list,raw⟩)
  exact Or.inr ⟨gen,det,keep _ _ _ _ (AltLoops.normal z.action (Triples.normal z.coord)) err,
    model⟩

end

section
open SWP.Successive (Alphabet clock)
variable {Φ : Bands.Fields} {ord : Fin b → Nat} {V : ∀ i, FinGroup (ord i)}

/-! ## A common update chosen before testing the group and point-order inputs -/

def ExtendsAll (K M : Nat) (W : Dictionary a r) {b : Nat} {ord : Fin b → Nat}
    (V : ∀ i, FinGroup (ord i)) (I B : Dictionary a a) :=
  ∀ n m f d (G : FinGroup n) (H : Fin n → Prop) [DecidablePred H] (T : FinGroup m)
    (ψ : Fin n → Fin m) (P : FinGroup f) (θ : Fin n → Fin f) (S : Fin a → Fin n)
    (z : Node G H T ψ P θ), Target K M d W V S I z → Succeeds T (reading ψ S) B

def coefficient (h : Nat) := clock h + first h + last h

theorem update (alpha : Alphabet K h W) (models : Models Φ K h V) (pm : 0 < M)
    (size : M ≤ K^h) (I : Dictionary a a) :
    ∃ B, Preserves I B ∧ ExtendsAll K M W V I B ∧ Costs K (coefficient h) I B := by
  have price := Nat.le_trans size (Successive.scale_le (ceilLog_spec K).1 _)
  obtain ⟨c,time⟩ := Successive.timing pm price
  obtain ⟨J,prior,stage,first⟩ := stages (V:=V) alpha pm time I
  obtain ⟨B,keep,solve,length⟩ := correction alpha.big alpha.letters models J
  refine ⟨B,Successive.trans prior keep,?_,first.trans (e:=last h) ?_⟩
  · intro n m f d G H inst T ψ P θ S z ok
    rcases stage n m f d G H T ψ P θ S z ok with success|allowed
    · exact keep.success success
    exact solve n m f G H T ψ P θ S z allowed
  exact fun u hu => ⟨_,length _ hu,last_bound alpha.big h u⟩

end

section
open SWP.OrbitBudget (Fee Different)
open SWP.ModelBounds (ListInput Second AltFamily)
open SWP.Degree (DegreeInput OrderInput)
open SWP.Successive (Alphabet)
variable {Φ : Bands.Fields} {F : Degree.Family} {Alt : AltFamily}

/-! ## Lemma 6.30. One final update for both families -/

theorem models {E : Nat} (names : ListInput F Alt f E) (degree : DegreeInput F u)
    (orders : OrderInput F c) (linear : Bands.ClassicalModels F Φ) (big : 2 ≤ K)
    (Z : Fin b → Fee) (fit : ∀ i, (Z i).degree ≤ K)
    (distinct : ∀ i j, i ≠ j → Different (Z i).model (Z j).model)
    (family : ∀ i, Second Alt (Z i).model) (two : ∀ i, Readout.Two (Z i).model.group)
    (ore : ∀ i, Mixed.Ore (Z i).model.group) (h : Nat) :
    Models Φ K (Bands.exponent h f E u c) (fun i => (Z i).model.group) := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
  have many := ModelBounds.models names degree big Z fit distinct
  have few : u+1+(u+1)+f ≤ Bands.exponent h f E u c :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  exact ⟨Nat.le_trans many (Nat.pow_le_pow_right pos few),fun i => (Z i).model.simple,two,ore,
    fun i => (Bands.eligible names degree orders linear big _ (fit i) (family i)).weaken
      pos (Nat.le_add_left _ _)⟩

/-- The factor depends only on the polynomial and classification constants.
The correction is simultaneous across all admissible nodes. The point
condition is tested on the original errors, before either loop correction. -/
theorem final_update (names : ∃ f E, ListInput F Alt f E) (degree : ∃ u, DegreeInput F u)
    (orders : ∃ c, OrderInput F c) (linear : Bands.ClassicalModels F Φ)
    (two : ∀ z : Schedule.Model, Readout.Two z.group)
    (ore : ∀ z : Schedule.Model, Mixed.Ore z.group) (h : Nat) :
    ∃ C, ∀ K M a r b, 0 < M → M ≤ K^h → ∀ W : Dictionary a r, Alphabet K h W →
      ∀ Z : Fin b → Fee, (∀ i, (Z i).degree ≤ K) →
      (∀ i j, i ≠ j → Different (Z i).model (Z j).model) →
      (∀ i, Second Alt (Z i).model) →
      ∀ I : Dictionary a a, ∃ B : Dictionary a a,
        Preserves I B ∧ ExtendsAll K M W (fun i => (Z i).model.group) I B ∧
        ∀ u, Small I u → ∃ v, Small B v ∧ v+1 ≤ 2^(C*(ceilLog K*ceilLog K))*(u+1) := by
  obtain ⟨f,E,na⟩ := names
  obtain ⟨u,deg⟩ := degree
  obtain ⟨c,ord⟩ := orders
  refine ⟨coefficient (Bands.exponent h f E u c),?_⟩
  intro K M a r b pm size W alpha Z fit distinct family I
  have md := models na deg ord linear alpha.big Z fit distinct family
    (fun i => two _) (fun i => ore _) h
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < 2) alpha.big
  have width : h ≤ Bands.exponent h f E u c :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have le := Nat.pow_le_pow_right pos width
  exact update ⟨alpha.big,Nat.le_trans alpha.letters le,Nat.le_trans alpha.words le,
    alpha.embedded⟩ md pm (Nat.le_trans size le) I

end

end SWP.FinalUpdate
