import SWP.S03GroupWords.Classical.SimultaneousLinear

/-! # Linear maps in coordinates -/

namespace SWP.LinearSeries
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat combine unit eye)
open SWP.Rank (Rows mv zeros)
variable {E : Type} [Field E] {a b c d e n : Nat}

section

def Linear (f : Vec E a → Vec E b) :=
  ∀ s x y, f (combine s x y) = combine s (f x) (f y)

theorem Linear.id : Linear (fun x : Vec E a => x) := fun _ _ _ => rfl

theorem Linear.mv (M : Rows E a b) : Linear (Rank.mv M) :=
  fun s x y => funext (Rank.mv_linear M s x y)

variable {f : Vec E a → Vec E b} {g : Vec E b → Vec E c}

theorem Linear.comp (u : Linear g) (v : Linear f) : Linear (fun x => g (f x)) := by
  intro s x y
  exact (congrArg g (v s x y)).trans (u s _ _)

theorem Linear.zero (h : Linear f) : f (zeros E a) = zeros E b := by
  have z : combine (1 : E) (zeros E a) (zeros E a) = zeros E a := by
    funext i
    rw [combine,zeros,one_mul,add_zero]
  funext i
  have e := congrFun (h 1 (zeros E a) (zeros E a)) i
  rw [z,combine,one_mul] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

theorem Linear.weighted (h : Linear f) (v : Fin c → Vec E a) (w : Vec E c) :
    f (Rank.weighted v w) = Rank.weighted (fun i => f (v i)) w := by
  induction c with
  | zero => exact h.zero
  | succ c ih =>
    exact (h (w (Rank.first c)) (v (Rank.first c))
      (Rank.weighted (fun i => v i.succ) (Rank.tail w))).trans
      (congrArg (combine _ _) (ih _ _))

def matrix (f : Vec E a → Vec E b) : Rows E b a := fun i j => f (unit j) i

theorem Linear.eval (h : Linear f) (x : Vec E a) : Rank.mv (matrix f) x = f x := by
  have z : Rank.weighted (unit (R:=E) (d:=a)) x = x := by
    funext i
    exact (Rank.weighted_mv unit x i).trans ((Pairing.dot_congr (fun j => Pairing.eye_at j i) (fun _ => rfl)).trans (Rank.mv_eye x i))
  have e := h.weighted (unit (R:=E) (d:=a)) x
  rw [z] at e
  exact (funext (Rank.weighted_mv _ x)).symm.trans e.symm

theorem Linear.dimension [DecidableEq E] (h : Linear f)
    (inj : ∀ x y, f x = f y → x = y) : a ≤ b := by
  apply Rank.Independent.bound (M:=matrix f)
  intro x z
  have e : x = zeros E a := inj _ _ ((h.eval _).symm.trans ((funext z).trans h.zero.symm))
  exact fun i => congrFun e i

/-- A change of coordinates, with both directions available. -/
structure Change (E : Type) [Field E] (a b : Nat) where
  toOld : Vec E a → Vec E b
  toNew : Vec E b → Vec E a
  forward : Linear toOld
  left : ∀ x, toNew (toOld x) = x
  right : ∀ y, toOld (toNew y) = y

namespace Change

variable (U : Change E a b)

theorem inj (x y) (eq : U.toOld x = U.toOld y) : x = y :=
  (U.left _).symm.trans ((congrArg U.toNew eq).trans (U.left _))

theorem backward : Linear U.toNew := by
  intro s x y
  apply U.inj
  rw [U.forward s,U.right,U.right,U.right]

include U in
theorem size [DecidableEq E] : a = b :=
  Nat.le_antisymm (U.forward.dimension U.inj)
    (U.backward.dimension (fun _ _ e => (U.right _).symm.trans
      ((congrArg U.toOld e).trans (U.right _))))

def refl (E : Type) [Field E] (d : Nat) : Change E d d :=
  ⟨id,id,Linear.id,fun _ => rfl,fun _ => rfl⟩

def thenChange (A : Change E b c) : Change E a c where
  toOld x := A.toOld (U.toOld x)
  toNew z := U.toNew (A.toNew z)
  forward := A.forward.comp U.forward
  left x := by rw [A.left,U.left]
  right z := by rw [U.right,A.right]

end Change

end

/-! ## Splitting a vector into consecutive ranges -/

def pair (x : Vec E a) (y : Vec E b) : Vec E (a+b) :=
  Fin.addCases (motive:=fun _ => E) x y

def front (z : Vec E (a+b)) : Vec E a := fun i => z (i.castAdd b)
def back (z : Vec E (a+b)) : Vec E b := fun i => z (i.natAdd a)

omit [Field E] in
@[simp] theorem front_pair (x : Vec E a) (y : Vec E b) : front (pair x y) = x :=
  funext fun i => Fin.addCases_left (motive:=fun _ => E) i

omit [Field E] in
@[simp] theorem back_pair (x : Vec E a) (y : Vec E b) : back (pair x y) = y :=
  funext fun i => Fin.addCases_right (motive:=fun _ => E) i

omit [Field E] in
theorem parts {x y : Vec E (a+b)} (p : front x = front y) (q : back x = back y) : x = y :=
  funext (Fin.addCases (motive:=fun i => x i = y i) (congrFun p) (congrFun q))

omit [Field E] in
@[simp] theorem pair_parts (x : Vec E (a+b)) : pair (front x) (back x) = x :=
  parts (front_pair _ _) (back_pair _ _)

theorem linear_front : Linear (front (E:=E) (a:=a) (b:=b)) := fun _ _ _ => rfl
theorem linear_back : Linear (back (E:=E) (a:=a) (b:=b)) := fun _ _ _ => rfl

theorem pair_combine (s : E) (x u : Vec E a) (y v : Vec E b) :
    pair (combine s x u) (combine s y v) = combine s (pair x y) (pair u v) := by
  apply parts
  · rw [linear_front s,front_pair,front_pair,front_pair]
  rw [linear_back s,back_pair,back_pair,back_pair]

theorem combine_zeros (s : E) : combine s (zeros E a) (zeros E a) = zeros E a :=
  funext fun _ => (congrArg (· + (0:E)) (mul_zero s)).trans (add_zero _)

theorem zero_head (x : Vec E a) : combine 1 (zeros E a) x = x :=
  funext fun _ => (congrArg (· + _) (mul_zero _)).trans (zero_add _)

theorem zero_tail (x : Vec E a) : combine 1 x (zeros E a) = x :=
  funext fun _ => (add_zero _).trans (one_mul _)

def inject (b : Nat) (x : Vec E a) := pair x (zeros E b)
def lift (a : Nat) (y : Vec E b) := pair (zeros E a) y

theorem linear_inject (b : Nat) : Linear (inject (E:=E) (a:=a) b) := by
  intro s x y
  unfold inject
  rw [← pair_combine,combine_zeros]

theorem linear_lift (a : Nat) : Linear (lift (E:=E) (b:=b) a) := by
  intro s x y
  unfold lift
  rw [← pair_combine,combine_zeros]

theorem decompose (z : Vec E (a+b)) :
    combine 1 (inject b (front z)) (lift a (back z)) = z := by
  rw [inject,lift,← pair_combine,zero_tail,zero_head,pair_parts]

theorem unit_front (i : Fin a) : unit (R:=E) (i.castAdd b) = inject b (unit i) := by
  apply parts
  · rw [inject,front_pair]
    funext j
    exact (SimultaneousLinear.unit_offset (k:=0) (by simp) (by simp)).symm
  rw [inject,back_pair]
  funext j
  exact Pairing.unit_ne (by intro e; have := congrArg Fin.val e; simp at this; omega)

theorem unit_back (j : Fin b) : unit (R:=E) (j.natAdd a) = lift a (unit j) := by
  apply parts
  · rw [lift,front_pair]
    funext i
    exact Pairing.unit_ne (by intro e; have := congrArg Fin.val e; simp at this; omega)
  rw [lift,back_pair]
  funext i
  exact (SimultaneousLinear.unit_offset (k:=a) rfl rfl).symm

section

/-! ## Extending a basis without changing its initial columns -/

theorem inj_matrix {M : Rows E d a} (ind : Rank.Independent M)
    (x y) (e : mv M x = mv M y) : x = y := by
  have z := ind (Rank.sub x y) (fun i => (Rank.mv_sub _ _ _ i).trans
    (Rank.sub_zero.mpr (congrFun e i)))
  exact funext (fun i => Rank.sub_zero.mp (z i))

theorem indep_matrix {f : Vec E a → Vec E d} (h : Linear f) (inj : ∀ x y, f x = f y → x = y) :
    Rank.Independent (matrix f) := by
  intro x z
  exact fun i => congrFun (inj _ _ ((h.eval _).symm.trans ((funext z).trans h.zero.symm))) i

private def shift (z : Vec E (a+(b+1))) : Vec E ((a+b)+1) :=
  Rank.cons (back z (Rank.first b)) (pair (front z) (Rank.tail (back z)))

private theorem shift_linear : Linear (shift (a:=a) (b:=b) (E:=E)) := by
  intro s x y
  apply funext
  apply Rank.cons_eq
  · rfl
  exact congrFun (pair_combine s (front x) (front y) (Rank.tail (back x)) (Rank.tail (back y)))

omit [Field E] in
private theorem shift_inj (x y : Vec E (a+(b+1))) (h : shift x = shift y) : x = y := by
  have t : pair (front x) (Rank.tail (back x)) = pair (front y) (Rank.tail (back y)) :=
    congrArg Rank.tail h
  apply parts
  · simpa only [front_pair] using congrArg front t
  apply funext
  apply Rank.cons_eq
  · exact congrFun h (Rank.first _)
  have z := congrArg back t
  rw [back_pair,back_pair] at z
  exact congrFun z

variable [DecidableEq E]

/-- Add a new independent vector after the prescribed initial columns. -/
private theorem complete_aux (F : Rows E d a) (l : Nat)
    (f : Vec E (a+b) → Vec E d) (lin : Linear f) (inj : ∀ x y, f x = f y → x = y)
    (ok : ∀ x, f (inject b x) = mv F x) (bound : d ≤ a+b+l) :
    ∃ c, a+c = d ∧ ∃ U : Change E (a+c) d, ∀ x, U.toOld (inject c x) = mv F x := by
  classical
  induction l generalizing b with
  | _ =>
    by_cases surj : ∀ y, ∃ x, f x = y
    · let U : Change E (a+b) d := ⟨f,fun y => Classical.choose (surj y),lin,
        fun x => inj _ _ (Classical.choose_spec (surj (f x))),fun y => Classical.choose_spec (surj y)⟩
      exact ⟨b,U.size,U,ok⟩
    obtain ⟨v,ne⟩ := Classical.not_forall.mp surj
    have out : ¬ Rank.Range (matrix f) v := by
      rintro ⟨x,h⟩
      exact ne ⟨x,(lin.eval _).symm.trans (funext h)⟩
    have ind := Restriction.extend_indep (indep_matrix lin inj) out
    first
    | have h := ind.bound
      omega
    | rename_i l ih
      let N := Restriction.extend v (matrix f)
      refine ih (b:=b+1) (fun z => mv N (shift z)) ((Linear.mv _).comp shift_linear)
        (fun _ _ e => shift_inj _ _ (inj_matrix ind _ _ e)) ?_ (by omega)
      intro x
      funext i
      dsimp only [N,shift,inject]
      rw [Restriction.extend_at,front_pair,back_pair]
      change v i * 0 + mv (matrix f) (inject b x) i = _
      rw [mul_zero,zero_add,lin.eval,ok]

theorem complete {F : Rows E d a} (ind : Rank.Independent F) :
    ∃ c, a+c = d ∧ ∃ U : Change E (a+c) d, ∀ x, U.toOld (inject c x) = mv F x := by
  refine complete_aux F d (b:=0) (fun x => mv F (front x)) ((Linear.mv _).comp linear_front)
    (fun x y e => parts (inj_matrix ind _ _ e) (funext fun i => i.elim0)) ?_ (by omega)
  exact fun x => congrArg _ (front_pair x _)

end

section

/-! ## A proper invariant subspace gives a nontrivial block decomposition -/

namespace Change

variable (U : Change E a d)

def transform (M : Mat E d) : Mat E a :=
  matrix (fun v => U.toNew (mv M (U.toOld v)))

theorem eval (M : Mat E d) (v) : mv (U.transform M) v = U.toNew (mv M (U.toOld v)) :=
  (U.backward.comp ((Linear.mv M).comp U.forward)).eval v

theorem action (M : Mat E d) (v) : U.toOld (mv (U.transform M) v) = mv M (U.toOld v) := by
  rw [U.eval,U.right]

theorem id_matrix (M : Mat E a) : (refl E a).transform M = M := by
  funext i j
  exact Rank.mv_unit M j i

theorem iterated (D : Change E c a) (M : Mat E d) :
    (D.thenChange U).transform M = D.transform (U.transform M) := by
  funext i j
  apply Eq.trans (Rank.mv_unit _ _ _).symm
  rw [(D.thenChange U).eval,← Rank.mv_unit (D.transform (U.transform M)) j i,D.eval,U.eval]
  rfl

end Change

/-- The initial span is stable under the represented matrix. -/
def Upper (a b : Nat) (M : Mat E (a+b)) :=
  ∀ x, back (mv M (inject b x)) = zeros E b

def firstBlock (a b : Nat) (M : Mat E (a+b)) :=
  matrix (fun x => front (mv M (inject b x)))

def lastBlock (a b : Nat) (M : Mat E (a+b)) :=
  matrix (fun y => back (mv M (lift a y)))

variable {M : Mat E (a+b)}

theorem first_action (h : Upper a b M) (x) :
    mv M (inject b x) = inject b (mv (firstBlock a b M) x) := by
  apply parts
  · rw [inject,inject,front_pair]
    exact ((linear_front.comp ((Linear.mv M).comp (linear_inject b))).eval x).symm
  rw [inject,inject,back_pair]
  exact h x

theorem last_action (h : Upper a b M) (z) :
    back (mv M z) = mv (lastBlock a b M) (back z) := by
  have eq := congrArg (fun x => back (mv M x)) (decompose z)
  rw [Linear.mv M 1,linear_back 1,h,zero_head] at eq
  exact eq.symm.trans ((linear_back.comp ((Linear.mv M).comp (linear_lift a))).eval _).symm

theorem split [DecidableEq E] {L : Fin n → Mat E d} {A : Fin n → Prop}
    (p : ¬Restriction.Irreducible L A) :
    ∃ a b, 0 < a ∧ 0 < b ∧ a+b = d ∧ ∃ U : Change E (a+b) d,
      ∀ g, A g → Upper a b (U.transform (L g)) := by
  classical
  apply Classical.byContradiction
  intro no
  apply p
  intro V modV live z outside
  apply Restriction.basis modV.toSubspace (Restriction.capacity V)
  intro a F _ basis
  have large : 0 < a := by
    obtain ⟨x,h,nz⟩ := live
    obtain ⟨v,hv⟩ := (basis.span x).mp h
    apply Nat.lt_of_not_ge
    intro e
    have f : v = zeros E a := funext (fun i => (Nat.not_lt_of_ge e
      (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)).elim)
    subst v
    exact nz fun i => (hv i).symm.trans (Rank.mv_zeros _ i)
  obtain ⟨b,size,U,ok⟩ := complete basis.indep
  have mem (v) : V (U.toOld v) ↔ back v = zeros E b := by
    rw [basis.span]
    constructor
    · rintro ⟨x,h⟩
      have e := U.inj _ _ ((ok x).trans (funext h))
      rw [← e,inject,back_pair]
    intro h
    refine ⟨front v,?_⟩
    have e : inject b (front v) = v := by rw [inject,← h,pair_parts]
    exact congrFun ((ok _).symm.trans (congrArg U.toOld e))
  have more : 0 < b := by
    apply Nat.lt_of_not_ge
    intro le
    apply outside
    rw [← U.right z,mem]
    exact funext fun i => (Nat.not_lt_of_ge le
      (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)).elim
  refine no ⟨a,b,large,more,size,U,?_⟩
  intro g hg x
  apply (mem _).mp
  rw [U.action]
  exact modV.stable hg ((mem _).mpr (back_pair _ _))

end

section
open SWP.Pairing (Ambient)
open SWP.Constituent (Quot Acts)
variable {r : Nat} {Z : FinGroup n} {H : Ambient Z E r e}

/-! ## Transporting actions to the invariant subspace and quotient -/

/-- Change of coordinates in the range of a subquotient. -/
def pull (W : Quot H d) (U : Change E a d) : Quot H a where
  rel u x := W.rel u (U.toOld x)
  onto x := W.onto _
  respect s h := W.respect s h
  single h k := congrFun (U.inj _ _ (funext (W.single h k)))
  zero := by rw [U.forward.zero]; exact W.zero
  add s h k := by rw [U.forward s]; exact W.add s h k
  equiv {u x} h := by
    rw [show mv (eye E a) x = x from funext (Rank.mv_eye _)]
    exact W.respect (H.one u).symm h

theorem pull_action {W : Quot H d} {g} {M : Mat E d} (U : Change E a d) (p : Acts W g M) :
    Acts (pull W U) g (U.transform M) := by
  intro u x h
  change W.rel _ (U.toOld _)
  rw [U.action]
  exact p _ _ h

variable (W : Quot H (a+b))

/-- A subquotient restricted to its initial invariant span. -/
def initial : Quot H a where
  rel u x := W.rel u (inject b x)
  onto x := W.onto _
  respect s h := W.respect s h
  single {u x y} h k := by
    have e := congrArg (front (a:=a) (b:=b)) (funext (W.single h k))
    rw [inject,inject,front_pair,front_pair] at e
    exact congrFun e
  zero := by rw [(linear_inject b).zero]; exact W.zero
  add s h k := by rw [linear_inject b s]; exact W.add s h k
  equiv {u x} h := by
    rw [show mv (eye E a) x = x from funext (Rank.mv_eye _)]
    exact W.respect (H.one u).symm h

/-- The remaining coordinates give the quotient by the initial span. -/
def finalBlock : Quot H b where
  rel u y := ∃ v, W.rel u v ∧ back v = y
  onto y := by
    obtain ⟨u,h⟩ := W.onto (lift a y)
    exact ⟨u,_,h,back_pair _ _⟩
  respect s h := by
    obtain ⟨v,h,k⟩ := h
    exact ⟨v,W.respect s h,k⟩
  single h k := by
    obtain ⟨v,h,rfl⟩ := h
    obtain ⟨w,k,rfl⟩ := k
    exact congrFun (congrArg back (funext (W.single h k)))
  zero := ⟨_,W.zero,rfl⟩
  add s h k := by
    obtain ⟨v,h,rfl⟩ := h
    obtain ⟨w,k,rfl⟩ := k
    exact ⟨_,W.add s h k,rfl⟩
  equiv {u x} h := by
    obtain ⟨v,h,rfl⟩ := h
    exact ⟨_,W.respect (H.one u).symm h,(funext (Rank.mv_eye _)).symm⟩

variable {W} {g : Fin n} {M : Mat E (a+b)}

theorem initial_action (p : Acts W g M) (h : Upper a b M) :
    Acts (initial W) g (firstBlock a b M) := by
  intro u x z
  have e := p _ (inject b x) z
  rw [first_action h] at e
  exact e

theorem final_action (p : Acts W g M) (h : Upper a b M) :
    Acts (finalBlock W) g (lastBlock a b M) := by
  rintro u _ ⟨v,r,rfl⟩
  exact ⟨_,p _ _ r,last_action h v⟩

end

section

/-! ## Changing bases independently in both diagonal blocks -/

namespace Change

variable (U : Change E a a) (V : Change E b b)

def sum : Change E (a+b) (a+b) where
  toOld z := pair (U.toOld (front z)) (V.toOld (back z))
  toNew z := pair (U.toNew (front z)) (V.toNew (back z))
  forward s x y := by
    dsimp only
    rw [linear_front s,linear_back s,U.forward s,V.forward s,pair_combine]
  left z := by rw [front_pair,back_pair,U.left,V.left,pair_parts]
  right z := by rw [front_pair,back_pair,U.right,V.right,pair_parts]

variable {M : Mat E (a+b)}

theorem on_first (x : Vec E a) :
    (U.sum V).toOld (inject b x) = inject b (U.toOld x) := by
  simp only [sum,inject,front_pair,back_pair,V.forward.zero]

theorem on_last (x : Vec E (a+b)) :
    back ((U.sum V).toOld x) = V.toOld (back x) :=
  back_pair _ _

theorem first_column (h : Upper a b M) (j : Fin a) :
    mv ((U.sum V).transform M) (unit (j.castAdd b)) =
      inject b (mv (U.transform (firstBlock a b M)) (unit j)) := by
  apply (U.sum V).inj
  rw [Change.action,unit_front,U.on_first,first_action h,U.on_first,Change.action]

theorem last_column (h : Upper a b M) (j : Fin b) :
    back (mv ((U.sum V).transform M) (unit (j.natAdd a))) =
      mv (V.transform (lastBlock a b M)) (unit j) := by
  apply V.inj
  rw [← U.on_last V,Change.action,last_action h,U.on_last V,Change.action,unit_back,
    lift,back_pair]

theorem first_entry (h : Upper a b M) (i j : Fin a) :
    (U.sum V).transform M (i.castAdd b) (j.castAdd b) =
      U.transform (firstBlock a b M) i j := by
  rw [← Rank.mv_unit ((U.sum V).transform M),U.first_column V h]
  exact (congrFun (front_pair _ _) i).trans (Rank.mv_unit _ _ _)

theorem last_entry (h : Upper a b M) (i j : Fin b) :
    (U.sum V).transform M (i.natAdd a) (j.natAdd a) =
      V.transform (lastBlock a b M) i j := by
  rw [← Rank.mv_unit ((U.sum V).transform M)]
  exact (congrFun (U.last_column V h j) i).trans (Rank.mv_unit _ _ _)

theorem lower_entry (h : Upper a b M) (i : Fin b) (j : Fin a) :
    (U.sum V).transform M (i.natAdd a) (j.castAdd b) = 0 := by
  rw [← Rank.mv_unit ((U.sum V).transform M),U.first_column V h]
  exact congrFun (back_pair _ (zeros E b)) i

end Change

end

end SWP.LinearSeries
