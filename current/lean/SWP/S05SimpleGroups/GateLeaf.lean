import SWP.S05SimpleGroups.Enlarge
import SWP.S05SimpleGroups.ErrorBounds
import SWP.S05SimpleGroups.PowerHit

/-! # The two families of table inputs -/

namespace SWP.Gate
open SWP.PositiveWalk SWP.Sampling SWP.Counting
open SWP.Affine (gp gp_one)
open SWP.PowerHit (exponent Hit)
open SWP.Extract (pack)
open SWP.KernelTests (comm Hom)
variable {n m l b a r s k t Q f u v h : Nat} {G : FinGroup n} {F : FinGroup m} {x y z : Fin m}
  {X : Fin l → Fin n} {Y : Fin a → SignedWord l} {T : Fin m → SignedWord l} {ord : Fin b → Nat}
  {M : ∀ i, FinGroup (ord i)}

/-- Only exponents fixing the distinguished entry are used. -/
def power (F : FinGroup m) (z : Fin m) (i : Fin (Q+1)) : Nat :=
  if gp F z (exponent i) = z then exponent i else 1

theorem fixed (F : FinGroup m) (z : Fin m) (i : Fin (Q+1)) : gp F z (power F z i) = z := by
  unfold power
  split
  · assumption
  · exact gp_one _ _

theorem small (F : FinGroup m) (z : Fin m) (i : Fin (Q+1)) : power F z i ≤ 6*Q+1 := by
  unfold power
  split
  · exact PowerHit.power_cost i
  · exact Nat.succ_le_succ (Nat.zero_le _)

structure Family (F : FinGroup m) (z : Fin m) {ord : Fin b → Nat}
    (M : ∀ i, FinGroup (ord i)) (Q : Nat) : Prop where
  pos : 0 < Q
  few : b ≤ Q
  size : ∀ i, ord i ≤ 2^(Q*Q)
  hit : ∀ i, ∃ j : Fin (Q+1), ord i ≤ 60*Q*coreCard (Hit (M i) (power F z j))

theorem order_family (F : FinGroup m) (z : Fin m) (pos : 0 < Q) (few : b ≤ Q)
    (size : ∀ i, ord i ≤ Q) : Family F z M Q := by
  refine ⟨pos,few,fun i => ?_,fun i => ?_⟩
  · exact Nat.le_trans (size i) (Nat.le_trans (Nat.le_mul_of_pos_right _ pos)
      (Nat.le_of_lt Nat.lt_two_pow_self))
  · let j : Fin (Q+1) := ⟨0,Nat.succ_pos _⟩
    refine ⟨j,Nat.le_trans (size i) (Nat.le_trans
      (Nat.le_mul_of_pos_left Q (by decide : 0 < 60)) (Nat.le_mul_of_pos_right _ ?_))⟩
    exact card_pos (P:=Hit (M i) (power F z j)) (i:=(M i).one) (Mixed.gp_unit _ _)

theorem alternating_size {d : Nat} {A : Support.Action G d}
    (alt : Pure.Alternating A) (le : d ≤ Q) : n ≤ 2^(Q*Q) := by
  let V : Extract.Cell n := ⟨fun _ => True,fun _ => isTrue trivial⟩
  have e : V.size = n := card_full (P:=V.has) (fun _ => True.intro)
  have num : n ≤ d^d := Nat.le_trans (Nat.le_of_eq e.symm)
    (Gain.tuples V A.act (fun i j _ _ => alt.faithful i j))
  have lp := Nat.le_trans num (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) d)
  rw [← Nat.pow_mul] at lp
  exact Nat.le_trans lp (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul le le))

theorem natural_family (fix : gp F z 3 = F.one) (pos : 0 < Q) (few : b ≤ Q)
    (model : ∀ i, ∃ d, 5 ≤ d ∧ d ≤ Q ∧ ∃ A : Support.Action (M i) d, Pure.Alternating A) :
    Family F z M Q := by
  refine ⟨pos,few,fun i => ?_,fun i => ?_⟩
  · obtain ⟨_,_,le,_,alt⟩ := model i
    exact alternating_size alt le
  · obtain ⟨d,big,le,_,alt⟩ := model i
    obtain ⟨j,_,_,hit⟩ := PowerHit.good_choice big alt le
    refine ⟨j,?_⟩
    rw [power,ite_eq_left (PowerHit.fixes fix j)]
    exact Nat.le_trans hit (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))

section
open Enlarge (front)
open CosetWords (Covers UnitSub Whole)

/-! ## Simultaneous corrections depend on one extra group value -/

def Request (F : FinGroup m) (z : Fin m) (Q : Nat) (G : FinGroup n)
    (v : Fin (r+1) → Fin n) (w : PositiveWord r) : Prop :=
  SignedDiameterLe G (front v) (4*Q) →
  ∃ j : Fin (Q+1), Hit G (power F z j) (G.mul (v (Fin.last r)) (evalPositive G (front v) w))

def decision (G : FinGroup n) (S : Fin r → Fin n) (d : Nat) :
    Decidable (SignedDiameterLe G S d) := by
  letI : DecidablePred (@Whole n) := fun _ => isTrue trivial
  letI : DecidablePred (UnitSub G) := fun i => decEq i G.one
  letI := CosetWords.coversDecision G Whole (UnitSub G) S d
  exact decidable_of_iff (Covers G Whole (UnitSub G) S d) (by
    constructor
    · intro h g
      obtain ⟨w,l,v⟩ := h g trivial
      exact ⟨w,l,((CosetWords.same_unit _ _ _).mp v).symm⟩
    · intro h g _
      obtain ⟨w,l,v⟩ := h g
      exact ⟨w,l,(CosetWords.same_unit _ _ _).mpr v.symm⟩)

theorem request (fam : Family F z M Q) (i : Fin b) (v : Fin (r+1) → Fin (ord i)) :
    Enlarge.Request (Q*Q) (4*Q) (60*Q) (Request F z Q (M i) v) := by
  let _ := decision (M i) (front v) (4*Q)
  by_cases dia : SignedDiameterLe (M i) (front v) (4*Q)
  · obtain ⟨j,hj⟩ := fam.hit i
    let E := fun x => Hit (M i) (power F z j) ((M i).mul (v (Fin.last r)) x)
    have eq := card_reindex (P:=Hit (M i) (power F z j)) (Q:=E)
      (mulLeftBij (M i) (v (Fin.last r))) (fun _ => Iff.rfl)
    rw [eq] at hj
    exact .inr ⟨_,M i,front v,E,inferInstance,fam.size i,dia,hj,fun _ h _ => ⟨j,h⟩⟩
  exact .inl (fun _ h => (dia h).elim)

theorem req_ext (F : FinGroup m) (z : Fin m) (Q : Nat) (G : FinGroup n)
    (v u : Fin (r+1) → Fin n) (e : ∀ i, v i = u i) (w : PositiveWord r) :
    Request F z Q G v w → Request F z Q G u w := by
  intro hv dia
  have eq : ∀ i, front v i = front u i := fun i => e _
  have h := hv (fun g => by
    obtain ⟨p,l,hp⟩ := dia g
    exact ⟨p,l,(Enlarge.same G eq p).trans hp⟩)
  rw [e,Enlarge.equivalent G eq w] at h
  exact h

end

/-! ## One list of walks for every isomorphic copy of every model -/

def Modelled {ord : Fin b → Nat} (M : ∀ i, FinGroup (ord i)) (G : FinGroup n) : Prop :=
  ∃ i, ∃ π : Fin n → Fin (ord i), SimpleQuotients.Epi G (M i) π ∧ ∀ x y, π x = π y → x = y

theorem itself (M : ∀ i, FinGroup (ord i)) (i : Fin b) : Modelled M (M i) :=
  ⟨i,id,⟨fun _ _ => rfl,fun g => ⟨g,rfl⟩⟩,fun _ _ h => h⟩

def bits (r Q : Nat) := Q+(Q*Q)*(r+1)
def walks (r Q : Nat) := 2*(60*Q)*(bits r Q+1)
def limit (r Q : Nat) := Enlarge.horizon r (Q*Q) (4*Q) (60*Q)

def Hits (F : FinGroup m) (z : Fin m) {ord : Fin b → Nat} (M : ∀ i, FinGroup (ord i))
    (Q : Nat) (xs : List (PositiveWord r)) : Prop :=
  ∀ n (G : FinGroup n), Modelled M G → ∀ S : Fin r → Fin n, SignedDiameterLe G S (4*Q) →
    ∀ x, ∃ w ∈ xs, ∃ j : Fin (Q+1), Hit G (power F z j) (G.mul x (evalPositive G S w))

theorem sample (fam : Family F z M Q) (r : Nat) :
    ∃ xs : List (PositiveWord r), xs.length = walks r Q ∧
      (∀ w ∈ xs, w.length ≤ limit r Q) ∧ Hits F z M Q xs := by
  have fit : b*(2^(Q*Q))^(r+1) ≤ 2^(bits r Q) := by
    rw [← Nat.pow_mul,bits,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_trans fam.few (Nat.le_of_lt Nat.lt_two_pow_self))
  obtain ⟨xs,len,cost,hit⟩ := Enlarge.together (fun i => (M i).one) fam.size
    (fun i => Request (r:=r) F z Q (M i)) fit (Nat.mul_pos (by decide) fam.pos)
    (Nat.mul_pos (by decide) fam.pos) (request fam) (fun i => req_ext _ _ _ _)
  refine ⟨xs,len,fun w h => Nat.le_of_lt (cost w h),?_⟩
  intro n G model S dia x
  obtain ⟨i,π,ep,inj⟩ := model
  let v := Coord.extend (fun i => π (S i)) (π x)
  obtain ⟨w,hw,ok⟩ := hit i v
  have eq : ∀ p, π (evalWord G S p) = evalWord (M i) (Enlarge.front v) p :=
    CosetWords.map_eval _ _ _ ep.map_mul _ _ (fun t => (Coord.extend_old (fun i => π (S i)) (π x) t).symm)
  obtain ⟨j,h⟩ := ok (by
    intro g
    obtain ⟨y,rfl⟩ := ep.onto g
    obtain ⟨p,l,hp⟩ := dia y
    exact ⟨p,l,(eq p).symm.trans (congrArg π hp)⟩)
  refine ⟨w,hw,j,inj _ _ ?_⟩
  have e := eq (positiveToSigned w)
  rw [evalPositive_asSigned,evalPositive_asSigned] at e
  rw [Segment.gp_map (G:=G) (J:=M i) ep.map_mul,ep.one,ep.map_mul,e]
  rw [show v (Fin.last r) = π x from Coord.extend_last _ _] at h
  exact h

section

/-! ## Multiplication defects and one equality -/

def val (G : FinGroup n) (X : Fin l → Fin n) (T : Fin a → SignedWord l) (i : Fin a) :=
  evalWord G X (T i)

def Faithful (F : FinGroup m) (G : FinGroup n) (t : Fin m → Fin n) : Prop :=
  Hom F G t ∧ ∀ i j, t i = t j → i = j

theorem zero {p : Fin m → Fin n} (simple : SimpleQuotients.NonabelianSimple F)
    (hom : Hom F G p) (bad : ¬ Faithful F G p) : ∀ i, p i = G.one := by
  apply simple.2 (fun i => p i = G.one) (CosetWords.kernel_normal F G p hom)
  rcases casesOf (fun i => p i = G.one ∧ i ≠ F.one) with h|no
  · exact h
  apply False.elim
  apply bad
  refine ⟨hom,fun i j eq => (SimpleQuotients.ratio_one F _ _).mp ?_⟩
  apply Decidable.byContradiction
  intro ne
  exact no (F.mul i (F.inv j)) ⟨by rw [hom,hom.inv,eq,G.mul_inv],ne⟩

def diff (p q : SignedWord l) : SignedWord l := p ++ CosetWords.inverse q

theorem diff_eval (G : FinGroup n) (X : Fin l → Fin n) (p q : SignedWord l) :
    evalWord G X (diff p q) = G.one ↔ evalWord G X p = evalWord G X q := by
  rw [diff,CosetWords.eval_append,CosetWords.eval_inverse]
  exact SimpleQuotients.ratio_one _ _ _

theorem diff_len (p q : SignedWord l) : (diff p q).length = p.length + q.length := by
  rw [diff,List.length_append,CosetWords.inverse_length]

def defects (F : FinGroup m) (T : Fin m → SignedWord l) (P : Gain.Pair m m) (i : Fin (m*m)) :=
  diff (T (P.left i) ++ T (P.right i)) (T (F.mul (P.left i) (P.right i)))

def errors (F : FinGroup m) (T : Fin m → SignedWord l) (P : Gain.Pair m m) (p q : SignedWord l) :=
  Coord.extend (defects F T P) (diff p q)

variable {P : Gain.Pair m m} {p q : SignedWord l}

theorem correct :
    (∀ i, val G X (errors F T P p q) i = G.one) ↔
      Hom F G (val G X T) ∧ evalWord G X p = evalWord G X q := by
  constructor
  · intro h
    refine ⟨fun i j => ?_,?_⟩
    · have e := h (pack i j).castSucc
      rw [val,errors,Coord.extend_old,defects,P.fst,P.snd] at e
      have u := (diff_eval _ _ _ _).mp e
      rw [CosetWords.eval_append] at u
      exact u.symm
    · have e := h (Fin.last _)
      rw [val,errors,Coord.extend_last] at e
      exact (diff_eval _ _ _ _).mp e
  · rintro ⟨hom,eq⟩ i
    rw [val,errors]
    rcases Coord.split i with rfl|⟨j,rfl⟩
    · rw [Coord.extend_last]
      exact (diff_eval _ _ _ _).mpr eq
    · rw [Coord.extend_old,defects]
      apply (diff_eval _ _ _ _).mpr
      rw [CosetWords.eval_append]
      exact (hom _ _).symm

theorem short (table : ∀ i, (T i).length ≤ t) (hp : p.length ≤ t) (hq : q.length ≤ t)
    (i : Fin (m*m+1)) : (errors F T P p q i).length ≤ t+t+t := by
  unfold errors
  rcases Coord.split i with rfl|⟨j,rfl⟩
  · rw [Coord.extend_last,diff_len]
    exact Nat.le_trans (Nat.add_le_add hp hq) (Nat.le_add_right _ _)
  · rw [Coord.extend_old,defects,diff_len,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (table _) (table _)) (table _)

end

/-! ## The value and length of a single correction -/

def times (p : SignedWord l) : Nat → SignedWord l
  | 0 => []
  | j+1 => times p j ++ p

theorem times_length (p : SignedWord l) (j : Nat) : (times p j).length = j*p.length := by
  induction j with
  | zero => rw [times,List.length_nil,Nat.zero_mul]
  | succ i ih => rw [times,List.length_append,ih,Nat.succ_mul]

theorem times_eval (G : FinGroup n) (X : Fin l → Fin n) (p : SignedWord l) (j : Nat) :
    evalWord G X (times p j) = gp G (evalWord G X p) j := by
  induction j with
  | zero => rfl
  | succ i ih => rw [times,CosetWords.eval_append,ih,gp]

def leaf (F : FinGroup m) (z : Fin m) (T : Fin m → SignedWord l) (U : Fin r → SignedWord l)
    (w : PositiveWord r) (j : Fin (Q+1)) :=
  times (T z ++ CosetWords.lift U (positiveToSigned w)) (power F z j)

theorem leaf_eval {U : Fin r → SignedWord l} {S : Fin r → Fin n}
    (e : ∀ i, evalWord G X (U i) = S i) (w : PositiveWord r) (j : Fin (Q+1)) :
    evalWord G X (leaf F z T U w j) =
    gp G (G.mul (val G X T z) (evalPositive G S w)) (power F z j) := by
  rw [leaf,times_eval,CosetWords.eval_append,CosetWords.lift_eval,
    Enlarge.same G (S:=fun i => evalWord G X (U i)) e,evalPositive_asSigned]
  rfl

theorem blank {S : Fin r → Fin n} (e : ∀ i, S i = G.one) (w : PositiveWord r) :
    evalPositive G S w = G.one := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [evalPositive,ih,e,G.one_mul]

def unitPrice (r Q : Nat) := (6*Q+1)*(1+limit r Q*13)

theorem leaf_length {U : Fin r → SignedWord l} (table : ∀ i, (T i).length ≤ t)
    (le : ∀ i, (U i).length ≤ 5*t+(t+t+t)+5*t) {w : PositiveWord r}
    (hw : w.length ≤ limit r Q) (j : Fin (Q+1)) :
    (leaf F z T U w j).length ≤ unitPrice r Q*t := by
  have eq : 5*t+(t+t+t)+5*t = 13*t := by
    rw [← Nat.two_mul,← Nat.succ_mul,← Nat.add_mul,← Nat.add_mul]
  have l := CosetWords.lift_length U le (positiveToSigned w)
  rw [positiveToSigned_length,eq] at l
  rw [leaf,times_length,List.length_append,unitPrice,Nat.mul_assoc,
    Nat.add_mul 1,Nat.one_mul,Nat.mul_assoc (limit r Q)]
  exact Nat.mul_le_mul (small _ _ _) (Nat.add_le_add (table _) (Nat.le_trans l
    (Nat.mul_le_mul_right _ hw)))

/-! ## All exponents paired with all sampled words -/

def grid {α β : Type} (f : α → Fin k → β) : List α → List β
  | [] => []
  | w::ws => (Catalog.points k).map (f w) ++ grid f ws

theorem grid_length {α β : Type} (f : α → Fin k → β) (xs : List α) :
    (grid f xs).length = xs.length*k := by
  induction xs with
  | nil => rw [grid,List.length_nil,List.length_nil,Nat.zero_mul]
  | cons w ws ih => rw [grid,List.length_append,List.length_map,
      catalog_points_length,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem grid_mem {α β : Type} {f : α → Fin k → β} {xs : List α} {v : β} :
    v ∈ grid f xs ↔ ∃ w ∈ xs, ∃ j, v = f w j := by
  induction xs with
  | nil =>
    constructor
    · intro h
      cases h
    · rintro ⟨_,h,_⟩
      cases h
  | cons w ws ih =>
    rw [grid]
    constructor
    · intro h
      rcases List.mem_append.mp h with a|a
      · obtain ⟨j,_,eq⟩ := Sweep.mem_map_cases a
        exact ⟨w,.head _,j,eq⟩
      · obtain ⟨w',h',rest⟩ := ih.mp a
        exact ⟨w',.tail _ h',rest⟩
    · rintro ⟨w',h,j,rfl⟩
      cases h with
      | head => exact Sampling.mem_append_left (Sweep.mem_map_of (Catalog.point j) (f _)) _
      | tail _ a => exact Sampling.mem_append_right _ (ih.mpr ⟨_,a,j,rfl⟩)

def cardinal (r Q : Nat) := walks r Q*(Q+1)

theorem cardinal_pos (r : Nat) (pos : 0 < Q) : 0 < cardinal r Q :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) pos))
    (Nat.succ_pos _)) (Nat.succ_pos _)

def Input {ord : Fin b → Nat} (M : ∀ i, FinGroup (ord i)) (Q : Nat)
    (Y : Fin a → SignedWord l) (G : FinGroup n) (X : Fin l → Fin n) :=
  Modelled M G ∧ Error.Setting G (val G X Y) Q

section

/-! ## The fixed collection of corrections before choosing an assignment -/

abbrev width (a m : Nat) := Error.count a (m*m+1)

structure Source (F : FinGroup m) {ord : Fin b → Nat} (M : ∀ i, FinGroup (ord i))
    (Q t : Nat) (Y : Fin a → SignedWord l) (T : Fin m → SignedWord l) : Prop where
  simple : SimpleQuotients.NonabelianSimple F
  anchor : ∃ z, z ≠ F.one ∧ Family F z M Q
  letters : ∀ i, (Y i).length ≤ t
  table : ∀ i, (T i).length ≤ t

variable {p q : SignedWord l}

theorem corrections (fam : Family F z M Q)
    (letters : ∀ i, (Y i).length ≤ t) (table : ∀ i, (T i).length ≤ t)
    (hp : p.length ≤ t) (hq : q.length ≤ t) :
    ∃ us : List (SignedWord l), us.length = cardinal (width a m) Q ∧
      (∀ u ∈ us, u.length ≤ unitPrice (width a m) Q*t) ∧
      ∀ n (G : FinGroup n) (X : Fin l → Fin n), Input M Q Y G X →
        (Hom F G (val G X T) ∧ evalWord G X p = evalWord G X q ∧
          ∀ u ∈ us, evalWord G X u = val G X T z) ∨
        (¬ (Hom F G (val G X T) ∧ evalWord G X p = evalWord G X q)) ∧
          ∃ u ∈ us, evalWord G X u = G.one := by
  obtain ⟨P⟩ := Gain.pairs m m
  obtain ⟨c⟩ := Error.catalogue a (m*m+1)
  let W := errors F T P p q
  let U := c.fill Y W
  obtain ⟨xs,len,cost,hit⟩ := sample fam (width a m)
  refine ⟨grid (leaf (Q:=Q) F z T U) xs,by rw [grid_length,len]; rfl,?_,?_⟩
  · intro u h
    obtain ⟨w,hw,j,rfl⟩ := grid_mem.mp h
    exact leaf_length table (c.price letters (short table hp hq)) (cost w hw) j
  intro n G X input
  let E := val G X W
  let S := c.values G (val G X Y) E
  have eq : ∀ i, evalWord G X (U i) = S i := c.evaluate G X Y W
  rcases casesOf (fun i => E i ≠ G.one) with live|no
  · obtain ⟨w,hw,j,h⟩ := hit n G input.1 S (c.diameter input.2 live) (val G X T z)
    obtain ⟨i,ne⟩ := live
    exact .inr ⟨fun ok => ne ((correct (P:=P)).mpr ok i),_,
      grid_mem.mpr ⟨w,hw,j,rfl⟩,(leaf_eval eq w j).trans h⟩
  · have unit : ∀ i, E i = G.one := fun i => Decidable.byContradiction (no i)
    obtain ⟨hom,e⟩ := (correct (G:=G) (X:=X) (F:=F) (T:=T) (P:=P) (p:=p) (q:=q)).mp unit
    refine .inl ⟨hom,e,?_⟩
    intro u h
    obtain ⟨w,hw,j,rfl⟩ := grid_mem.mp h
    have one : ∀ i, S i = G.one := by
      intro i
      rw [show S i = conjugate G _ (E (c.source i)) from rfl,unit,conjugate_identity]
    rw [leaf_eval eq,blank one,G.mul_one,← Segment.gp_map hom,fixed]

end

section
open KernelTests (combine budget leaves Depth Tree)

/-! ## Conjunction with a nonidentity value chosen at each node -/

theorem combine_cost {p q g : SignedWord l} (hp : p.length ≤ k*t)
    (hq : q.length ≤ k*t) (hg : g.length ≤ t) : (combine p q g).length ≤ (4*k+4)*t := by
  rw [← Coord.unit_cost,← KernelTests.times_nat]
  apply KernelTests.cost_combine KernelTests.nat_cost_laws
  · rw [Coord.unit_cost,KernelTests.times_nat]; exact hp
  · rw [Coord.unit_cost,KernelTests.times_nat]; exact hq
  · rw [Coord.unit_cost]; exact hg

theorem combine_on {p q : SignedWord l} (hom : Hom F G (val G X T))
    (hp : evalWord G X p = val G X T x) (hq : evalWord G X q = val G X T y)
    (σ : Fin m) : evalWord G X (combine p q (T σ)) =
      val G X T (comm F x (conjugate F σ y)) := by
  rw [KernelTests.eval_combine,hp,hq,hom.map_comm,hom.conj]
  rfl

theorem combine_off {p q : SignedWord l} (g : SignedWord l)
    (e : evalWord G X p = G.one ∨ evalWord G X q = G.one) :
    evalWord G X (combine p q g) = G.one := by
  rw [KernelTests.eval_combine]
  rcases e with h|h
  · rw [h]; exact Mixed.left_zero _ _
  · rw [h,conjugate_identity]; exact Mixed.right_zero _ _

def Root (F : FinGroup m) (T : Fin m → SignedWord l) (z : Fin m)
    (xs : List (SignedWord l)) (k : Nat) : Prop :=
  ∃ y, y ≠ F.one ∧ ∃ p : SignedWord l, p.length ≤ k ∧
    ∀ n (G : FinGroup n) (X : Fin l → Fin n),
      (Hom F G (val G X T) → (∀ w ∈ xs, evalWord G X w = val G X T z) →
        evalWord G X p = val G X T y) ∧
      ((∃ w ∈ xs, evalWord G X w = G.one) → evalWord G X p = G.one)

theorem tree (simple : SimpleQuotients.NonabelianSimple F) (live : z ≠ F.one)
    (table : ∀ i, (T i).length ≤ t) (s : KernelTests.Tree (SignedWord l)) (lo hi : Nat)
    (depth : Depth lo hi s) (bound : ∀ p ∈ leaves s, p.length ≤ t) :
    Root F T z (leaves s) (budget hi*t) := by
  induction s generalizing lo hi with
  | leaf p =>
    refine ⟨z,live,p,Nat.le_trans (bound _ (.head _))
      (Nat.le_mul_of_pos_left _ (KernelTests.budget_positive _)),fun n G X =>
      ⟨fun _ h => h _ (.head _),?_⟩⟩
    rintro ⟨w,h,e⟩
    cases h with
    | head => exact e
    | tail _ h => cases h
  | join s u left right =>
    cases hi with
    | zero => exact False.elim depth
    | succ j =>
      obtain ⟨x,hx,p,lp,a⟩ := left (lo-1) j depth.1
        (fun _ h => bound _ (Sampling.mem_append_left h _))
      obtain ⟨y,hy,q,lq,b⟩ := right (lo-1) j depth.2
        (fun _ h => bound _ (Sampling.mem_append_right _ h))
      obtain ⟨σ,ne⟩ := KernelTests.separating_conjugator simple hx hy
      refine ⟨_,ne,_,combine_cost lp lq (table σ),fun n G X => ⟨?_,?_⟩⟩
      · intro hom all
        exact combine_on hom ((a _ G X).1 hom (fun w h => all w (Sampling.mem_append_left h _)))
          ((b _ G X).1 hom (fun w h => all w (Sampling.mem_append_right _ h))) σ
      · rintro ⟨w,hw,e⟩
        apply combine_off
        rcases List.mem_append.mp hw with h|h
        · exact .inl ((a _ G X).2 ⟨w,h,e⟩)
        · exact .inr ((b _ G X).2 ⟨w,h,e⟩)

end

end SWP.Gate
