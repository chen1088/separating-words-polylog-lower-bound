import SWP.S03GroupWords.Classical.SimultaneousLinearLift

/-! # Multiplication close to the diagonal of a unitriangular group -/

namespace SWP.SimultaneousLinear
variable {a b c d e h i j k l m n p q r s u v : Nat}
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Stabilize (Budget Generates Reps)
open SWP.Affine (gp gp_mul gp_mem)
open SWP.CosetWords (Whole)
open SWP.SimpleQuotients (comm)
open SWP.Restriction (monoid)
variable {G : FinGroup n} {A N H : Fin n → Prop} {P : Fin n → Nat → Prop} {x y z : Fin n}
open SWP.Pairing
open SWP.Rank (Rows mv mm diff tr sub)
open SWP.Restriction (Rep)
variable {R : Type} [Field R] {L : Fin n → Mat R r} {Y : Fin s → Fin n → Mat R r}

def Depth (Y : Fin s → Fin n → Mat R r) (d : Nat) (x : Fin n) :=
  ∀ k (i j : Fin r), j.val < i.val+d → diff (Y k x) i j = 0

structure Tables (G : FinGroup n) (Y : Fin s → Fin n → Mat R r) : Prop where
  rep : ∀ k, Rep G Whole (Y k)
  faithful : ∀ x, (∀ k i j, Y k x i j = unit i j) → x = G.one

theorem delta_product (D : Rep G Whole L) (x y) (i j : Fin r)
    (zero : mm (diff (L x)) (diff (L y)) i j = 0) :
    diff (L (G.mul x y)) i j = diff (L x) i j + diff (L y) i j := by
  have p : ∀ k, tr (diff (L y)) j k = sub (mv (L y) (unit j)) (unit j) k := by
    intro k
    unfold tr diff sub
    rw [Rank.mv_unit,show unit (R:=R) k j = unit j k from eye_at k j]
  have q := Rank.sub_zero.mp ((Rank.mv_diff (L x) (tr (diff (L y)) j) i).symm.trans zero)
  rw [Rank.mv_congr _ p,Rank.mv_sub,← D.mul (x:=x) (y:=y) trivial trivial,
    Rank.mv_unit,Rank.mv_unit] at q
  change L (G.mul x y) i j + -(L x i j) = L y i j + -(unit i j) at q
  change L (G.mul x y) i j + -(unit i j) = L x i j + -(unit i j) + (L y i j + -(unit i j))
  have e : L (G.mul x y) i j = L x i j + (L y i j + -(unit i j)) := by
    rw [← q,add_comm,add_assoc,neg_add_cancel,add_zero]
  rw [e,add_right_comm (L x i j)]

theorem thin_product (a : Depth Y d x) (b : Depth Y e y) (k) (i j : Fin r)
    (lt : j.val < i.val+(d+e)) :
    mm (diff (Y k x)) (diff (Y k y)) i j = 0 := by
  refine Eq.trans ?_ (total_zero (d:=r))
  apply total_congr
  intro l
  change diff (Y k x) i l * diff (Y k y) l j = 0
  by_cases h : l.val < i.val+d
  · rw [a k _ _ h,zero_mul]
  have u : j.val < l.val+e := by
    rw [← Nat.add_assoc] at lt
    exact Nat.lt_of_lt_of_le lt (Nat.add_le_add_right (Nat.le_of_not_gt h) _)
  rw [b k _ _ u,mul_zero]

theorem Tables.mul (T : Tables G Y) (a : Depth Y d x) (b : Depth Y e y)
    (k) (i j : Fin r) (lt : j.val < i.val+(d+e)) :
    diff (Y k (G.mul x y)) i j = diff (Y k x) i j + diff (Y k y) i j :=
  delta_product (T.rep k) x y i j (thin_product a b k i j lt)

/-! ## The superdiagonal filtration and commutator estimates -/

theorem Depth.weaken (p : Depth Y d x) (le : e ≤ d) : Depth Y e x :=
  fun k i j lt => p k i j (Nat.lt_of_lt_of_le lt (Nat.add_le_add_left le _))

theorem Tables.one (T : Tables G Y) (d) : Depth Y d G.one := by
  intro k i j _
  apply Rank.sub_zero.mpr
  exact (Rank.mv_unit (Y k G.one) j i).symm.trans (((T.rep k).one (unit j) i).trans (eye_at j i))

theorem Tables.group (T : Tables G Y) (d) : FiniteSubgroup G (Depth Y d) := by
  apply monoid (T.one d)
  intro x y hx hy k i j lt
  have h := Nat.lt_of_lt_of_le lt (Nat.add_le_add_left (Nat.le_add_right d d) i.val)
  rw [T.mul hx hy k i j h,hx _ _ _ lt,hy _ _ _ lt,add_zero]

theorem Tables.endAt (T : Tables G Y) (big : r ≤ d) (h : Depth Y d x) : x = G.one := by
  apply T.faithful
  intro k i j
  exact Rank.sub_zero.mp (h k i j (Nat.lt_of_lt_of_le j.isLt (Nat.le_trans big
    (Nat.le_add_left _ i.val))))

theorem Tables.commute (T : Tables G Y) (hx : Depth Y d x) (hy : Depth Y 1 y)
    (pos : 1 ≤ d) (old : Depth Y d (comm G x y)) : Depth Y (d+1) (comm G x y) := by
  have eq : G.mul (comm G x y) (G.mul y x) = G.mul x y := by
    rw [SimpleQuotients.comm,conjugate,G.mul_assoc _ (G.inv y),Restriction.move_back,G.mul_assoc _ (G.inv x),
      G.inv_mul,G.mul_one]
  have mem := (T.group 1).2.1 _ _ hy (hx.weaken pos)
  intro k i j lt
  have l := T.mul old mem k i j lt
  have lt' : j.val < i.val+(1+d) := by rwa [Nat.add_comm 1 d]
  rw [eq,T.mul hx hy k i j lt,T.mul hy hx k i j lt',add_comm (diff (Y k x) i j)] at l
  exact add_left_cancel ((add_comm _ _).trans (l.symm.trans (add_zero _).symm))

theorem Tables.bracket (T : Tables G Y) (hx : Depth Y (d+1) x) (hy : Depth Y 1 y) :
    Depth Y (d+1+1) (comm G x y) := by
  apply T.commute hx hy (Nat.succ_pos d)
  induction d with
  | zero =>
    have s := T.group 1
    exact s.2.1 _ _ (s.2.1 _ _ (s.2.1 _ _ hx hy) (s.2.2 _ hx)) (s.2.2 _ hy)
  | succ d ih =>
    have p := hx.weaken (Nat.le_succ (d+1))
    exact T.commute p hy (Nat.succ_pos d) (ih p)

theorem Tables.filtration (T : Tables G Y) (inc : ∀ y, N y → Depth Y 1 y)
    (le : r ≤ d+h) : Filtration G N (Depth Y (d+1)) h := by
  induction h generalizing d with
  | zero => exact .endAt (fun _ p => T.endAt (Nat.le_succ_of_le le) p)
  | succ h ih =>
    have l : r ≤ d+1+h := by rwa [Nat.add_right_comm,Nat.add_assoc]
    exact .next (T.group _) (fun _ _ hx hy => T.bracket hx (inc _ hy)) (ih l)

/-! ## Killing the unipotent kernel in positive characteristic -/

def numeral (R : Type) [Field R] : Nat → R
  | 0 => 0
  | k+1 => numeral R k + 1

theorem Tables.power_entry (T : Tables G Y) (h : Depth Y (d+1) x)
    (k) (i j : Fin r) (lt : j.val < i.val+(d+1+1)) (p) :
    diff (Y k (gp G x p)) i j = numeral R p * diff (Y k x) i j := by
  induction p with
  | zero =>
    rw [gp,numeral,T.one (d+1+1) _ _ _ lt,zero_mul]
  | succ p ih =>
    have a := gp_mem (T.group _) h p
    rw [gp,T.mul a (h.weaken (Nat.succ_pos d)) k i j lt,ih,numeral,add_mul,one_mul]

theorem Tables.advance (T : Tables G Y) (h : Depth Y (d+1) x) (hp : numeral R p = 0) :
    Depth Y (d+1+1) (gp G x p) := by
  intro k i j lt
  rw [T.power_entry h k i j lt,hp,zero_mul]

/-- The coarse exponent p^r suffices here since p ≤ q. This uses
only addition on successive diagonals, in every positive characteristic. -/
theorem Tables.power (T : Tables G Y) (h : Depth Y 1 x) (hp : numeral R p = 0) :
    gp G x (p^r) = G.one := by
  have z (l) : Depth Y (l+1) (gp G x (p^l)) := by
    induction l with
    | zero => rw [Nat.pow_zero,Affine.gp_one]; exact h
    | succ l ih =>
      rw [Nat.pow_succ,gp_mul]
      exact T.advance ih hp
  exact T.endAt (Nat.le_succ r) (z r)

theorem triangular_lift [DecidablePred A] [DecidablePred N] (B : Budget G P) (test : Test P)
    (gen : Generates G Whole P 1) (low : n ≤ 2^k) (rep : Reps G A P d)
    (ab : AbelianOver G A N) (hc : 0 < c) (scalar : ∀ x, A x → N (gp G x c))
    (T : Tables G Y) (hp : numeral R p = 0) (pos : 0 < p)
    (inc : ∀ x, N x → Depth Y 1 x) :
    ∀ x, P x (lift_cost d k c (p^r) r) :=
  lift B test gen low rep ab hc scalar (Nat.pow_pos pos) (fun _ h => T.power (inc _ h) hp)
    (T.filtration inc (d:=0) (by rw [Nat.zero_add])) inc

section
variable {Δ : Mat R r → R} {M D : Mat R r}

/-! ## Multiplicativity of the normalized determinant by elementary reduction -/

theorem volume_steps {B : R → Prop} (h : Reduce B M D) (det : Volume Δ) (W : Mat R r) :
    Δ (mm D W) = Δ (mm M W) := by
  induction h with
  | refl => rfl
  | @add E i j s _ ne _ ih =>
    refine Eq.trans ?_ ((det.shear (mm E W) ne s).trans ih)
    apply det.congr
    intro a b
    rw [mm,shear_dot]
    exact (congrFun (shear_col (mm E W) i j s b) a).symm

theorem volume_last (det : Volume Δ) (p : Fin r) (W : Mat R r)
    (eq : ∀ i j, j ≠ p → M i j = unit j i) (off : ∀ i, i ≠ p → M i p = 0) :
    Δ (mm M W) = Δ M * Δ W := by
  have e : Δ (mm M W) = Δ (replace W p (fun j => M p p * W p j)) := by
    apply det.congr
    intro i j
    by_cases h : i = p
    · subst i
      rw [replace_at]
      have a : ∀ l, M p l = combine (M p p) (unit p) (Rank.zeros R r) l := by
        intro l
        unfold combine Rank.zeros
        rw [add_zero]
        by_cases b : l = p
        · rw [b,unit_eq,mul_one]
        rw [eq _ _ b,unit_ne (Ne.symm b),unit_ne b,mul_zero]
      rw [mm,dot_congr a (fun _ => rfl),Rank.dot_combine,Rank.dot_zero,add_zero,unit_dot]
      rfl
    · have a : ∀ l, M i l = unit i l := by
        intro l
        by_cases b : l = p
        · rw [b,off _ h,unit_ne (Ne.symm h)]
        exact (eq i l b).trans (eye_at l i)
      rw [replace_ne h,mm,dot_congr a (fun _ => rfl),unit_dot]
      rfl
  rw [e,det.scale W p _ (W p),det.same,det.diagonal p eq off]

theorem det_product [DecidableEq R] (det : Volume Δ) (solve : Solves M) (W : Mat R r) :
    Δ (mm M W) = Δ M * Δ W := by
  cases r with
  | zero =>
    have one (N : Mat R 0) : Δ N = 1 := (det.congr (fun i => Fin.elim0 i)).trans det.identity
    rw [one,one,one,mul_one]
  | succ d =>
    let p := Fin.last d
    have all : Subfield (fun _ : R => True) :=
      ⟨trivial,trivial,fun _ _ => trivial,fun _ _ => trivial,fun _ => trivial,fun _ _ => trivial⟩
    obtain ⟨A,h,e⟩ := reduce_to all (fun _ _ => trivial) solve p.isLt
    obtain ⟨B,k,f,live⟩ := e.pivot (h.solves solve) all
    obtain ⟨D,l,g,_,off⟩ := f.clear all (fun _ _ => trivial) live
    have path := (h.trans k).trans l
    have left (i j : Fin (d+1)) (ne : j ≠ p) : D i j = unit j i :=
      g j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun e => ne (Fin.ext e))) i
    rw [← volume_steps path det W,volume_last det p W left off,path.volume det]

theorem matrix_mul (D : Rep G A L) (hx : A x) (hy : A y) (i j) :
    L (G.mul x y) i j = mm (L x) (L y) i j := by
  rw [← Rank.mv_unit (L (G.mul x y)) j i,D.mul hx hy]
  exact Rank.mv_congr (L x) (Rank.mv_unit (L y) j) i

theorem matrix_one (D : Rep G A L) (i j) : L G.one i j = eye R r i j :=
  (Rank.mv_unit _ _ _).symm.trans ((D.one (unit j) i).trans (eye_at i j).symm)

theorem solves (D : Rep G A L) (hx : A x) : Solves (L x) := by
  intro j
  refine ⟨L (G.inv x) j,?_⟩
  intro i
  have h := matrix_mul D (D.inv hx) hx j i
  rw [G.inv_mul,matrix_one D] at h
  exact (dot_comm _ _).trans h.symm

theorem determinant [DecidableEq R] (D : Rep G A L) (det : Volume Δ) (hx : A x) (hy : A y) :
    Δ (L (G.mul x y)) = Δ (L x) * Δ (L y) :=
  (det.congr (matrix_mul D hx hy)).trans (det_product det (solves D hx) _)

end

section
variable {Δ : Mat R r → R}

/-! ## Trivial determinant and the order of a scalar in the image -/

def pow (s : R) : Nat → R
  | 0 => 1
  | k+1 => pow s k * s

def scaled (M : Mat R r) (s : R) (k : Nat) : Mat R r :=
  fun i j => if i.val < k then s*M i j else M i j

theorem scale_rows (det : Volume Δ) (M : Mat R r) (s : R) (le : k ≤ r) :
    Δ (scaled M s k) = pow s k * Δ M := by
  induction k with
  | zero =>
    rw [pow,one_mul]
    exact det.congr (fun i _ => ite_eq_right (Nat.not_lt_zero i.val))
  | succ k ih =>
    let p : Fin r := ⟨k,le⟩
    let Z := scaled M s k
    have e : Δ (scaled M s (k+1)) = Δ (replace Z p (fun j => s * Z p j)) := by
      apply det.congr
      intro i j
      by_cases h : i = p
      · subst i
        rw [replace_at]
        unfold Z scaled
        rw [ite_eq_left (Nat.lt_succ_self k),ite_eq_right (Nat.lt_irrefl k)]
      rw [replace_ne h]
      unfold Z scaled
      by_cases u : i.val < k+1
      · have t := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u) (fun q => h (Fin.ext q))
        rw [ite_eq_left u,ite_eq_left t]
      rw [ite_eq_right u,ite_eq_right (fun e => u (Nat.lt_succ_of_lt e))]
    rw [e,det.scale Z p s (Z p),det.same]
    unfold Z
    rw [ih (Nat.le_of_succ_le le),pow,← mul_assoc,mul_comm s (pow s k)]

theorem scalar_volume (det : Volume Δ) {M : Mat R r} {s : R}
    (h : ∀ v, Restriction.Eig M s v) : Δ M = pow s r := by
  have eq : Δ M = Δ (scaled (eye R r) s r) := by
    apply det.congr
    intro i j
    rw [scaled,ite_eq_left i.isLt,eye_at]
    exact (Rank.mv_unit M j i).symm.trans (h _ i)
  rw [eq,scale_rows det _ _ (Nat.le_refl _),det.identity,mul_one]

theorem determinant_one [DecidableEq R] (S : Restriction.Source G A L) (det : Volume Δ)
    (hx : A x) : Δ (L x) = 1 := by
  have D := S.toRep
  have one := (det.congr (matrix_one D)).trans det.identity
  apply S.induct (fun x => Δ (L x) = 1) one _ _ hx
  · intro x y ha hb p q
    rw [determinant D det ha hb,p,q,mul_one]
  intro t ht B _
  let i : Restriction.Slot := (⟨0,by decide⟩,⟨0,by decide⟩)
  have l := B.left i
  have r := B.right i
  have e := (determinant D det l r).symm
  rw [B.diag,determinant D det ht (D.prod r l),mul_comm (Δ (L (B.l i))),
    ← determinant D det r l] at e
  have ne : Δ (L (G.mul (B.r i) (B.l i))) ≠ 0 := by
    intro no
    have q := determinant D det (D.prod r l) (D.inv (D.prod r l))
    rw [G.mul_inv,one,no,zero_mul] at q
    exact zero_ne_one q.symm
  rw [mul_comm (Δ (L t))] at e
  exact mul_left_cancel₀ ne (e.symm.trans (mul_one _).symm)

theorem scalar_power (D : Rep G A L) (hx : A x) {s : R}
    (h : ∀ v, Restriction.Eig (L x) s v) (i) :
    ∀ v, Restriction.Eig (L (gp G x i)) (pow s i) v := by
  induction i with
  | zero => exact fun v j => (D.one _ _).trans (one_mul _).symm
  | succ i ih =>
    intro v j
    rw [gp,D.mul (gp_mem D.group hx _) hx,ih _ j,h v j,pow,mul_assoc]

def Identity (M : Mat R r) := ∀ v, Rank.FixedBy M v

theorem identity_power (D : Rep G A L) (hx : A x) (h : Identity (L x)) (i) :
    Identity (L (gp G x i)) := by
  induction i with
  | zero => exact D.one
  | succ i ih =>
    intro v j
    rw [gp,D.mul (gp_mem D.group hx _) hx,ih _,h _]

theorem root [DecidableEq R] (S : Restriction.Source G A L) (det : Volume Δ) (hx : A x)
    (scalar : Restriction.IsScalar (L x)) (dvd : r ∣ c) : Identity (L (gp G x c)) := by
  obtain ⟨s,p⟩ := scalar
  have e := (scalar_volume det p).symm.trans (determinant_one S det hx)
  have h := scalar_power S.toRep hx p r
  rw [e] at h
  obtain ⟨k,rfl⟩ := dvd
  rw [gp_mul]
  exact identity_power S.toRep (gp_mem S.group hx r)
    (fun v i => (h v i).trans (one_mul _)) k

end

section

/-! ## Counting matrices over a finite coefficient alphabet -/

def pack (i : Fin a) (j : Fin b) : Fin (b*a) := by
  refine ⟨b*i.val+j.val,?_⟩
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (Nat.mul_le_mul_left b i.isLt)

theorem unpack {i l : Fin a} {j m : Fin b} (h : pack i j = pack l m) :
    i = l ∧ j = m := by
  have e : b*i.val+j.val = b*l.val+m.val := congrArg Fin.val h
  have lt (x y : Fin a) (u v : Fin b) (p : x.val < y.val) :
      b*x.val+u.val < b*y.val+v.val :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left u.isLt _) (Nat.le_trans
      (Nat.mul_le_mul_left b p) (Nat.le_add_right _ _))
  rcases Nat.lt_trichotomy i.val l.val with p|q|r
  · exact (Nat.ne_of_lt (lt _ _ _ _ p) e).elim
  · rw [q] at e
    exact ⟨Fin.ext q,Fin.ext (Nat.add_left_cancel e)⟩
  exact (Nat.ne_of_lt (lt _ _ _ _ r) e.symm).elim

def code (q : Nat) : (a : Nat) → (Fin a → Fin q) → Fin (q^a)
  | 0, _ => ⟨0,Nat.succ_pos 0⟩
  | a+1, f =>
    Fin.cast (Nat.pow_succ q a).symm (pack (f (Rank.first a)) (code q a (fun i => f i.succ)))

theorem read {f g : Fin a → Fin q} (e : code q a f = code q a g) : ∀ i, f i = g i := by
  induction a with
  | zero => exact fun i => Fin.elim0 i
  | succ a ih =>
    have eq : pack (f (Rank.first a)) (code q a (fun i => f i.succ)) =
        pack (g (Rank.first a)) (code q a (fun i => g i.succ)) := Fin.ext (congrArg Fin.val e)
    exact Rank.allRows (unpack eq).1 (ih (unpack eq).2)

structure Alphabet (R : Type) (q : Nat) (label : R → Fin q) : Prop where
  inj : ∀ x y, label x = label y → x = y

variable {label : R → Fin q}

def record (label : R → Fin q) (M : Rows R a r) : Fin ((q^r)^a) :=
  code _ _ (fun i => code _ _ (fun j => label (M i j)))

omit [Field R] in
theorem read_record (alpha : Alphabet R q label) {M D : Rows R a r}
    (h : record label M = record label D) (i j) : M i j = D i j :=
  alpha.inj _ _ (read (read h i) j)

theorem count (f : Fin n → Fin m) (inj : ∀ x y, f x = f y → x = y) : n ≤ m := by
  have a := card_inj (H:=Whole) (B:=Whole) f (fun _ _ => trivial) (fun x y _ _ => inj x y)
  rwa [card_full (P:=Whole) (n:=n) (fun _ => trivial),card_full (P:=Whole) (n:=m) (fun _ => trivial)] at a

theorem size (alpha : Alphabet R q label) (T : Tables G Y) : n ≤ ((q^r)^r)^s := by
  apply count (fun x => code _ _ (fun k => record label (Y k x)))
  intro x y eq
  apply (SimpleQuotients.ratio_one G x y).mp
  apply T.faithful
  intro k i j
  have same := read_record alpha (read eq k)
  have D := T.rep k
  rw [matrix_mul D (x:=x) (y:=G.inv y) trivial trivial,mm,dot_congr (same i) (fun _ => rfl)]
  exact (matrix_mul D (x:=y) (y:=G.inv y) trivial trivial i j).symm.trans (by
    rw [G.mul_inv,matrix_one D]; rfl)

end

end SWP.SimultaneousLinear
