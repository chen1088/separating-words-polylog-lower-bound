import SWP.S03GroupWords.SimpleGroups.DirectProducts
import SWP.S03GroupWords.Classical.SimultaneousLinearBand

/-! # Bounding a conjugacy class by two rectangular matrices -/

namespace SWP.SimultaneousLinear

section
variable {a b c d e h i j k l m n p q r s u v w : Nat}
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Stabilize (Budget Generates Reps)
open SWP.CosetWords (Whole)
variable {G : FinGroup n} {N H F : Fin n → Prop} {P : Fin n → Nat → Prop} {x y z : Fin n}
open SWP.Pairing
open SWP.Rank (Rows mm diff tr sub)
open SWP.Restriction (Rep Bound)
variable {R : Type} [Field R] {L : Fin n → Mat R r} {Y : Fin s → Fin n → Mat R r}
variable {T : FinGroup m} {π : Fin n → Fin m} {label : R → Fin q} {S : Fin a → Fin n}

def Factors (L : Fin n → Mat R r) (π : Fin n → Fin m) :=
  ∀ x y, (∀ i j, L x i j = L y i j) → π x = π y

theorem same_change {M D : Mat R r} (h : ∀ i j, diff M i j = diff D i j) : ∀ i j, M i j = D i j := by
  intro i j
  exact add_left_cancel ((add_comm (-(unit i j : R)) (M i j)).trans
    ((h i j).trans (add_comm _ _)))

variable [DecidableEq R]

theorem rank_conjugate (D : Rep G Whole L) (B : Rank.Change (L x) k)
    (C : Rank.Change (L (conjugate G y x)) h) : h ≤ k := by
  apply Restriction.bound_via C (mm B.coord (L (G.inv y)))
  intro v hv
  apply D.fix_conj (g:=y) (y:=x) trivial trivial
  exact (B.kernel _).mpr (fun i => (Rank.mv_mm _ _ _ i).symm.trans (hv i))

theorem factor_pair (D : Rep G Whole L) (B : Rank.Change (L x) k) (y) :
    ∃ f : Rows R k r × Rows R k r, ∀ i j, diff (L (conjugate G y x)) i j = dot (tr f.1 i) (tr f.2 j) := by
  obtain ⟨h,_,⟨C⟩⟩ := Rank.rank_exists (L (conjugate G y x))
  have le := rank_conjugate D B C
  have e : conjugate G (G.inv y) (conjugate G y x) = x := by
    rw [← conjugate_mul,G.inv_mul,conjugate_one]
  have back : Rank.Change (L (conjugate G (G.inv y) (conjugate G y x))) k := e.symm ▸ B
  have eq := Nat.le_antisymm le (rank_conjugate D C back)
  subst h
  exact ⟨(tr C.out,C.coord),C.factor⟩

theorem class_code (D : Rep G Whole L) (alpha : Alphabet R q label)
    (factors : Factors L π) (B : Rank.Change (L x) k) :
    ∃ C : Fin n → Fin ((q^r)^k * (q^r)^k), ∀ g h, C g = C h →
      π (conjugate G g x) = π (conjugate G h x) := by
  obtain ⟨f,e⟩ := CosetWords.finite_selection _ (factor_pair D B)
  refine ⟨fun g => pack (record label (f g).1) (record label (f g).2),?_⟩
  intro g h eq
  have p := read_record alpha (unpack eq).1
  have q := read_record alpha (unpack eq).2
  apply factors
  apply same_change
  exact fun i j => (e g i j).trans ((dot_congr (fun l => p l i)
    (fun l => q l j)).trans (e h i j).symm)

omit [DecidableEq R] in
theorem path_size {f : Nat → Fin m} {c : Nat → Fin h}
    (simplicity : CosetWords.Simple f k) (eq : ∀ i j, c i = c j → f i = f j) : k+1 ≤ h := by
  apply count (fun i : Fin (k+1) => c i.val)
  intro i j e
  rcases Nat.lt_trichotomy i.val j.val with p|p|p
  · exact (simplicity _ _ p (Nat.le_of_lt_succ j.isLt) (eq _ _ e)).elim
  · exact Fin.ext p
  exact (simplicity _ _ p (Nat.le_of_lt_succ i.isLt) (eq _ _ e.symm)).elim

end

section
variable {a b c d e h i j k l m n p q r s u v w : Nat}
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Stabilize (Budget Generates Reps)
open SWP.CosetWords (Whole)
variable {G : FinGroup n} {N H F : Fin n → Prop} {P : Fin n → Nat → Prop} {x y z : Fin n}
open SWP.Pairing
open SWP.Rank (Rows mm diff tr sub)
open SWP.Restriction (Rep Bound)
variable {R : Type} [Field R] {L : Fin n → Mat R r} {Y : Fin s → Fin n → Mat R r}
variable {T : FinGroup m} {π : Fin n → Fin m} {label : R → Fin q} {S : Fin a → Fin n}

/-! ## Word metric and paths in a projected conjugacy class -/

def Bounded (G : FinGroup n) (S : Fin a → Fin n) (x : Fin n) (k : Nat) :=
  ∃ w : SignedWord a, w.length ≤ k ∧ evalWord G S w = x

theorem budget (G : FinGroup n) (S : Fin a → Fin n) : Budget G (Bounded G S) := by
  refine ⟨⟨[],Nat.le_refl _,rfl⟩,?_,?_,?_⟩
  · rintro _ _ _ ⟨w,le,e⟩ p
    exact ⟨w,Nat.le_trans le p,e⟩
  · rintro _ _ ⟨w,le,rfl⟩
    exact ⟨CosetWords.inverse w,by rwa [CosetWords.inverse_length],CosetWords.eval_inverse _ _ _⟩
  rintro _ _ _ _ ⟨v,lv,rfl⟩ ⟨w,lw,rfl⟩
  exact ⟨v++w,by rw [List.length_append]; exact Nat.add_le_add lv lw,
    CosetWords.eval_append _ _ _ _⟩

def test (G : FinGroup n) (S : Fin a → Fin n) : Test (Bounded G S) := by
  intro d x
  have e : Bounded G S x d ↔ CosetWords.Covers G (fun z => z = x) (CosetWords.UnitSub G) S d := by
    constructor
    · rintro ⟨w,h,e⟩ _ rfl
      exact ⟨w,h,(CosetWords.same_unit G _ _).mpr e.symm⟩
    intro f
    obtain ⟨w,h,e⟩ := f x rfl
    exact ⟨w,h,((CosetWords.same_unit G _ _).mp e).symm⟩
  letI := CosetWords.coversDecision G (fun z => z = x) (CosetWords.UnitSub G) S d
  exact decidable_of_iff _ e.symm

theorem letter (G : FinGroup n) (S : Fin a → Fin n) (i) : Bounded G S (S i) 1 :=
  ⟨[(i,true)],Nat.le_refl _,CosetWords.eval_single G S (i,true)⟩

theorem generated (g : CosetWords.SignedGenerates G S) : Generates G Whole (Bounded G S) 1 :=
  ⟨_,S,fun _ => trivial,letter G S,fun x _ => g x⟩

theorem class_path (ep : SimpleQuotients.Epi G T π) (gen : CosetWords.SignedGenerates G S)
    (C : Fin n → Fin h) (sep : ∀ g k, C g = C k →
      π (conjugate G g x) = π (conjugate G k x)) (z : Fin m) :
    ∃ y, Bounded G S y h ∧ π (conjugate G y x) = conjugate T z (π x) := by
  obtain ⟨y,rfl⟩ := ep.onto z
  obtain ⟨w,e⟩ := gen (G.inv y)
  have cos := CosetWords.stabilizer_cosets G (fun g => conjugate T (π g))
    (by intro v; rw [ep.one,conjugate_one])
    (by intro g l v; rw [ep.map_mul,conjugate_mul]) (π x)
  obtain ⟨v,hv,simple,_⟩ := CosetWords.simple_path G S cos w
  have cap := path_size (c:=fun i => C (G.inv (evalWord G S (v.take i)))) simple (by
    intro i j p
    have a := sep _ _ p
    rw [ep.conj,ep.conj] at a
    exact a)
  refine ⟨_,(budget G S).inv (g:=evalWord G S v) ⟨v,Nat.le_trans (Nat.le_succ _) cap,rfl⟩,?_⟩
  rw [ep.conj,hv,e,inv_inv]

theorem short_class [DecidableEq R] (D : Rep G Whole L) (alpha : Alphabet R q label)
    (factors : Factors L π) (ep : SimpleQuotients.Epi G T π) (gen : CosetWords.SignedGenerates G S)
    (hq : 0 < q) (B : Bound (L x) 2) (small : Bounded G S x 1) (z : Fin m) :
    ∃ y, Bounded G S y ((q^r)^4+1+(q^r)^4) ∧ π y = conjugate T z (π x) := by
  obtain ⟨k,hk,⟨B⟩⟩ := B
  obtain ⟨C,sep⟩ := class_code D alpha factors B
  obtain ⟨y,hy,e⟩ := class_path ep gen C sep z
  have le : (q^r)^k * (q^r)^k ≤ (q^r)^4 := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (Nat.pow_pos hq) (Nat.add_le_add hk hk)
  have b := budget G S
  have u := b.up hy le
  exact ⟨_,b.mul (b.mul u small) (b.inv u),e⟩

/-! ## Applying the width and kernel estimates to projected words -/

def conjugates (T : FinGroup m) (x : Fin m) : List (Fin m) → Fin m
  | [] => T.one
  | z::l => T.mul (conjugate T z x) (conjugates T x l)

/-- The upper-bound part of the conjugacy class width estimate, 3.4. -/
def ClassWidth (u : Nat) :=
  ∀ {m} (T : FinGroup m), SimpleQuotients.NonabelianSimple T → ∀ k, m ≤ 2^k →
    ∀ x, x ≠ T.one → ∀ y, ∃ l : List (Fin m), l.length ≤ u*k ∧ conjugates T x l = y

def Reads (G : FinGroup n) (S : Fin a → Fin n) (π : Fin n → Fin m) (d : Nat) :=
  ∀ z, ∃ x, Bounded G S x d ∧ π x = z

def combined (v b d k : Nat) := v*b^3*(d+1)*k

/-- A form of 3.6 with the number of projections as an upper bound
on the number of distinct kernels. Equal kernels are allowed. -/
def KernelDiameter (v : Nat) :=
  ∀ {n a b : Nat} {m : Fin b → Nat} (G : FinGroup n) (S : Fin a → Fin n)
    (T : SimpleQuotients.Family m) (π : SimpleQuotients.Maps n m), 0 < b → CosetWords.SignedGenerates G S →
    (∀ i, SimpleQuotients.Epi G (T i) (π i)) → (∀ i, SimpleQuotients.NonabelianSimple (T i)) →
    ∀ d k, (∀ i, m i ≤ 2^k) → (∀ i, Reads G S (π i) d) →
      ∀ x, ∃ y, Bounded G S y (combined v b d k) ∧ ∀ i, π i x = π i y

theorem order (ep : SimpleQuotients.Epi G T π) : m ≤ n := by
  obtain ⟨f,h⟩ := CosetWords.finite_selection _ ep.onto
  exact count f (fun x y e => (h x).symm.trans ((congrArg π e).trans (h y)))

def bits (q r s : Nat) := q*r*r*s

theorem log_order (alpha : Alphabet R q label) (U : Tables G Y) : n ≤ 2^bits q r s := by
  have e := Nat.pow_le_pow_left (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=q))) r) r) s
  rw [← Nat.pow_mul 2,← Nat.pow_mul 2,← Nat.pow_mul 2] at e
  exact Nat.le_trans (size alpha U) e

theorem multiply (ep : SimpleQuotients.Epi G T π) {t : Fin m}
    (short : ∀ z, ∃ y, Bounded G S y d ∧ π y = conjugate T z t) (l : List (Fin m)) :
    ∃ y, Bounded G S y (l.length*d) ∧ π y = conjugates T t l := by
  have B := budget G S
  induction l with
  | nil => exact ⟨G.one,B.up B.one (Nat.zero_le _),ep.one⟩
  | cons z l ih =>
    obtain ⟨x,hx,p⟩ := short z
    obtain ⟨y,hy,e⟩ := ih
    refine ⟨_,?_,(ep.map_mul x y).trans ?_⟩
    · rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact B.mul hx hy
    rw [p,e,conjugates]

def single (u k q r : Nat) := u*k*((q^r)^4+1+(q^r)^4)

theorem one_image [DecidableEq R] (width : ClassWidth u) (gen : CosetWords.SignedGenerates G S)
    (ep : SimpleQuotients.Epi G T π) (hs : SimpleQuotients.NonabelianSimple T) (low : n ≤ 2^k)
    (D : Rep G Whole L) (alpha : Alphabet R q label) (hq : 0 < q) (factors : Factors L π)
    (B : Bound (L x) 2) (small : Bounded G S x 1) (ne : π x ≠ T.one) :
    Reads G S π (single u k q r) := by
  intro z
  obtain ⟨l,le,rfl⟩ := width T hs k (Nat.le_trans (order ep) low) _ ne z
  obtain ⟨y,p,e⟩ := multiply ep (short_class D alpha factors ep gen hq B small) l
  exact ⟨y,(budget G S).up p (Nat.mul_le_mul_right _ le),e⟩

theorem all_images {m : Fin b → Nat} {U : SimpleQuotients.Family m} {π : SimpleQuotients.Maps n m}
    (kernel : KernelDiameter v) (gen : CosetWords.SignedGenerates G S)
    (ep : ∀ i, SimpleQuotients.Epi G (U i) (π i)) (hs : ∀ i, SimpleQuotients.NonabelianSimple (U i))
    (low : n ≤ 2^k) (small : ∀ i, Reads G S (π i) d) :
    Reps G (SimpleQuotients.jointKernel U π) (Bounded G S) (combined v b d k) := by
  intro x
  rcases Nat.eq_zero_or_pos b with rfl|pos
  · exact ⟨G.one,(budget G S).up (budget G S).one (Nat.zero_le _),fun i => Fin.elim0 i⟩
  obtain ⟨y,p,e⟩ := kernel G S U π pos gen ep hs d k
    (fun i => Nat.le_trans (order (ep i)) low) small x
  exact ⟨y,p,(SimpleQuotients.joint_fibers ep _ _).mp e⟩

end

section
variable {a b c d e h i j k l m n p q r s u v w : Nat}
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Stabilize (Budget Generates Reps)
open SWP.CosetWords (Whole)
variable {G : FinGroup n} {N H F : Fin n → Prop} {P : Fin n → Nat → Prop} {x y z : Fin n}
open SWP.Pairing
open SWP.Rank (Rows mm diff tr sub)
open SWP.Restriction (Rep Bound)
variable {R : Type} [Field R] {L : Fin n → Mat R r} {Y : Fin s → Fin n → Mat R r}
variable {T : FinGroup m} {π : Fin n → Fin m} {label : R → Fin q} {S : Fin a → Fin n}
variable {E : Type} [Field E] {ι : R → E}

/-! ## Independence of columns under extension of the ground field -/

structure Embedding (ι : R → E) : Prop where
  zero : ι 0 = 0
  one : ι 1 = 1
  add : ∀ x y, ι (x+y) = ι x + ι y
  mul : ∀ x y, ι (x*y) = ι x * ι y

theorem Embedding.neg (f : Embedding ι) (x) : ι (-x) = -(ι x) := by
  apply add_left_cancel (a:=ι x)
  rw [← f.add,add_neg_cancel,f.zero,add_neg_cancel]

theorem Embedding.ne (f : Embedding ι) {x} (p : x ≠ 0) : ι x ≠ 0 := by
  intro z
  have h := f.mul x x⁻¹
  rw [mul_inv_cancel₀ p,f.one,z,zero_mul] at h
  exact zero_ne_one h.symm

theorem Embedding.inv (f : Embedding ι) {x} (p : x ≠ 0) : ι x⁻¹ = (ι x)⁻¹ := by
  apply mul_left_cancel₀ (f.ne p)
  rw [← f.mul,mul_inv_cancel₀ p,f.one,mul_inv_cancel₀ (f.ne p)]

theorem Embedding.sum (f : Embedding ι) (x : Vec R r) :
    ι (total x) = total (fun i => ι (x i)) := by
  induction r with
  | zero => exact f.zero
  | succ r ih =>
    rw [total,total,f.add,ih]

theorem Embedding.product (f : Embedding ι) {M : Rows R a b} {D : Rows E a b}
    {N : Rows R b d} {F : Rows E b d} (e : ∀ i j, ι (M i j) = D i j)
    (g : ∀ i j, ι (N i j) = F i j) (i j) : ι (mm M N i j) = mm D F i j := by
  rw [mm,dot,f.sum,mm,dot]
  apply total_congr
  intro k
  rw [tr,tr,f.mul,e,g]

theorem Embedding.independent [DecidableEq R] (f : Embedding ι)
    {M : Rows R a b} {D : Rows E a b} (e : ∀ i j, ι (M i j) = D i j)
    (h : Rank.Independent M) : Rank.Independent D := by
  induction b with
  | zero => exact fun _ _ i => Fin.elim0 i
  | succ b ih =>
    rcases casesOf (fun i => M i (Rank.first b) ≠ 0) with ⟨p,ne⟩|all
    · have live := f.ne ne
      rw [e] at live
      have sm : Rank.Independent (Rank.residual M p) := by
        intro x hx
        obtain ⟨s,eq⟩ := Rank.solve_one _ ne x
        have z := h _ ((Rank.split_kernel ne (Rank.cons s x)).mpr ⟨eq,hx⟩)
        exact fun i => z i.succ
      have step : Rank.Independent (Rank.residual D p) := by
        apply ih _ sm
        intro i j
        unfold Rank.residual Rank.tail Rank.erase combine
        rw [f.add,f.mul,f.neg,f.mul,f.inv ne,e,e,e,e]
      intro x hx
      obtain ⟨h0,h1⟩ := (Rank.split_kernel live x).mp hx
      have z := step _ h1
      refine Rank.allRows ?_ z
      apply mul_left_cancel₀ live
      have t := (dot_congr (fun _ => rfl) z : dot (Rank.tail (D p)) (Rank.tail x) =
        dot (Rank.tail (D p)) (fun _ => 0))
      rw [Rank.dot_head,t,show dot (Rank.tail (D p)) (fun _ => 0) = 0 from
        Rank.mv_zeros (fun _ : Fin 1 => Rank.tail (D p)) (Rank.first 0),add_zero] at h0
      rw [h0,mul_zero]
    have z := h (unit (Rank.first b)) (fun i => (Rank.mv_unit _ _ _).trans
      (Decidable.byContradiction (all i))) (Rank.first b)
    exact (zero_ne_one (z.symm.trans (unit_eq _))).elim

theorem Embedding.bound [DecidableEq R] [DecidableEq E] (f : Embedding ι)
    {M : Mat R r} {D : Mat E r} (e : ∀ i j, ι (M i j) = D i j)
    (small : Bound D d) : Bound M d := by
  obtain ⟨k,_,⟨B⟩⟩ := Rank.rank_exists M
  obtain ⟨l,le,⟨C⟩⟩ := small
  have indep : Rank.Independent B.out := by
    intro x z i
    have p := (Rank.fixed_kernel M _).mpr (fun j =>
      (Rank.mv_mm (diff M) B.lift x j).symm.trans (z j))
    exact (B.section_eq x i).symm.trans ((B.kernel _).mp p i)
  have same (i j) : ι (diff M i j) = diff D i j := by
    unfold diff sub
    rw [f.add,f.neg,e]
    by_cases h : j = i
    · subst j
      rw [unit_eq,unit_eq,f.one]
    rw [unit_ne h,unit_ne h,f.zero]
  let U : Rows E r k := fun i j => ι (B.lift i j)
  have image : Rank.Independent (mm (diff D) U) :=
    f.independent (f.product same (fun _ _ => rfl)) indep
  refine ⟨k,Nat.le_trans (Rank.Independent.bound (M:=mm C.coord U) ?_) le,⟨B⟩⟩
  intro x h
  have fixed := (C.kernel _).mpr (fun i => (Rank.mv_mm _ _ _ i).symm.trans (h i))
  exact image _ (fun i => (Rank.mv_mm _ _ _ i).trans ((Rank.fixed_kernel _ _).mp fixed i))

end

section
open SWP.PositiveWalk SWP.SimpleQuotients SWP.DirectProducts

/-! ## Corollary 3.6 with repeated projections and a common kernel -/

/-- Retain a single representative of each of finitely many values. -/
theorem representatives {X : Type} {b : Nat} (pos : 0 < b) (f : Fin b → X) :
    ∃ r, 0 < r ∧ r ≤ b ∧ ∃ e : Fin r → Fin b,
      (∀ i j, f (e i) = f (e j) → i = j) ∧ ∀ t, ∃ i, f (e i) = f t := by
  classical
  let start : Fin b := ⟨0,pos⟩
  let pick := fun x => if h : ∃ i, f i = x then Classical.choose h else start
  have found (i) : f (pick (f i)) = f i := by
    have h : ∃ j, f j = f i := ⟨i,rfl⟩
    unfold pick
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  obtain ⟨e,ls⟩ := Section.enumerate (fun t => pick (f t) = t)
  have cover (t) : ∃ i, f (e i) = f t := by
    obtain ⟨i,h⟩ := ls.cover (pick (f t)) (by rw [found])
    exact ⟨i,(congrArg f h).trans (found _)⟩
  obtain ⟨i,_⟩ := cover start
  refine ⟨_,Nat.zero_lt_of_lt i.isLt,count e ls.inj,e,?_,cover⟩
  intro j k eq
  exact ls.inj j k ((ls.valid j).symm.trans ((congrArg pick eq).trans (ls.valid k)))

private theorem kernel_cost {r b : Nat} (le : r ≤ b) (C d k) :
    r * (6 * (10 * r ^ 2 * (2 * d + 2)) * (C * k)) ≤ combined (120*C) b d k := by
  have e : r * (6 * (10 * r ^ 2 * (2 * d + 2)) * (C * k)) = combined (120*C) r d k := by
    unfold combined
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.pow_succ r 2, show 120 = 6 * 10 * 2 from rfl]
    ac_rfl
  rw [e]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left le 3)))

/-- The simultaneous bound follows from the ordinary conjugacy-width
input. The projections need neither distinct kernels nor a faithful
joint action, even when we choose a representative in the original group. -/
theorem kernel_diameter {C : Nat}
    (width : ∀ {m} (T : FinGroup m), NonabelianSimple T → NormalSubsetWidth T C) :
    KernelDiameter (120*C) := by
  intro n a b m G S T π pos gen ep simple d k le reads x
  obtain ⟨r,hr,small,e,inj,cover⟩ := representatives pos (fun i => Kernel (T i) (π i))
  let Y : Family (fun i => m (e i)) := fun i => T (e i)
  let ρ : Maps n (fun i => m (e i)) := fun i => π (e i)
  have distinct : DistinctKernels Y ρ :=
    fun i j ne h => ne (inj i j (funext fun g => propext (h g)))
  have onto (i) : Epi G (Y i) (ρ i) := ep (e i)
  have short : ShortFactors (T:=Y) ρ S d := by
    intro i
    have get (z) : ∃ w : SignedWord a, w.length ≤ d ∧
        evalWord (Y i) (fun j => ρ i (S j)) w = z := by
      obtain ⟨_,⟨w,h,rfl⟩,eq⟩ := reads (e i) z
      exact ⟨w,h,(PureLabel.evalWord_map (onto i) S w).trans eq⟩
    exact ⟨fun z => let ⟨w,_,h⟩ := get z; ⟨w,h⟩,get⟩
  have ind := independence_of_distinct_kernels onto short distinct gen
  obtain ⟨w,len,same⟩ := direct_product_coordinates (fun i => simple (e i)) onto hr short ind
    C k (fun i => width _ (simple (e i))) (fun i => DyadicCalendar.ceilLog_le.mpr (le (e i))) x
  let y := evalWord G S w
  refine ⟨y,⟨w,Nat.le_trans len (kernel_cost small C d k),rfl⟩,?_⟩
  intro i
  obtain ⟨j,h⟩ := cover i
  have h₁ : Kernel (T (e j)) (π (e j)) (G.mul x (G.inv y)) := by
    change ρ j (G.mul x (G.inv y)) = (Y j).one
    rw [(onto j).map_mul,(onto j).inv]
    exact (ratio_one _ _ _).mpr (same j).symm
  have h₂ : Kernel (T i) (π i) (G.mul x (G.inv y)) := h ▸ h₁
  rw [Kernel,(ep i).map_mul,(ep i).inv] at h₂
  exact (ratio_one _ _ _).mp h₂

end

section
variable {a b c d e h i j k l m n p q r s u v w : Nat}
open SWP.PositiveWalk SWP.Counting SWP.Section
open SWP.Stabilize (Budget Generates Reps)
open SWP.CosetWords (Whole)
variable {G : FinGroup n} {N H F : Fin n → Prop} {P : Fin n → Nat → Prop} {x y z : Fin n}
open SWP.Pairing
open SWP.Rank (Rows mm diff tr sub)
open SWP.Restriction (Rep Bound)
variable {R : Type} [Field R] {L : Fin n → Mat R r} {Y : Fin s → Fin n → Mat R r}
variable {T : FinGroup m} {π : Fin n → Fin m} {label : R → Fin q} {S : Fin a → Fin n}
variable {E : Type} [Field E] {ι : R → E}

/-! ## Paired copies in one coordinate of the generating list -/

set_option genInjectivity false in
/-- A coordinate group in a chosen basis over a splitting field.
The finite ambient group only needs the prime-field elementary generators
over the splitting field. The list projects to the union of the indicated copies and possibly
the identity. The natural action in this basis is supplied as V. -/
structure Coordinate (G : FinGroup n) (S : Fin a → Fin n)
    (Y : Fin s → Fin n → Mat R r) (ι : R → E) where
  slot : Fin s
  order : Nat
  Z : FinGroup order
  ρ : Fin n → Fin order
  hom : Hom G Whole Z ρ
  coord : Factors (Y slot) ρ
  extra : Nat
  H : Ambient Z E 64 extra
  available : Available H Pairing.Prime
  Δ : Mat E 64 → E
  det : Volume Δ
  P : Fin order → Prop
  lin : ∀ p, P p → Linear (H.act p)
  letters : ∀ i, ρ (S i) = Z.one ∨
    ∃ p, P p ∧ ∃ g, Special H Pairing.Prime Δ g ∧ ρ (S i) = conjugate Z p g
  hits : ∀ p, P p → ∀ g, Special H Pairing.Prime Δ g → ∃ i, ρ (S i) = conjugate Z p g
  V : Constituent.Quot H r
  natural : ∀ x, Constituent.Acts V (ρ x) (fun i j => ι (Y slot x i j))

variable (C : Coordinate G S Y ι)

abbrev Coordinate.group := Constituent.Group C.H C.Δ C.P

omit [Field R] in
theorem Coordinate.sub : FiniteSubgroup C.Z C.group := Restriction.group _ _ _

omit [Field R] in
theorem Coordinate.mem (gen : CosetWords.SignedGenerates G S) (x) : C.group (C.ρ x) := by
  have elem (i) : C.group (C.ρ (S i)) := by
    rcases C.letters i with h|⟨p,hp,g,hg,h⟩
    · rw [h]; exact C.sub.1
    rw [h]; exact Constituent.member _ hp hg
  obtain ⟨w,rfl⟩ := gen x
  induction w with
  | nil =>
    change C.group (C.ρ G.one)
    rw [C.hom.one (CosetWords.whole_subgroup _)]
    exact C.sub.1
  | cons l w ih =>
    rw [evalWord_cons,C.hom _ _ trivial trivial]
    refine C.sub.2.1 _ _ ?_ ih
    rcases l with ⟨i,f⟩
    cases f with
    | true => exact elem i
    | false =>
      change C.group (C.ρ (G.inv (S i)))
      rw [C.hom.inv (CosetWords.whole_subgroup _) trivial]
      exact C.sub.2.2 _ (elem i)

omit [Field R] in
theorem Coordinate.surj (g) (hg : C.group g) : ∃ x, C.ρ x = g := by
  have img : SimpleQuotients.Image C.ρ Whole g := by
    apply hg _ (C.hom.group (CosetWords.whole_subgroup _))
    intro p hp t ht
    obtain ⟨i,e⟩ := C.hits p hp t ht
    exact ⟨_,trivial,e⟩
  obtain ⟨x,_,e⟩ := img
  exact ⟨x,e⟩

theorem Coordinate.generators [DecidableEq R] [DecidableEq E] (f : Embedding ι)
    {U : Fin C.order → Prop} (sub : FiniteSubgroup C.Z U)
    (step : ∀ i, Bound (Y C.slot (S i)) 2 → U (C.ρ (S i))) :
    ∀ g, C.group g → U g := by
  intro g hg
  apply hg U sub
  intro p hp x hx
  have eq := characterization (prime E) C.det C.available
  apply ((eq _).mp hx) _ (Restriction.before sub p)
  intro i j α t ne ha el
  obtain ⟨l,e⟩ := C.hits p hp t ((eq t).mpr (Pairing.generated C.H Pairing.Prime _ _ _ _ ne ha el))
  have act := C.natural (S l)
  rw [e] at act
  have little := Restriction.elementary_rank C.V (C.lin p hp) ne el act
  exact e ▸ step l (f.bound (fun _ _ => rfl) little)

end

end SWP.SimultaneousLinear
