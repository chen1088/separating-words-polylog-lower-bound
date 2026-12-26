import SWP.S03GroupWords.SimpleGroups.AlternatingReader

/-! # Short conjugating paths on a reader alphabet -/

namespace SWP.Integer
open SWP.PositiveWalk SWP.Sampling SWP.Alt
open SWP.Affine (gp gp_add)
variable {a n b k l m u v r t j : Nat} {G : FinGroup n} {S : Fin a → Fin n} {W : Mixed.Word a}
  {F H : Fin n → Fin n} {P Q : Fin n → Prop} {z w : Fin n}

/-- The hypotheses of the reader in the simple group setting. -/
structure Source (G : FinGroup n) (S : Fin a → Fin n) (W : Mixed.Word a) : Prop where
  simple : SimpleQuotients.NonabelianSimple G
  distinct : ∀ i j, S i = S j → i = j
  normal : ∀ g i, ∃ j, S j = conjugate G g (S i)
  reader : Mixed.Reader G S W

theorem Source.nonempty (src : Source G S W) : 0 < a := by
  rcases Nat.eq_zero_or_pos a with e|h
  · subst a
    cases W with
    | nil =>
      have all (x) : x = G.one := (src.reader x).symm
      obtain ⟨x,y,ne⟩ := src.simple.1
      exact (ne ((all _).trans (all _).symm)).elim
    | cons x _ => exact (Nat.not_lt_zero _ x.1.isLt).elim
  · exact h

/-- One coset label for each possible image of this constant. -/
theorem Source.labels (src : Source G S W) (i : Fin a) :
    ∃ c : Fin n → Fin a, (∀ g, S (c g) = conjugate G (G.inv g) (S i)) ∧
      CosetWords.RightCosets G (fun g => conjugate G g (S i) = S i) c := by
  obtain ⟨c,e⟩ := CosetWords.finite_selection
    (fun g j => S j = conjugate G (G.inv g) (S i)) (fun g => src.normal (G.inv g) i)
  have cos := CosetWords.stabilizer_cosets G (conjugate G) (conjugate_one G)
    (conjugate_mul G) (S i)
  refine ⟨c,e,?_⟩
  intro g h
  apply Iff.trans _ (cos g h)
  constructor
  · exact fun eq => (e g).symm.trans ((congrArg S eq).trans (e h))
  · exact fun eq => src.distinct _ _ ((e g).trans (eq.trans (e h).symm))

/-- Even if the class of z has large diameter, its action on any one
listed constant has a simple path on at most a vertices. -/
theorem Source.short (src : Source G S W) (live : z ≠ G.one) (i : Fin a) (g : Fin n) :
    ∃ v : SignedWord n, v.length ≤ a ∧
      conjugate G (evalWord G (fun h => conjugate G h z) v) (S i) = conjugate G g (S i) := by
  obtain ⟨c,e,cos⟩ := src.labels i
  let T := fun h => conjugate G h z
  obtain ⟨w,hw⟩ := Powers.conjugates_generate src.simple.2 live (G.inv g)
  obtain ⟨v,eq,_,le⟩ := CosetWords.simple_path G T cos w
  refine ⟨CosetWords.inverse v,?_,?_⟩
  · rw [CosetWords.inverse_length]
    exact Nat.le_trans le (Nat.sub_le _ _)
  · change conjugate G (evalWord G T _) _ = _
    rw [CosetWords.eval_inverse,← e,eq,e]
    change conjugate G (G.inv (evalWord G (fun h => conjugate G h z) w)) _ = _
    rw [hw,inv_inv]

/-! ## Uniform lengths for substituting in a signed reader -/

/-- Price arbitrary substitutions for the two lists, including both signs. -/
theorem substitute (G : FinGroup n) (S : Fin a → Fin n) (v : Mixed.Word a)
    (base : 1 ≤ k) (supplied : ∀ i, FixedCost G k (fun x => conjugate G (F x) (S i))) :
    FixedCost G (v.length*k) (fun x => Mixed.eval G S (F x) v) := by
  induction v with
  | nil => exact ⟨[],Nat.zero_le _,fun _ => rfl⟩
  | cons e v ih =>
    have first : FixedCost G k (fun x => Mixed.readLetter G S (F x) e) := by
      obtain ⟨i,b,t⟩ := e
      have p := (fixed G (S i)).mono base
      cases b <;> cases t
      · exact p.inv
      · exact p
      · exact (supplied i).inv
      · exact supplied i
    rw [List.length_cons,Nat.succ_mul v.length,Nat.add_comm (v.length*k)]
    exact first.mul ih

theorem Source.substitute (src : Source G S W) (base : 1 ≤ k)
    (supplied : ∀ i, FixedCost G k (fun x => conjugate G (F x) (S i))) :
    FixedCost G (W.length*k) F :=
  (Integer.substitute G S W base supplied).congr (fun x => src.reader (F x))

theorem conjugated (hf : FixedCost G u F) (g : Fin n) :
    FixedCost G (1+u+1) (fun x => conjugate G g (F x)) :=
  ((fixed G g).mul hf).mul (fixed G g).inv

/-- A signed product of conjugates of F. -/
def lift (G : FinGroup n) (v : SignedWord n) (F : Fin n → Fin n) :=
  fun x => evalWord G (fun h => conjugate G h (F x)) v

theorem lift_cost (v : SignedWord n) (hf : FixedCost G u F) :
    FixedCost G (v.length*(1+u+1)) (lift G v F) := by
  induction v with
  | nil => exact ⟨[],Nat.zero_le _,fun _ => rfl⟩
  | cons e v ih =>
    obtain ⟨g,b⟩ := e
    rw [List.length_cons,Nat.succ_mul v.length,Nat.add_comm (v.length*_)]
    cases b with
    | true => exact (conjugated hf g).mul ih
    | false => exact (conjugated hf g).inv.mul ih

theorem lift_unit (G : FinGroup n) (v : SignedWord n) (x : Fin n) (zero : F x = G.one) :
    lift G v F x = G.one := by
  unfold lift
  rw [zero]
  induction v with
  | nil => rfl
  | cons e v ih =>
    obtain ⟨g,b⟩ := e
    rw [evalWord,ih,G.mul_one]
    cases b with
    | true => exact conjugate_identity _ _
    | false => exact (congrArg G.inv (conjugate_identity G g)).trans (inv_one G)

/-! ## Switching to any target using the reader -/

/-- A word taking one fixed nonidentity value on success, and the identity on failure. -/
def Signal (G : FinGroup n) (u : Nat) (P : Fin n → Prop) :=
  ∃ z F, z ≠ G.one ∧ FixedCost G u F ∧ (∀ x, P x → F x = z) ∧
    ∀ x, ¬P x → F x = G.one

theorem Signal.mono (sig : Signal G u P) (le : u ≤ v) : Signal G v P := by
  obtain ⟨z,F,live,hf,on,off⟩ := sig
  exact ⟨z,F,live,hf.mono le,on,off⟩

theorem Signal.congr (sig : Signal G u P) (e : ∀ x, P x ↔ Q x) : Signal G u Q := by
  obtain ⟨z,F,live,hf,on,off⟩ := sig
  exact ⟨z,F,live,hf,fun x h => on _ ((e _).mpr h),
    fun x h => off _ (fun p => h ((e _).mp p))⟩

theorem Signal.negate [DecidablePred P] (sig : Signal G u P) :
    Signal G (1+u) (fun x => ¬P x) := by
  obtain ⟨z,F,live,hf,on,off⟩ := sig
  refine ⟨z,_,live,(fixed G z).mul hf.inv,?_,?_⟩
  · intro x h
    rw [off x h,inv_one,G.mul_one]
  · intro x h
    rw [on x (Decidable.byContradiction h),G.mul_inv]

def result (G : FinGroup n) (P : Fin n → Prop) [DecidablePred P] (y x : Fin n) :=
  if P x then y else G.one

def switchCost (a l u : Nat) := l*(a*(1+u+1)+1+(a*(1+u+1)))

/-- Turn one success value into an arbitrary requested value. Apply the
reader, routing each second-list entry along its own short conjugation
path. On failure, both lists coincide and the reader returns one. -/
theorem Signal.request [DecidablePred P] (sig : Signal G u P) (src : Source G S W) (y : Fin n) :
    FixedCost G (switchCost a W.length u) (result G P y) := by
  obtain ⟨z,F,live,hf,on,off⟩ := sig
  apply src.substitute
  · exact Nat.le_trans (Nat.succ_pos _) (Nat.le_add_right _ _)
  intro i
  obtain ⟨v,len,hit⟩ := src.short live i y
  have cost := (lift_cost v hf).mono (Nat.mul_le_mul_right _ len)
  apply ((cost.mul (fixed G (S i))).mul cost.inv).congr
  intro x
  change conjugate G (lift G v F x) (S i) = _
  by_cases h : P x
  · rw [lift,on x h,result,ite_eq_left h]
    exact hit
  · rw [lift_unit G v x (off x h),result,ite_eq_right h]

/-! ## Conjunction at constant multiplicative cost in a simple group -/

theorem noncomm (simple : SimpleQuotients.NonabelianSimple G) (left : z ≠ G.one) (right : w ≠ G.one) :
    ∃ g, SimpleQuotients.comm G z (conjugate G g w) ≠ G.one := by
  rcases Counting.casesOf (fun g => SimpleQuotients.comm G z (conjugate G g w) ≠ G.one) with yes|none
  · exact yes
  have central (x) : conjugate G z x = x := by
    have h := Minimal.comm_group G (fun y => y = z)
    have mem (g) : Minimal.Commutes G (fun y => y = z) (conjugate G g w) := by
      rintro y rfl
      exact (Counting.commuting _ _ _).mpr
        ((SimpleQuotients.comm_one _ _ _).mp (Decidable.byContradiction (none g))).symm
    obtain ⟨v,rfl⟩ := Powers.conjugates_generate simple.2 right x
    exact (Counting.commuting _ _ _).mpr ((Counting.commuting _ _ _).mp
      ((Powers.word_in h mem v) z rfl)).symm
  exact (left (Mixed.center simple central)).elim

theorem bracket_charge (pos : 0 < u) : u+(1+u+1)+u+(1+u+1) ≤ 8*u := by
  have three : 1+u+1 ≤ 3*u := by
    rw [Nat.succ_mul 2, Nat.two_mul]
    exact Nat.add_le_add (Nat.add_le_add_right pos _) pos
  have eight : 8*u = u+3*u+u+3*u := by
    rw [Nat.add_comm u,← Nat.succ_mul,← Nat.succ_mul,← Nat.add_mul]
  rw [eight]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left three _) _) three

/-- A commutator implements conjunction without requiring an Ore decomposition
of a specified target. Its actual success value is saved for the next level. -/
theorem combine (simple : SimpleQuotients.NonabelianSimple G) (pos : 0 < u)
    (hf : FixedCost G u F) (hh : FixedCost G u H) (left : z ≠ G.one) (right : w ≠ G.one) :
    ∃ t K, t ≠ G.one ∧ FixedCost G (8*u) K ∧
      (∀ x, F x = z → H x = w → K x = t) ∧
      (∀ x, F x = G.one ∨ H x = G.one → K x = G.one) := by
  obtain ⟨g,live⟩ := noncomm simple left right
  have b := conjugated hh g
  have cost := (((hf.mul b).mul hf.inv).mul b.inv).mono (bracket_charge pos)
  refine ⟨_,fun x => SimpleQuotients.comm G (F x) (conjugate G g (H x)),live,cost,?_,?_⟩
  · intro x a c
    dsimp only
    rw [a,c]
  · intro x e
    dsimp only
    rcases e with h|h
    · rw [h,Mixed.left_zero]
    · rw [h,conjugate_identity,Mixed.right_zero]

theorem Signal.and [DecidablePred P] (simple : SimpleQuotients.NonabelianSimple G)
    (pos : 0 < u) (a : Signal G u P) (b : Signal G u Q) :
    Signal G (8*u) (fun x => P x ∧ Q x) := by
  obtain ⟨z,F,hz,hf,yes,no⟩ := a
  obtain ⟨w,H,hw,hh,on,off⟩ := b
  obtain ⟨t,K,ht,hk,ok,zero⟩ := combine simple pos hf hh hz hw
  refine ⟨t,K,ht,hk,fun x h => ok x (yes x h.1) (on x h.2),?_⟩
  intro x e
  by_cases p : P x
  · exact zero x (.inr (off x (fun q => e ⟨p,q⟩)))
  · exact zero x (.inl (no x p))

/-! ## Balanced rejection tests over a finite list -/

def Guard (G : FinGroup n) (u : Nat) (P Q : Fin n → Prop) :=
  ∃ z F, z ≠ G.one ∧ FixedCost G u F ∧ (∀ x, P x → F x = z) ∧
    ∀ x, Q x → F x = G.one

theorem blank (simple : SimpleQuotients.NonabelianSimple G) (pos : 0 < u)
    (no : ∀ x, ¬Q x) : Guard G u P Q := by
  obtain ⟨x,y,ne⟩ := simple.1
  have live : x ≠ G.one := by
    intro h; rw [h,G.one_mul,G.mul_one] at ne; exact ne rfl
  exact ⟨x,_,live,(fixed G x).mono pos,fun _ _ => rfl,fun i h => (no i h).elim⟩

theorem tree (simple : SimpleQuotients.NonabelianSimple G) (pos : 0 < u)
    (bad : Fin a → Fin n → Prop) (leaves : ∀ i, Guard G u P (bad i))
    (xs : List (Fin a)) (fit : xs.length ≤ 2^t) :
    Guard G (8^t*u) P (fun x => ∃ i ∈ xs, bad i x) := by
  induction t generalizing xs with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    cases xs with
    | nil => exact blank simple pos (fun _ ⟨_,h,_⟩ => List.not_mem_nil h)
    | cons i xs =>
      cases xs with
      | cons j ys => exact (Nat.not_le_of_lt (Nat.succ_lt_succ (Nat.succ_pos _)) fit).elim
      | nil =>
        obtain ⟨z,F,h,k,on,off⟩ := leaves i
        refine ⟨z,F,h,k,on,?_⟩
        rintro x ⟨j,hj,b⟩
        cases hj with
        | head => exact off _ b
        | tail _ e => exact (List.not_mem_nil e).elim
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_two] at fit
    obtain ⟨ys,zs,rfl,ly,lz⟩ := Signature.halve xs fit
    obtain ⟨b,F,live,hf,y,n⟩ := ih ys ly
    obtain ⟨c,H,ne,hh,on,off⟩ := ih zs lz
    obtain ⟨e,K,he,hk,ok,no⟩ := combine simple (Nat.mul_pos (Nat.pow_pos (by decide)) pos)
      hf hh live ne
    rw [Nat.pow_succ,Nat.mul_comm (8^t),Nat.mul_assoc]
    refine ⟨e,K,he,hk,fun x h => ok x (y x h) (on x h),?_⟩
    rintro x ⟨i,hi,bad⟩
    apply no
    rcases List.mem_append.mp hi with l|r
    · exact .inl (n x ⟨i,l,bad⟩)
    · exact .inr (off x ⟨i,r,bad⟩)

def treeCost (a u : Nat) := (2*a)^3*u

theorem test_all (simple : SimpleQuotients.NonabelianSimple G) (nonempty : 0 < a) (pos : 0 < u)
    (bad : Fin a → Fin n → Prop) (leaves : ∀ i, Guard G u P (bad i))
    (seen : ∀ x, ¬P x → ∃ i, bad i x) : Signal G (treeCost a u) P := by
  obtain ⟨t,_,fit,low⟩ := Signature.ceil nonempty (Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨z,F,h,k,on,off⟩ := tree simple pos bad leaves (Catalog.points a)
    (Nat.le_trans (Nat.le_of_eq (catalog_points_length a)) fit)
  have size := Nat.pow_le_pow_left (Nat.le_of_lt low) 3
  rw [← Nat.pow_mul,Nat.mul_comm t 3,Nat.pow_mul 2 3] at size
  refine ⟨z,F,h,k.mono (Nat.mul_le_mul_right _ size),on,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := seen x hx
  exact off x ⟨i,Catalog.point _,hi⟩

theorem equality (src : Source G S W) (hf : FixedCost G u F)
    (range : ∀ x, ∃ i, F x = S i) (z : Fin n) :
    Signal G (treeCost a (u+1)) (fun x => F x = z) := by
  apply test_all src.simple src.nonempty (Nat.succ_pos _)
    (fun i x => F x = S i ∧ z ≠ S i)
  · intro i
    by_cases e : z = S i
    · exact blank src.simple (Nat.succ_pos _) (fun _ h => h.2 e)
    refine ⟨G.mul z (G.inv (S i)),_,fun k => e ((SimpleQuotients.ratio_one _ _ _).mp k),
      hf.mul (fixed G (S i)).inv,?_,?_⟩
    · intro x h; rw [h]
    · intro x h; rw [h.1,G.mul_inv]
  · intro x h
    obtain ⟨i,hi⟩ := range x
    exact ⟨i,hi,fun e => h (hi.trans e.symm)⟩

/-! ## The first positive return on a conjugation orbit -/

def Z (G : FinGroup n) (z : Fin n) (k : Nat) (x : Fin n) :=
  conjugate G (gp G x k) z

theorem period_at (G : FinGroup n) (z x : Fin n) (eq : Z G z j x = z) (p r : Nat) :
    Z G z (j*p+r) x = Z G z r x := by
  have all (k : Nat) : Z G z (j*k) x = z := by
    induction k with
    | zero => rw [Nat.mul_zero]; exact conjugate_one _ _
    | succ k ih =>
      rw [Nat.mul_succ,Z,gp_add,conjugate_mul]
      change conjugate G _ (Z G z j x) = _
      rw [eq]
      exact ih
  rw [Nat.add_comm,Z,gp_add,conjugate_mul]
  exact congrArg _ (all p)

/-- The index is zero based. Its return time is the positive number j+1. -/
def First (G : FinGroup n) (z : Fin n) (j : Fin a) (x : Fin n) :=
  Z G z (j.val+1) x = z ∧ ∀ l : Fin a, l.val < j.val → Z G z (l.val+1) x ≠ z

instance firstDec (G : FinGroup n) (z : Fin n) (j : Fin a) : DecidablePred (First G z j) := by
  intro x
  unfold First
  infer_instance

theorem first_unique {i j : Fin a} {x} (hi : First G z i x) (hj : First G z j x) : i = j :=
  Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt (fun e => hi.2 _ e hj.1))
    (Nat.le_of_not_lt (fun e => hj.2 _ e hi.1)))

theorem Source.returns (src : Source G S W) (i : Fin a) (x : Fin n) :
    ∃ k, k < a ∧ Z G (S i) (k+1) x = S i := by
  obtain ⟨c,hc,_⟩ := src.labels i
  let f := fun p => c (G.inv (gp G x p))
  have value (p) : S (f p) = Z G (S i) p x := by
    unfold f
    rw [hc,inv_inv,Z]
  obtain ⟨p,q,lt,le,e⟩ := SWP.repetition a (fun j => (f j).val) (fun j _ => (f j).isLt)
  have eq := (value p).symm.trans ((congrArg S (Fin.ext e)).trans (value q))
  obtain ⟨k,hk⟩ := SWP.gap lt
  have h : p+(k+1) = q := by rw [Nat.add_comm k,← Nat.add_assoc]; exact hk
  refine ⟨k,Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_of_eq h) le),?_⟩
  rw [← h,Z,Z,gp_add,conjugate_mul] at eq
  have undo (y) : conjugate G (G.inv (gp G x p)) (conjugate G (gp G x p) y) = y := by
    rw [← conjugate_mul,G.inv_mul,conjugate_one]
  exact (undo _).symm.trans ((congrArg (conjugate G (G.inv (gp G x p))) eq.symm).trans (undo _))

theorem Source.first (src : Source G S W) (i : Fin a) (x : Fin n) :
    ∃ j : Fin a, First G (S i) j x := by
  obtain ⟨k,lt,e⟩ := src.returns i x
  obtain ⟨j,hj,small⟩ := Affine.least (fun p => Z G (S i) (p+1) x = S i) (i:=k) e
  exact ⟨⟨j,Nat.lt_of_le_of_lt (small _ e) lt⟩,hj,
    fun l hl eq => Nat.not_le_of_lt hl (small _ eq)⟩

theorem reduce (G : FinGroup n) (z : Fin n) (j : Fin a) (k : Nat) :
    ∃ r, r < a ∧ ∀ x, First G z j x → Z G z k x = Z G z r x := by
  obtain ⟨p,r,e,lt⟩ := Affine.remainder (Nat.succ_pos j.val) k
  refine ⟨r,Nat.lt_of_lt_of_le lt j.isLt,?_⟩
  intro x hx
  rw [e]
  exact period_at G z x hx.1 p r

/-! ## Exact tests for the first return and the value of a power -/

theorem variable_power (G : FinGroup n) (j : Nat) : FixedCost G j (fun x => gp G x j) := by
  induction j with
  | zero => exact ⟨[],Nat.le_refl _,fun _ => rfl⟩
  | succ j ih => exact ih.mul (input G)

theorem orbit_cost (G : FinGroup n) (z : Fin n) (le : j ≤ a) :
    FixedCost G (a+1+a) (Z G z j) := by
  have k := (variable_power G j).mono le
  exact (k.mul (fixed G z)).mul k.inv

def eqCost (a : Nat) := treeCost a (a+1+a+1)

theorem Source.equals (src : Source G S W) (i : Fin a) (le : j ≤ a) (z : Fin n) :
    Signal G (eqCost a) (fun x => Z G (S i) j x = z) := by
  apply equality src (orbit_cost G _ le) _ z
  intro x
  obtain ⟨k,hk⟩ := src.normal (gp G x j) i
  exact ⟨k,hk.symm⟩

def earlierCost (a : Nat) := treeCost a (1+eqCost a)

theorem Source.no_earlier (src : Source G S W) (i j : Fin a) :
    Signal G (earlierCost a)
      (fun x => ∀ l : Fin a, l.val < j.val → Z G (S i) (l.val+1) x ≠ S i) := by
  have pos : 0 < 1+eqCost a := Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)
  apply test_all src.simple src.nonempty pos
    (fun l x => l.val < j.val ∧ Z G (S i) (l.val+1) x = S i)
  · intro l
    by_cases lt : l.val < j.val
    · obtain ⟨z,F,live,hf,yes,no⟩ := (src.equals i (show l.val+1 ≤ a from l.isLt) (S i)).negate
      exact ⟨z,F,live,hf,fun x h => yes x (h l lt),
        fun x h => no x (fun ne => ne h.2)⟩
    · exact blank src.simple pos (fun _ h => lt h.1)
  · intro x h
    rcases Counting.casesOf (fun l : Fin a => l.val < j.val ∧
      Z G (S i) (l.val+1) x = S i) with hit|none
    · exact hit
    · exact (h (fun l e v => none l ⟨e,v⟩)).elim

def firstCost (a : Nat) := 8*(eqCost a+earlierCost a+1)

theorem Source.first_signal (src : Source G S W) (i j : Fin a) :
    Signal G (firstCost a) (First G (S i) j) := by
  have a1 := (src.equals i (show j.val+1 ≤ a from j.isLt) (S i)).mono
    (Nat.le_succ_of_le (Nat.le_add_right _ (earlierCost a)))
  have a2 := (src.no_earlier i j).mono (Nat.le_succ_of_le (Nat.le_add_left _ (eqCost a)))
  exact Signal.and src.simple (Nat.succ_pos _) a1 a2

def pass (G : FinGroup n) (S : Fin a → Fin n) (i j y : Fin a) (k : Nat) (x : Fin n) :=
  First G (S i) j x ∧ Z G (S i) k x = S y

instance passDec (G : FinGroup n) (S : Fin a → Fin n) (i j y : Fin a) (k : Nat) :
    DecidablePred (pass G S i j y k) := by
  intro x
  unfold pass
  infer_instance

def passCost (a : Nat) := 8*(firstCost a+eqCost a+1)

theorem Source.select (src : Source G S W) (i j y : Fin a) (k : Nat) :
    Signal G (passCost a) (pass G S i j y k) := by
  obtain ⟨r,lt,e⟩ := reduce G (S i) j k
  have a1 := (src.first_signal i j).mono (Nat.le_succ_of_le (Nat.le_add_right _ (eqCost a)))
  have a2 := (src.equals i (Nat.le_of_lt lt) (S y)).mono
    (Nat.le_succ_of_le (Nat.le_add_left _ (firstCost a)))
  apply (Signal.and src.simple (Nat.succ_pos _) a1 a2).congr
  intro x
  exact ⟨fun h => ⟨h.1,(e x h.1).trans h.2⟩,fun h => ⟨h.1,(e x h.1).symm.trans h.2⟩⟩

/-! ## Recovering a conjugate by a product with a single selected value -/

def product (G : FinGroup n) : (m : Nat) → (Fin m → Fin n) → Fin n
  | 0, _ => G.one
  | m+1, f => G.mul (product G m (fun i => f i.castSucc)) (f (Fin.last m))

theorem product_cost (f : Fin m → Fin n → Fin n) (h : ∀ i, FixedCost G u (f i)) :
    FixedCost G (m*u) (fun x => product G m (fun i => f i x)) := by
  induction m with
  | zero => exact ⟨[],Nat.zero_le _,fun _ => rfl⟩
  | succ m ih =>
    rw [Nat.succ_mul]
    exact (ih (fun i => f i.castSucc) (fun i => h i.castSucc)).mul (h (Fin.last m))

theorem product_blank (f : Fin m → Fin n) (h : ∀ i, f i = G.one) :
    product G m f = G.one := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [product,ih _ (fun i => h i.castSucc),G.one_mul,h]

theorem product_at (f : Fin m → Fin n) (j : Fin m) (h : ∀ i, i ≠ j → f i = G.one) :
    product G m f = f j := by
  induction m with
  | zero => exact (Nat.not_lt_zero _ j.isLt).elim
  | succ m ih =>
    rw [product]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt) with last|lt
    · rw [show j = Fin.last m from Fin.ext last] at h ⊢
      rw [product_blank (G := G),G.one_mul]
      intro i
      exact h i.castSucc (fun e => (Nat.ne_of_lt i.isLt) (congrArg Fin.val e))
    · let t : Fin m := ⟨j.val,lt⟩
      rw [h (Fin.last m) (fun e => Nat.ne_of_gt lt (congrArg Fin.val e)),G.mul_one]
      exact ih (fun i => f i.castSucc) t
        (fun i ne => h i.castSucc (fun e => ne (Fin.ext (congrArg (@Fin.val (m+1)) e))))

def rowCost (a l : Nat) := a*switchCost a l (passCost a)

theorem Source.at_return (src : Source G S W) (i j : Fin a) (k : Nat) :
    FixedCost G (rowCost a W.length)
      (fun x => if First G (S i) j x then Z G (S i) k x else G.one) := by
  let f := fun y => result G (pass G S i j y k) (S y)
  apply (product_cost f (fun y => (src.select i j y k).request src (S y))).congr
  intro x
  by_cases hit : First G (S i) j x
  · obtain ⟨y,e⟩ := src.normal (gp G x k) i
    change S y = Z G (S i) k x at e
    rw [ite_eq_left hit,product_at (G := G) _ y]
    · exact (ite_eq_left (show pass G S i j y k x from ⟨hit,e.symm⟩)).trans e
    · intro t ne
      exact ite_eq_right (show ¬ pass G S i j t k x from fun h => ne (src.distinct _ _ (h.2.symm.trans e.symm)))
  · rw [ite_eq_right hit]
    exact product_blank _ (fun y => ite_eq_right (show ¬ pass G S i j y k x from fun h => hit h.1))

theorem Source.orbit (src : Source G S W) (i : Fin a) (k : Nat) :
    FixedCost G (a*rowCost a W.length) (Z G (S i) k) := by
  let f := fun j : Fin a => fun x => if First G (S i) j x then Z G (S i) k x else G.one
  apply (product_cost f (fun j => src.at_return i j k)).congr
  intro x
  obtain ⟨j,hj⟩ := src.first i x
  rw [product_at (G := G) _ j]
  · exact ite_eq_left hj
  · intro t ne
    exact ite_eq_right (fun ht : First G (S i) t x => ne (first_unique ht hj))

end SWP.Integer
