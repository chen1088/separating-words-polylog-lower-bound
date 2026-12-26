import SWP.S03GroupWords.SimpleGroups.Interval
import SWP.S05SimpleGroups.Signature

/-! # Readers, mixed coefficients and the power suffix -/

namespace SWP.Mixed
open SWP.PositiveWalk SWP.Sampling SWP.Interval
open SWP.Affine (gp gp_one gp_add gp_mul)
variable {n a b k u l r p q t : Nat} {G : FinGroup n} {S : Fin a → Fin n}

/-- Index in the shared ordering, second-list bit, positive-sign bit. -/
abbrev Letter (a : Nat) := Fin a × Bool × Bool
abbrev Word (a : Nat) := List (Letter a)

def readLetter (G : FinGroup n) (S : Fin a → Fin n) (x : Fin n) (e : Letter a) :=
  let z := if e.2.1 then conjugate G x (S e.1) else S e.1
  if e.2.2 then z else G.inv z

def eval (G : FinGroup n) (S : Fin a → Fin n) (x : Fin n) : Word a → Fin n
  | [] => G.one
  | e::w => G.mul (readLetter G S x e) (eval G S x w)

def Reader (G : FinGroup n) (S : Fin a → Fin n) (w : Word a) :=
  ∀ x, eval G S x w = x

def Closed (G : FinGroup n) (S : Fin a → Fin n) :=
  ∀ i, ∃ j, S j = G.inv (S i)

/-- A simultaneous position prescription, with starting and target
positions allowed to be arbitrary signed integers. -/
def Prescribe (G : FinGroup n) (S : Fin a → Fin n) (l : Nat) :=
  ∀ i j z, ∃ c : Fin l → Fin n, ∀ x, ordered G i l c x = B G j (S z) x

def applyCoeffs (G : FinGroup n) (x : Fin n) : List (Fin n) → Fin n
  | [] => G.one
  | z::cs => G.mul (G.mul x z) (applyCoeffs G x cs)

/-- The final coefficient is the identity and contributes one occurrence. -/
def Identity (G : FinGroup n) (b : Nat) :=
  ∃ cs : List (Fin n), cs.length+1 = b ∧ ∀ x, applyCoeffs G x (cs++[G.one]) = G.one

def run (G : FinGroup n) (x : Fin n) (p : Nat) : List (Fin n) → Fin n
  | [] => G.one
  | z::cs => G.mul (B G (.ofNat (p+1)) z x) (run G x (p+1) cs)

theorem run_append (G : FinGroup n) (x : Fin n) (p : Nat) (cs ds : List (Fin n)) :
    run G x p (cs++ds) = G.mul (run G x p cs) (run G x (p+cs.length) ds) := by
  induction cs generalizing p with
  | nil => exact (G.one_mul _).symm
  | cons z cs ih =>
    rw [List.cons_append, run, run, ih, G.mul_assoc, List.length_cons, Nat.add_right_comm p 1,
      Nat.add_assoc]

/-- Moving every occurrence to the right gives its exact power as suffix. -/
theorem collect (G : FinGroup n) (x : Fin n) (p : Nat) (cs : List (Fin n)) :
    G.mul (gp G x p) (applyCoeffs G x cs) =
      G.mul (run G x p cs) (gp G x (p+cs.length)) := by
  induction cs generalizing p with
  | nil => exact (G.mul_one _).trans (G.one_mul _).symm
  | cons z cs ih =>
    rw [applyCoeffs,run,List.length_cons,← G.mul_assoc,← G.mul_assoc,
      ← show gp G x (p+1) = G.mul (gp G x p) x from rfl,
      G.mul_assoc, G.mul_assoc, Nat.add_comm cs.length 1, ← Nat.add_assoc, ← ih]
    change G.mul _ _ = G.mul (conjugate G (gp G x (p+1)) z) _
    rw [conjugate,G.mul_assoc (G.mul _ z),← G.mul_assoc (G.inv _),G.inv_mul,
      G.one_mul,G.mul_assoc]

theorem suffices_prefix (G : FinGroup n) (cs : List (Fin n)) (len : cs.length+1 = b)
    (h : ∀ x, run G x 0 cs = G.inv (gp G x b)) : Identity G b := by
  refine ⟨cs,len,?_⟩
  intro x
  have eq := collect G x 0 (cs++[G.one])
  rw [gp,G.one_mul,run_append,h,List.length_append,← len,Nat.zero_add,Nat.zero_add] at eq
  have last : run G x cs.length [G.one] = G.one := by
    rw [run,run,G.mul_one,B,conjugate_identity]
  rw [last,G.mul_one] at eq
  exact eq.trans (G.inv_mul _)

/-! ## A block for a signed letter on either list -/

def block : (l : Nat) → (Fin l → Fin n) → List (Fin n)
  | 0,_ => []
  | l+1,c => block l (fun j => c j.castSucc) ++ [c (Fin.last l)]

theorem size (c : Fin l → Fin n) : (block l c).length = l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [block, List.length_append, ih]; rfl

theorem at_position (G : FinGroup n) (x : Fin n) (p : Nat) (c : Fin l → Fin n) :
    run G x p (block l c) = ordered G (.ofNat (p+1)) l c x := by
  have shift (q : Nat) : move (.ofNat (p+1)) q = .ofNat (p+q+1) := by
    induction q with
    | zero => rfl
    | succ q ih => exact congrArg (fun z : Int => z+1) ih
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [block,run_append,size,ih,run,run,G.mul_one,ordered,shift]

def neg (b : Nat) : Int := match b with
  | 0 => .ofNat 0
  | k+1 => .negSucc k

theorem power_neg (G : FinGroup n) (x : Fin n) (b : Nat) :
    power G x (neg b) = G.inv (gp G x b) := by
  cases b with
  | zero => exact (inv_one G).symm
  | succ k => rfl

theorem source (closed : Closed G S) (e : Letter a) (b : Nat) :
    ∃ j i, ∀ x, readLetter G S (G.inv (gp G x b)) e = B G j (S i) x := by
  obtain ⟨i,t,s⟩ := e
  obtain ⟨k,eq⟩ := closed i
  cases t <;> cases s
  · refine ⟨0,k,?_⟩
    intro x
    change G.inv (S i) = conjugate G G.one (S k)
    rw [conjugate_one,eq]
  · exact ⟨0,i,fun _ => (conjugate_one _ _).symm⟩
  · refine ⟨neg b,k,?_⟩
    intro x
    change G.inv (conjugate G (G.inv (gp G x b)) (S i)) = _
    rw [B,power_neg,eq,conjugate_inverse]
  · refine ⟨neg b,i,?_⟩
    intro x
    rw [B,power_neg]
    rfl

theorem realize (closed : Closed G S) (pos : Prescribe G S l) (e : Letter a) (p b : Nat) :
    ∃ cs : List (Fin n), cs.length = l ∧
      ∀ x, run G x p cs = readLetter G S (G.inv (gp G x b)) e := by
  obtain ⟨j,i,eq⟩ := source closed e b
  obtain ⟨c,h⟩ := pos (.ofNat (p+1)) j i
  exact ⟨block l c,size c,fun x => (at_position G x p c).trans ((h x).trans (eq x).symm)⟩

/-! ## Mixed identities at every sufficiently large exact length -/

theorem fill (closed : Closed G S) (pos : Prescribe G S l) (w : Word a) (p b : Nat) :
    ∃ cs : List (Fin n), cs.length = w.length*l ∧
      ∀ x, run G x p cs = eval G S (G.inv (gp G x b)) w := by
  induction w generalizing p with
  | nil => exact ⟨[],(Nat.zero_mul l).symm,fun _ => rfl⟩
  | cons e w ih =>
    obtain ⟨u,len,spec⟩ := realize closed pos e p b
    obtain ⟨v,lv,ok⟩ := ih (p+u.length)
    refine ⟨u++v,?_,?_⟩
    · rw [List.length_append,len,lv,List.length_cons,Nat.succ_mul w.length,Nat.add_comm]
    · intro x
      rw [run_append,spec,ok,eval]

theorem padding (G : FinGroup n) (x : Fin n) (p k : Nat) :
    run G x p (List.replicate k G.one) = G.one := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,run,ih,B,conjugate_identity,G.one_mul]

theorem pad_size {X : Type} (x : X) (k : Nat) : (List.replicate k x).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.length_cons,ih]

/-- Lemma 3.12. Each block is fixed before the input x. The strict
inequality guarantees the final coefficient, even when there is no other slack. -/
theorem mixed {w : Word a} (closed : Closed G S) (pos : Prescribe G S l)
    (reader : Reader G S w) (long : w.length*l < b) : Identity G b := by
  obtain ⟨cs,len,ok⟩ := fill closed pos w 0 b
  obtain ⟨k,hk⟩ := SWP.gap long
  apply suffices_prefix G (cs ++ List.replicate k G.one)
  · rw [List.length_append,len,pad_size,← hk,Nat.add_right_comm (w.length*l) 1]
  · intro x
    rw [run_append,ok,padding,G.mul_one,reader]

section
open Counting

/-! ## A simultaneous period for the full list of constants -/

theorem gp_unit (G : FinGroup n) (k : Nat) : gp G G.one k = G.one := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gp,ih,G.mul_one]

theorem first_return (G : FinGroup n) (x : Fin n) :
    ∃ k, 0 < k ∧ gp G x k = G.one ∧
      ∀ i j : Fin k, gp G x i.val = gp G x j.val → i = j := by
  obtain ⟨q,pos,ret⟩ := Minimal.power_return G x
  obtain ⟨k,⟨pk,rk⟩,small⟩ := Affine.least (fun t => 0 < t ∧ gp G x t = G.one)
    (i:=q) ⟨pos,ret⟩
  have no (i j : Fin k) (lt : i.val < j.val) (eq : gp G x i.val = gp G x j.val) : False := by
    obtain ⟨r,e⟩ := SWP.gap lt
    have e' : i.val + (1+r) = j.val := (Nat.add_assoc i.val 1 r).symm.trans e
    have h : gp G x (1+r) = G.one := by
      apply cancel_left G (x:=gp G x i.val)
      rw [← gp_add,e',G.mul_one,eq]
    have le := small (1+r) ⟨Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right _ _),h⟩
    have too := Nat.le_trans le (Nat.le_add_left (1+r) i.val)
    rw [e'] at too
    exact Nat.not_lt_of_le too j.isLt
  refine ⟨k,pk,rk,?_⟩
  intro i j eq
  exact Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt (fun h => no j i h eq.symm))
    (Nat.le_of_not_gt (fun h => no i j h eq)))

/-- A common period of every coordinate, obtained from the order of the
cyclic subgroup by the finite coset formula. -/
theorem period (G : FinGroup n) (x : Fin n) : gp G x n = G.one := by
  obtain ⟨k,pos,ret,inj⟩ := first_return G x
  let f := fun i : Fin k => gp G x i.val
  let P := fun y => ∃ i, f i = y
  let _ : DecidablePred P := fun y => existsDec (fun i => f i = y)
  have all (j : Nat) : P (gp G x j) := by
    obtain ⟨i,e⟩ := Affine.gp_mod pos ret j
    exact ⟨i,e.symm⟩
  have sub : FiniteSubgroup G P := by
    refine ⟨all 0,?_,?_⟩
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      unfold f
      rw [← gp_add]
      exact all _
    · rintro _ ⟨i,rfl⟩
      unfold f
      rw [Affine.gp_inv ret (Nat.le_of_lt i.isLt)]
      exact all _
  have count : k = coreCard P := by
    have e := fiber_constant (P:=fun _ => True) (Q:=P) (c:=1) f
      (fun i _ => ⟨i,rfl⟩) (by
        rintro _ ⟨i,rfl⟩
        exact card_single i (fun j => ⟨fun h => inj j i h.2,fun h =>
          ⟨True.intro,congrArg f h⟩⟩))
    rwa [card_full (fun _ => True.intro),Nat.one_mul] at e
  have div := Section.full_index sub
  rw [← count] at div
  have h := gp_mul G x k (Section.index G CosetWords.Whole P)
  rw [← div,ret,gp_unit] at h
  exact h

end

/-! ## Simultaneous placement in every interval of group order length -/

theorem mod_order (G : FinGroup n) (p : Nat) :
    ∃ i : Fin n, ∀ x, gp G x p = gp G x i.val := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) G.one.isLt
  obtain ⟨k,r,e,lt⟩ := Affine.remainder pos p
  refine ⟨⟨r,lt⟩,?_⟩
  intro x
  rw [e,gp_add,gp_mul,period,gp_unit,G.one_mul]

theorem residue (G : FinGroup n) (i : Int) :
    ∃ p : Fin n, ∀ x, power G x i = gp G x p.val := by
  cases i with
  | ofNat k => exact mod_order G k
  | negSucc k =>
    obtain ⟨r,e⟩ := mod_order G (k+1)
    obtain ⟨p,h⟩ := mod_order G (n-r.val)
    refine ⟨p,?_⟩
    intro x
    rw [power,e,Affine.gp_inv (period G x) (Nat.le_of_lt r.isLt),h]

theorem power_move (G : FinGroup n) (x : Fin n) (i : Int) (p : Nat) :
    power G x (move i p) = G.mul (power G x i) (gp G x p) := by
  obtain ⟨r,e⟩ := residue G i
  induction p with
  | zero => exact (G.mul_one _).symm
  | succ p ih =>
    rw [move,power_add,ih,e,← gp_add,← gp_add,← Nat.add_assoc,
      Nat.add_comm _ 1,gp_add G x 1,gp_one]

/-- One offset works for the whole group, also for negative i or j. -/
theorem offset (G : FinGroup n) (i j : Int) :
    ∃ p : Fin n, ∀ x, power G x (move i p.val) = power G x j := by
  obtain ⟨u,a⟩ := residue G i
  obtain ⟨v,b⟩ := residue G j
  obtain ⟨p,h⟩ := mod_order G (n-u.val+v.val)
  refine ⟨p,?_⟩
  intro x
  rw [power_move,a,b,← h,← gp_add,← Nat.add_assoc,Nat.add_sub_of_le
    (Nat.le_of_lt u.isLt),gp_add,period,G.one_mul]

theorem blank (G : FinGroup n) (i : Int) (l : Nat) (x) :
    ordered G i l (fun _ => G.one) x = G.one := by
  induction l with
  | zero => rfl
  | succ l ih => rw [ordered,ih,B,conjugate_identity,G.one_mul]

theorem place (G : FinGroup n) (i : Int) (p : Fin l) (z : Fin n) :
    ∃ c : Fin l → Fin n, ∀ x, ordered G i l c x = B G (move i p.val) z x := by
  induction l with
  | zero => exact (Nat.not_lt_zero _ p.isLt).elim
  | succ l ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p.isLt) with e|lt
    · let c := fun _ : Fin l => G.one
      refine ⟨Catalog.snoc c z,?_⟩
      intro x
      rw [ordered,ordered_congr G i (earlier c z),last,e]
      unfold c
      rw [blank,G.one_mul]
    · obtain ⟨c,hc⟩ := ih ⟨p.val,lt⟩
      refine ⟨Catalog.snoc c G.one,?_⟩
      intro x
      rw [ordered,ordered_congr G i (earlier c G.one),last,hc,
        show B G (move i l) G.one x = G.one from conjugate_identity G _,G.mul_one]

theorem prescribe (G : FinGroup n) (S : Fin a → Fin n) : Prescribe G S n := by
  intro i j z
  obtain ⟨p,hp⟩ := offset G i j
  obtain ⟨c,hc⟩ := place G i p (S z)
  refine ⟨c,?_⟩
  intro x
  rw [hc,B,hp,B]

/-! ## Word operations and their exact evaluation -/

theorem append (G : FinGroup n) (S : Fin a → Fin n) (x : Fin n) (w v : Word a) :
    eval G S x (w++v) = G.mul (eval G S x w) (eval G S x v) := by
  induction w with
  | nil => exact (G.one_mul _).symm
  | cons e w ih => rw [List.cons_append,eval,eval,ih,G.mul_assoc]

def flip (e : Letter a) : Letter a := (e.1,e.2.1,!e.2.2)

def rev : Word a → Word a
  | [] => []
  | e::w => rev w ++ [flip e]

theorem rev_length (w : Word a) : (rev w).length = w.length := by
  induction w with
  | nil => rfl
  | cons e w ih => rw [rev,List.length_append,ih]; rfl

theorem rev_eval (G : FinGroup n) (S : Fin a → Fin n) (x : Fin n) (w : Word a) :
    eval G S x (rev w) = G.inv (eval G S x w) := by
  induction w with
  | nil => exact (inv_one G).symm
  | cons e w ih =>
    rw [rev,append,ih,eval,eval,eval,G.mul_one,inv_mul_rev]
    obtain ⟨i,b,t⟩ := e
    cases t with
    | true => rfl
    | false => exact congrArg (G.mul _) (inv_inv G _).symm

def bracket (w v : Word a) := w ++ v ++ rev w ++ rev v

theorem bracket_eval (G : FinGroup n) (S : Fin a → Fin n) (x : Fin n) (w v : Word a) :
    eval G S x (bracket w v) = SimpleQuotients.comm G (eval G S x w) (eval G S x v) := by
  rw [bracket,append,append,append,rev_eval,rev_eval]
  rfl

theorem bracket_cost {w v : Word a} (hw : w.length ≤ k) (hv : v.length ≤ k) :
    (bracket w v).length ≤ 4*k := by
  rw [bracket,List.length_append,List.length_append,List.length_append,
    rev_length,rev_length]
  have eq : 4*k = k+k+k+k := by rw [Nat.succ_mul 3, Nat.succ_mul 2, Nat.two_mul]
  rw [eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hw hv) hw) hv

theorem left_zero (G : FinGroup n) (x : Fin n) : SimpleQuotients.comm G G.one x = G.one := by
  rw [SimpleQuotients.comm,conjugate_one,G.mul_inv]

theorem right_zero (G : FinGroup n) (x : Fin n) : SimpleQuotients.comm G x G.one = G.one := by
  rw [SimpleQuotients.comm,conjugate_identity,inv_one,G.one_mul]

/-- Ore's assertion for this group, the external input A.2. -/
def Ore (G : FinGroup n) := ∀ z, ∃ x y, SimpleQuotients.comm G x y = z

/-! ## Assembling the full reader from two-input tests -/

/-- At one input x, request any value while forcing the identity at
one competing input. -/
def PairTest (G : FinGroup n) (S : Fin a → Fin n) (u : Nat) :=
  ∀ x y, x ≠ y → ∀ z, ∃ w : Word a, w.length ≤ u ∧ eval G S x w = z ∧ eval G S y w = G.one

theorem isolate (ore : Ore G) (sep : PairTest G S u)
    (const : ∀ z, ∃ w : Word a, w.length ≤ u ∧ ∀ x, eval G S x w = z)
    (xs : List (Fin n)) (fit : xs.length ≤ 2^t) (x z : Fin n) :
    ∃ w : Word a, w.length ≤ 4^t*u ∧ eval G S x w = z ∧
      ∀ y ∈ xs, x ≠ y → eval G S y w = G.one := by
  induction t generalizing xs z with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    obtain ⟨w,len,e⟩ := const z
    cases xs with
    | nil => exact ⟨w,len,e x,fun _ h => (List.not_mem_nil h).elim⟩
    | cons y ys =>
      cases ys with
      | cons v vs => exact (Nat.not_le_of_lt (Nat.succ_lt_succ (Nat.succ_pos _)) fit).elim
      | nil =>
        by_cases eq : x = y
        · refine ⟨w,len,e x,?_⟩
          rintro i hi ne
          cases hi with
          | head => exact (ne eq).elim
          | tail _ h => exact (List.not_mem_nil h).elim
        · obtain ⟨v,lv,hx,hy⟩ := sep x y eq z
          refine ⟨v,lv,hx,?_⟩
          intro i hi _
          cases hi with
          | head => exact hy
          | tail _ h => exact (List.not_mem_nil h).elim
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_two] at fit
    obtain ⟨ys,zs,rfl,ly,lz⟩ := Signature.halve xs fit
    obtain ⟨r,s,rfl⟩ := ore z
    obtain ⟨w,lw,hx,hy⟩ := ih ys ly r
    obtain ⟨v,lv,kx,kz⟩ := ih zs lz s
    refine ⟨bracket w v,?_,?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_comm (4^t),Nat.mul_assoc]
      exact bracket_cost lw lv
    · rw [bracket_eval,hx,kx]
    · intro i hi ne
      rw [bracket_eval]
      rcases List.mem_append.mp hi with h|h
      · rw [hy i h ne,left_zero]
      · rw [kz i h ne,right_zero]

theorem assemble (point : ∀ x z, ∃ w : Word a, w.length ≤ u ∧ eval G S x w = z ∧
      ∀ y, x ≠ y → eval G S y w = G.one) (xs : List (Fin n)) :
    ∃ w : Word a, w.length ≤ xs.length*u ∧ ∀ x ∈ xs, eval G S x w = x := by
  induction xs with
  | nil => exact ⟨[],Nat.zero_le _,fun _ h => (List.not_mem_nil h).elim⟩
  | cons x xs ih =>
    obtain ⟨v,lv,hv⟩ := ih
    obtain ⟨w,lw,hx,hy⟩ := point x (G.mul x (G.inv (eval G S x v)))
    refine ⟨w++v,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul xs.length,Nat.add_comm (xs.length*u)]
      exact Nat.add_le_add lw lv
    · intro y h
      rw [append]
      by_cases eq : x = y
      · subst y
        rw [hx,G.mul_assoc,G.inv_mul,G.mul_one]
      · rw [hy y eq,G.one_mul]
        cases h with
        | head => exact (eq rfl).elim
        | tail _ h => exact hv y h

theorem finite_reader (ore : Ore G) (sep : PairTest G S u)
    (const : ∀ z, ∃ w : Word a, w.length ≤ u ∧ ∀ x, eval G S x w = z) (fit : n ≤ 2^t) :
    ∃ w : Word a, w.length ≤ n*(4^t*u) ∧ Reader G S w := by
  let xs := Catalog.points n
  have len : xs.length = n := catalog_points_length _
  have good : xs.length ≤ 2^t := Nat.le_trans (Nat.le_of_eq len) fit
  have point (x z) : ∃ w : Word a, w.length ≤ 4^t*u ∧ eval G S x w = z ∧
      ∀ y, x ≠ y → eval G S y w = G.one := by
    obtain ⟨w,l,h,k⟩ := isolate ore sep const xs good x z
    exact ⟨w,l,h,fun y => k y (Catalog.point y)⟩
  obtain ⟨w,l,e⟩ := assemble point xs
  rw [len] at l
  exact ⟨w,l,fun x => e x (Catalog.point x)⟩

end SWP.Mixed
