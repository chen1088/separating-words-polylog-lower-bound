import SWP.S03GroupWords.SimpleGroups.AltRank

/-! # Computing the prefix sign with an involution -/

namespace SWP.Alt
open SWP.PositiveWalk SWP.Sampling SWP.Pure SWP.Cycles
open SWP.Support (Action Even)
open SWP.Mixed (eval)
open SWP.Affine (gp gp_one)
variable {n a m d k u v b r s t p h : Nat} {G : FinGroup n} {A : Action G d} {S : Fin a → Fin n}
  {F H : Fin n → Fin n} {c : Fin n → Fin m}

section

theorem Basis.involution (base : Basis A S) : ∃ g, G.mul g g = G.one ∧ g ≠ G.one := by
  obtain ⟨g,h,_⟩ := Segment.even_cycle (k:=0) base.alt
    (Nat.le_trans (by decide : 2^(0+1)+2 ≤ 10) base.big)
  have order : gp G g 2 = G.one := h.1
  rw [gp,gp_one] at order
  refine ⟨g,order,?_⟩
  intro e
  obtain ⟨j,eq⟩ := (show 2 ∣ 1 from h.2 1 ((gp_one G g).trans e))
  have pos : 0 < j := Periods.dvd_positive (by decide : 0 < 1)
    ⟨2,eq.trans (Nat.mul_comm _ _)⟩
  exact Nat.not_le_of_lt (by decide : 1 < 2)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ pos) (Nat.le_of_eq eq.symm))

def mark : Bool → Fin 2
  | false => ⟨0,by decide⟩
  | true => ⟨1,by decide⟩

theorem mark_inj {a b : Bool} (e : mark a = mark b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (Nat.noConfusion (show 0 = 1 from congrArg Fin.val e))
  · exact (Nat.noConfusion (show 1 = 0 from congrArg Fin.val e))
  · rfl

def bit (G : FinGroup n) (g : Fin n) : Bool → Fin n
  | false => G.one
  | true => g

variable {g : Fin n}

theorem bit_inj (live : g ≠ G.one) {a b : Bool} (e : bit G g a = bit G g b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (live e.symm).elim
  · exact (live e).elim
  · rfl

theorem bit_mul (square : G.mul g g = G.one) (a b : Bool) :
    G.mul (bit G g a) (bit G g b) = bit G g (Bool.xor a b) := by
  cases a <;> cases b
  · exact G.one_mul _
  · exact G.one_mul _
  · exact G.mul_one _
  · exact square

theorem Basis.carry_cost (base : Basis A S) (tags : Signs d) (square : G.mul g g = G.one)
    (le : k ≤ d) : Cost G S (k*d^rankCost) (fun x => bit G g (carry A tags x k)) := by
  induction k with
  | zero => exact ⟨[],Nat.zero_le _,fun _ => rfl⟩
  | succ k ih =>
    let i : Fin d := ⟨k,le⟩
    have flag : Cost G S (d^rankCost) (fun x => bit G g (tags i (label A i x))) := by
      apply base.rank_lookup i
      intro x y e
      dsimp only
      rw [e]
    rw [Nat.succ_mul k, Nat.add_comm (k*_)]
    apply (flag.mul (ih (Nat.le_of_succ_le le))).congr
    intro x
    exact (bit_mul square _ _).trans (congrArg (bit G g) (carry_step A tags x i).symm)

def current (A : Action G d) (tags : Signs d) (i : Fin d) (x : Fin n) :=
  mark (carry A tags x i.val)

theorem Basis.carry_probe (base : Basis A S) (tags : Signs d) (i : Fin d) :
    Probe G S (d^(rankCost+1)) (current A tags i) := by
  obtain ⟨g,square,live⟩ := base.involution
  have small := Nat.le_of_lt i.isLt
  have e := base.carry_cost tags square small
  rw [Nat.pow_succ,Nat.mul_comm]
  intro x y ne
  refine ⟨_,e.mono (Nat.mul_le_mul_right _ small),?_,?_⟩
  · exact fun _ _ h => congrArg _ (mark_inj h)
  · exact fun h => ne (congrArg mark (bit_inj live h))

end

section

/-! ## Even insertions and cancellation of adjacent parity corrections -/

def toggle (τ : Support.Flip d) (e : Bool) (i : Fin d) := if e then τ.act i else i

theorem toggle_sign (τ : Support.Flip d) (e : Bool) : Sign (toggle τ e) e := by
  cases e with
  | false => exact Support.even_id
  | true => exact ⟨[τ],0,rfl,fun _ => rfl⟩

theorem toggle_twice (τ : Support.Flip d) (e : Bool) (i : Fin d) :
    toggle τ e (toggle τ e i) = i := by
  cases e with
  | false => rfl
  | true => exact τ.twice i

def adjust (τ : Support.Flip d) (s : Signs d) (i r : Fin d) (prev : Bool) (j : Fin d) :=
  toggle τ (Bool.xor (s i r) prev) (insert i r (toggle τ prev j))

theorem Valid.even {tags : Signs d} (ok : Valid tags) (τ : Support.Flip d)
    (i r : Fin d) (le : r.val ≤ i.val) (prev : Bool) : Support.Even (adjust τ tags i r prev) := by
  have h := (toggle_sign τ (Bool.xor (tags i r) prev)).mul
    ((ok i r le).mul (toggle_sign τ prev))
  have eq (b : Bool) : Bool.xor b b = false := by cases b <;> rfl
  rw [eq] at h
  exact h

def stage (A : Action G d) (tags : Signs d) (τ : Support.Flip d)
    (i : Fin d) (x : Fin n) :=
  adjust τ tags i (label A i x) (carry A tags x i.val)

def Stages (A : Action G d) (tags : Signs d) (τ : Support.Flip d)
    (L : Fin d → Fin n → Fin n) :=
  ∀ i x j, A.act (L i x) j = stage A tags τ i x j

variable {tags : Signs d} {τ : Support.Flip d} {L : Fin d → Fin n → Fin n}

theorem stages (base : Basis A S) (ok : Valid tags) (τ : Support.Flip d) :
    ∃ L, Stages A tags τ L := by
  refine CosetWords.finite_selection (fun i (f : Fin n → Fin n) =>
    ∀ x j, A.act (f x) j = stage A tags τ i x j) ?_
  intro i
  refine CosetWords.finite_selection (fun x y => ∀ j, A.act y j = stage A tags τ i x j) ?_
  intro x
  exact base.alt.full _ (ok.even τ i _ (rank_le A i x) _)

def finalCost := stepCost 2 (rankCost+1)

/-- The selected word may ask for an arbitrary function of this one
corrected insertion. This will also read any padded factor position. -/
theorem Stages.lookup (h : Stages A tags τ L) (base : Basis A S) (i : Fin d)
    (f : Fin n → Fin n) : Cost G S (d^finalCost) (fun x => f (L i x)) := by
  have up := Nat.pow_le_pow_right base.pos (Nat.le_succ rankCost)
  have test := ((base.rank_test i).mono up).pair (base.carry_probe tags i)
  have size := Nat.mul_le_mul_left d base.two
  rw [← Nat.pow_two] at size
  apply test.polynomial base size (Nat.succ_pos _)
  intro x y e
  obtain ⟨u,v⟩ := Extract.unpack e
  apply congrArg f
  apply base.alt.faithful
  intro j
  rw [h,h,stage,stage,u,mark_inj v]

def corrected (A : Action G d) (tags : Signs d) (τ : Support.Flip d)
    (x : Fin n) (p : Nat) (j : Fin d) := toggle τ (carry A tags x p) (initial A x p j)

theorem Stages.step (h : Stages A tags τ L) (x : Fin n) (i j : Fin d) :
    A.act (L i x) (corrected A tags τ x i.val j) =
      corrected A tags τ x (i.val+1) j := by
  rw [h,stage,adjust,corrected,corrected,toggle_twice,carry_step,insertion]

end

section
variable {tags : Signs d} {τ : Support.Flip d} {L : Fin d → Fin n → Fin n}

/-! ## A single polynomial reader for the alternating group -/

def accumulated (G : FinGroup n) (L : Fin d → Fin n → Fin n) (x : Fin n) : Nat → Fin n
  | 0 => G.one
  | p+1 => if h : p < d then G.mul (L ⟨p,h⟩ x) (accumulated G L x p)
    else accumulated G L x p

theorem Stages.telescope (h : Stages A tags τ L) (le : p ≤ d) (x : Fin n) (j : Fin d) :
    A.act (accumulated G L x p) j = corrected A tags τ x p j := by
  induction p with
  | zero =>
    rw [accumulated,A.one,corrected,first]
    rfl
  | succ p ih =>
    rw [accumulated,dite_eq_left (show p < d from le),A.mul,ih (Nat.le_of_succ_le le)]
    exact h.step x ⟨p,le⟩ j

theorem Stages.value (h : Stages A tags τ L) (alt : Alternating A) (valid : Valid tags)
    (x : Fin n) : accumulated G L x d = x := by
  apply alt.faithful
  intro j
  rw [h.telescope (Nat.le_refl d),corrected,valid.final_sign alt,final_value]
  rfl

theorem Stages.cost (h : Stages A tags τ L) (base : Basis A S) (le : p ≤ d) :
    Cost G S (p*d^finalCost) (fun x => accumulated G L x p) := by
  induction p with
  | zero => exact ⟨[],Nat.zero_le _,fun _ => rfl⟩
  | succ p ih =>
    rw [Nat.succ_mul p,Nat.add_comm (p*_)]
    apply ((h.lookup base ⟨p,le⟩ id).mul (ih (Nat.le_of_succ_le le))).congr
    intro x
    rw [accumulated,dite_eq_left (show p < d from le)]
    rfl

theorem plan (base : Basis A S) :
    ∃ tags τ L, Valid tags ∧ Stages A tags τ L := by
  let i : Fin d := ⟨0,base.pos⟩
  obtain ⟨j,ne,_,_,_⟩ := outside_four base.five i i i i
  let τ : Support.Flip d := ⟨j,i,ne⟩
  obtain ⟨tags,ok⟩ := signs d
  obtain ⟨L,h⟩ := stages base ok τ
  exact ⟨tags,τ,L,ok,h⟩

def readerCost := finalCost+1

/-- Lemma 3.15. One word over the two ordered lists recovers every
alternating element. The degree exponent is independent of the group. -/
theorem reader (big : 10 ≤ d) (alt : Alternating A) (list : Listing A S) :
    ∃ w : Expr a, w.length ≤ d^readerCost ∧ Mixed.Reader G S w := by
  have base : Basis A S := ⟨big,alt,list⟩
  obtain ⟨tags,τ,L,ok,h⟩ := plan base
  rw [readerCost,Nat.pow_succ,Nat.mul_comm]
  exact (h.cost base (Nat.le_refl d)).congr (h.value alt ok)

end

/-! ## Spelling alternating queries in the input and constants -/

/-- Constants occupy the first n slots. Only the last slot is the input. -/
abbrev Plain (n : Nat) := SignedWord (n+1)

def assign (x : Fin n) : Fin (n+1) → Fin n := Catalog.snoc id x
def value (G : FinGroup n) (x : Fin n) (w : Plain n) := evalWord G (assign x) w

def FixedCost (G : FinGroup n) (k : Nat) (F : Fin n → Fin n) :=
  ∃ w : Plain n, w.length ≤ k ∧ ∀ x, value G x w = F x

def var (n : Nat) : Plain n := [(Fin.last n,true)]
def lit (z : Fin n) : Plain n := [(z.castSucc,true)]

theorem var_value (G : FinGroup n) (x : Fin n) : value G x (var n) = x := by
  change G.mul (Catalog.snoc id x (Fin.last n)) G.one = _
  rw [G.mul_one,Interval.last]

theorem lit_value (G : FinGroup n) (x z : Fin n) : value G x (lit z) = z := by
  change G.mul (Catalog.snoc id x z.castSucc) G.one = _
  rw [G.mul_one,Interval.earlier]
  rfl

theorem FixedCost.mono (h : FixedCost G u F) (le : u ≤ v) : FixedCost G v F := by
  obtain ⟨w,e,f⟩ := h
  exact ⟨w,Nat.le_trans e le,f⟩

theorem FixedCost.congr (h : FixedCost G u F) (e : ∀ x, F x = H x) : FixedCost G u H := by
  obtain ⟨w,k,f⟩ := h
  exact ⟨w,k,fun x => (f x).trans (e x)⟩

theorem FixedCost.mul (f : FixedCost G u F) (h : FixedCost G v H) :
    FixedCost G (u+v) (fun x => G.mul (F x) (H x)) := by
  obtain ⟨w,lw,fw⟩ := f
  obtain ⟨z,lz,fz⟩ := h
  refine ⟨w++z,?_,?_⟩
  · rw [List.length_append]; exact Nat.add_le_add lw lz
  · intro x
    refine (CosetWords.eval_append G (assign x) w z).trans ?_
    change G.mul (value G x w) (value G x z) = _
    rw [fw,fz]

theorem FixedCost.inv (h : FixedCost G u F) : FixedCost G u (fun x => G.inv (F x)) := by
  obtain ⟨w,k,e⟩ := h
  refine ⟨CosetWords.inverse w,?_,?_⟩
  · rw [CosetWords.inverse_length]; exact k
  · intro x
    exact (CosetWords.eval_inverse G (assign x) w).trans (congrArg G.inv (e x))

theorem fixed (G : FinGroup n) (z : Fin n) : FixedCost G 1 (fun _ => z) :=
  ⟨lit z,Nat.le_refl _,fun x => lit_value G x z⟩

theorem input (G : FinGroup n) : FixedCost G 1 id :=
  ⟨var n,Nat.le_refl _,var_value G⟩

theorem replace_letter (G : FinGroup n) (S : Fin a → Fin n) (e : Mixed.Letter a) :
    FixedCost G 3 (fun x => Mixed.readLetter G S x e) := by
  obtain ⟨i,b,t⟩ := e
  have first := (fixed G (S i)).mono (by decide : 1 ≤ 3)
  have second := ((input G).mul (fixed G (S i))).mul (input G).inv
  cases b <;> cases t
  · exact first.inv
  · exact first
  · exact second.inv
  · exact second

theorem replace (G : FinGroup n) (S : Fin a → Fin n) (w : Expr a) :
    FixedCost G (w.length*3) (fun x => eval G S x w) := by
  induction w with
  | nil => exact ⟨[],Nat.zero_le _,fun _ => rfl⟩
  | cons e w ih =>
    rw [List.length_cons,Nat.succ_mul w.length,Nat.add_comm (w.length*3)]
    exact (replace_letter G S e).mul ih

theorem Cost.plain (h : Cost G S u F) : FixedCost G (u*3) F := by
  obtain ⟨w,len,e⟩ := h
  exact ((replace G S w).mono (Nat.mul_le_mul_right _ len)).congr e

/-! ## One shared padded spelling for every insertion label -/

/-- Each column gives the letter index in one padded position, as a
function of the chosen insertion. -/
abbrev Column (n a : Nat) := Fin n → Fin a

def row (xs : List (Column n a)) (x : Fin n) := xs.map (fun c => c x)

theorem row_append (xs ys : List (Column n a)) (x) :
    row (xs++ys) x = row xs x ++ row ys x := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact congrArg (List.cons (i x)) ih

theorem transpose (z : Fin a) (E : Fin n → PositiveWord a) (len : ∀ x, (E x).length = d) :
    ∃ cols : List (Column n a), cols.length = d ∧ ∀ x, row cols x = E x := by
  induction d generalizing E with
  | zero =>
    refine ⟨[],rfl,?_⟩
    intro x
    have e := len x
    cases h : E x with
    | nil => rfl
    | cons _ _ => rw [h] at e; exact (Nat.noConfusion e)
  | succ d ih =>
    let head := fun x => match E x with
      | [] => z
      | i::_ => i
    let tail := fun x => match E x with
      | [] => []
      | _::t => t
    have split (x) : head x :: tail x = E x := by
      have e := len x
      unfold head tail
      cases h : E x with
      | nil => rw [h] at e; exact (Nat.noConfusion e)
      | cons i t => rfl
    have short (x) : (tail x).length = d := by
      have e := len x
      rw [← split,List.length_cons] at e
      exact Nat.succ.inj e
    obtain ⟨xs,k,h⟩ := ih tail short
    exact ⟨head::xs,congrArg Nat.succ k,fun x =>
      (congrArg (List.cons (head x)) (h x)).trans (split x)⟩

theorem Basis.spellings (base : Basis A S) :
    ∃ xs : List (Column n a), xs.length = d ∧ ∀ x, evalPositive G S (row xs x) = x := by
  obtain ⟨z,_⟩ := base.list.unit
  obtain ⟨E,h⟩ := CosetWords.finite_selection
    (fun x (w : PositiveWord a) => w.length = d ∧ evalPositive G S w = x)
    (padded base.alt base.list)
  obtain ⟨xs,len,eq⟩ := transpose z E (fun x => (h x).1)
  exact ⟨xs,len,fun x => (congrArg (evalPositive G S) (eq x)).trans (h x).2⟩

def substitute (ys : List (Column n a)) (L : Fin n → Fin n) :=
  ys.map fun f => fun x => f (L x)

theorem row_subst (ys : List (Column n a)) (L : Fin n → Fin n) (x : Fin n) :
    row (substitute ys L) x = row ys (L x) := by
  induction ys with
  | nil => rfl
  | cons f ys ih => exact congrArg (List.cons (f (L x))) ih

/-- Concatenate the corrected insertions, from last to first. -/
def columns (ys : List (Column n a)) (L : Fin d → Fin n → Fin n) :
    Nat → List (Column n a)
  | 0 => []
  | k+1 => if h : k < d then substitute ys (L ⟨k,h⟩) ++ columns ys L k
    else columns ys L k

theorem columns_size {ys : List (Column n a)} (len : ys.length = d) (L : Fin d → Fin n → Fin n)
    (le : k ≤ d) : (columns ys L k).length = k*d := by
  induction k with
  | zero => exact (Nat.zero_mul _).symm
  | succ k ih =>
    rw [columns,dite_eq_left (show k < d from le),List.length_append,substitute,
      List.length_map,len,ih (Nat.le_of_succ_le le),Nat.succ_mul k,Nat.add_comm d]

section
variable {ys : List (Column n a)} {tags : Signs d} {τ : Support.Flip d} {L : Fin d → Fin n → Fin n}

/-! ## Reading any one of the d squared factor positions -/

theorem columns_value (spellings : ∀ x, evalPositive G S (row ys x) = x)
    (L : Fin d → Fin n → Fin n) (le : k ≤ d) (x : Fin n) :
    evalPositive G S (row (columns ys L k) x) = accumulated G L x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [columns,accumulated,dite_eq_left (show k < d from le),dite_eq_left (show k < d from le),
      row_append,word_eval_append,row_subst,spellings,ih (Nat.le_of_succ_le le)]

theorem member {z : Column n a} (le : k ≤ d) (hz : z ∈ columns ys L k) :
    ∃ i, ∃ g ∈ ys, ∀ x, z x = g (L i x) := by
  induction k with
  | zero => exact (List.not_mem_nil hz).elim
  | succ k ih =>
    rw [columns,dite_eq_left (show k < d from le)] at hz
    rcases List.mem_append.mp hz with now|earlier
    · obtain ⟨g,hg,rfl⟩ := Sweep.mem_map_cases now
      exact ⟨⟨k,le⟩,g,hg,fun _ => rfl⟩
    · exact ih (Nat.le_of_succ_le le) earlier

theorem Stages.factor (base : Basis A S) (h : Stages A tags τ L)
    {z : Column n a} (hz : z ∈ columns ys L d) (f : Fin a → Fin n) :
    FixedCost G (d^readerCost) (fun x => f (z x)) := by
  obtain ⟨i,g,_,e⟩ := member (Nat.le_refl d) hz
  have le : d^finalCost*3 ≤ d^readerCost := by
    rw [readerCost,Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (by decide) base.big)
  exact (((h.lookup base i (fun y => f (g y))).plain).mono le).congr
    (fun x => congrArg f (e x).symm)

/-- Corollary 3.16. The d² factor functions are fixed simultaneously.
Each arbitrary function of a numbered factor has one signed spelling in
the variable and constants, valid before choosing the input. -/
theorem factors (big : 10 ≤ d) (alt : Alternating A) (list : Listing A S) :
    ∃ xs : List (Column n a), xs.length = d^2 ∧
      (∀ x, evalPositive G S (row xs x) = x) ∧
      ∀ z ∈ xs, ∀ f : Fin a → Fin n, FixedCost G (d^readerCost) (fun x => f (z x)) := by
  have base : Basis A S := ⟨big,alt,list⟩
  obtain ⟨tags,τ,L,ok,h⟩ := plan base
  obtain ⟨ys,len,hv⟩ := base.spellings
  exact ⟨columns ys L d,(columns_size len L (Nat.le_refl d)).trans (Nat.pow_two d).symm,
    fun x => (columns_value hv L (Nat.le_refl d) x).trans (h.value alt ok x),
    fun _ hz => h.factor base hz⟩

end

end SWP.Alt
