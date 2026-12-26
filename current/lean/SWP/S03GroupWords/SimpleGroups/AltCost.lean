import SWP.S03GroupWords.SimpleGroups.Cycles
import SWP.S03GroupWords.SimpleGroups.Mixed

/-! # Priced words over both alternating lists -/

namespace SWP.Alt
open SWP.PositiveWalk SWP.Sampling SWP.Pure SWP.Cycles
open SWP.Support (Action)
open SWP.Mixed (eval rev rev_eval rev_length bracket bracket_eval bracket_cost)
variable {n a m d k u v l b r s t p q h : Nat} {G : FinGroup n} {A : Action G d}
  {S : Fin a → Fin n} {F H : Fin n → Fin n} {c : Fin n → Fin m}

abbrev Expr (a : Nat) := Mixed.Word a

structure Basis (A : Action G d) (S : Fin a → Fin n) : Prop where
  big : 10 ≤ d
  alt : Alternating A
  list : Listing A S

theorem Basis.five (h : Basis A S) : 5 ≤ d := Nat.le_trans (by decide) h.big
theorem Basis.two (h : Basis A S) : 2 ≤ d := Nat.le_trans (by decide) h.big
theorem Basis.pos (h : Basis A S) : 0 < d := Nat.lt_of_lt_of_le (by decide) h.big

def Cost (G : FinGroup n) (S : Fin a → Fin n) (k : Nat) (F : Fin n → Fin n) :=
  ∃ w : Expr a, w.length ≤ k ∧ ∀ x, eval G S x w = F x

theorem Cost.mono (f : Cost G S u F) (le : u ≤ v) : Cost G S v F := by
  obtain ⟨w,len,ok⟩ := f
  exact ⟨w,Nat.le_trans len le,ok⟩

theorem Cost.congr (f : Cost G S u F) (e : ∀ x, F x = H x) : Cost G S u H := by
  obtain ⟨w,len,ok⟩ := f
  exact ⟨w,len,fun x => (ok x).trans (e x)⟩

theorem Cost.mul (f : Cost G S u F) (g : Cost G S v H) :
    Cost G S (u+v) (fun x => G.mul (F x) (H x)) := by
  obtain ⟨w,lw,hw⟩ := f
  obtain ⟨z,lz,hz⟩ := g
  refine ⟨w++z,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add lw lz
  · intro x
    rw [Mixed.append,hw,hz]

theorem Cost.inv (f : Cost G S u F) : Cost G S u (fun x => G.inv (F x)) := by
  obtain ⟨w,len,ok⟩ := f
  refine ⟨rev w,?_,?_⟩
  · rw [rev_length]
    exact len
  · intro x
    rw [rev_eval,ok]

theorem Cost.comm (f : Cost G S u F) (g : Cost G S u H) :
    Cost G S (4*u) (fun x => SimpleQuotients.comm G (F x) (H x)) := by
  obtain ⟨w,lw,hw⟩ := f
  obtain ⟨z,lz,hz⟩ := g
  exact ⟨bracket w z,bracket_cost lw lz,fun x => by rw [bracket_eval,hw,hz]⟩

theorem Cost.conjugate (f : Cost G S u F) (g : Cost G S v H) :
    Cost G S (u+v+u) (fun x => SWP.conjugate G (F x) (H x)) :=
  (f.mul g).mul f.inv

theorem constant_letter (G : FinGroup n) (S : Fin a → Fin n) (i : Fin a) :
    Cost G S 1 (fun _ => S i) := ⟨[(i,false,true)],Nat.le_refl _,fun _ => G.mul_one _⟩

theorem shifted_letter (G : FinGroup n) (S : Fin a → Fin n) (i : Fin a) :
    Cost G S 1 (fun x => conjugate G x (S i)) :=
  ⟨[(i,true,true)],Nat.le_refl _,fun _ => G.mul_one _⟩

theorem constant_word (G : FinGroup n) (S : Fin a → Fin n) (w : PositiveWord a) :
    Cost G S w.length (fun _ => evalPositive G S w) := by
  induction w with
  | nil => exact ⟨[],Nat.le_refl _,fun _ => rfl⟩
  | cons i w ih =>
    rw [List.length_cons,Nat.add_comm]
    exact (constant_letter G S i).mul ih

theorem Basis.constant (h : Basis A S) (z : Fin n) : Cost G S d (fun _ => z) := by
  obtain ⟨w,len,rfl⟩ := spell h.alt h.list z
  exact (constant_word G S w).mono len

section

/-! ## Separating two distinct values of a finite observation -/

/-- A test must use the same word for every input, including repeated labels. -/
def Factors {X : Type} (c : Fin n → Fin m) (f : Fin n → X) :=
  ∀ x y, c x = c y → f x = f y

def Probe (G : FinGroup n) (S : Fin a → Fin n) (u : Nat) (c : Fin n → Fin m) :=
  ∀ x y, c x ≠ c y → ∃ F, Cost G S u F ∧ Factors c F ∧ F x ≠ F y

theorem Probe.mono (test : Probe G S u c) (le : u ≤ v) : Probe G S v c := by
  intro x y ne
  obtain ⟨F,hf,eq,e⟩ := test x y ne
  exact ⟨F,hf.mono le,eq,e⟩

theorem Probe.pair {b : Fin n → Fin l} (test : Probe G S u c) (other : Probe G S u b) :
    Probe G S u (fun x => Extract.pack (c x) (b x)) := by
  intro x y ne
  by_cases eq : c x = c y
  · have diff : b x ≠ b y := fun e => ne (by dsimp only; rw [eq,e])
    obtain ⟨F,k,ok,h⟩ := other x y diff
    exact ⟨F,k,fun i j e => ok i j (Extract.unpack e).2,h⟩
  · obtain ⟨F,k,ok,h⟩ := test x y eq
    exact ⟨F,k,fun i j e => ok i j (Extract.unpack e).1,h⟩

def Test (G : FinGroup n) (S : Fin a → Fin n) (c : Fin n → Fin m)
    (x y : Fin n) (k : Nat) (z : Fin n) :=
  ∃ F, Cost G S k F ∧ Factors c F ∧ F x = z ∧ F y = G.one

variable {x y z : Fin n}

theorem Test.mono (h : Test G S c x y u z) (le : u ≤ v) : Test G S c x y v z := by
  obtain ⟨F,hf,e,hx,hy⟩ := h
  exact ⟨F,hf.mono le,e,hx,hy⟩

theorem Test.comm (h : Test G S c x y u z) (i : Fin a) (pos : 0 < u) :
    Test G S c x y (4*u) (SimpleQuotients.comm G z (S i)) := by
  obtain ⟨F,hf,e,hx,hy⟩ := h
  refine ⟨_,hf.comm ((constant_letter G S i).mono pos),?_,?_,?_⟩
  · intro p q eq
    dsimp only
    rw [e p q eq]
  · rw [hx]
  · rw [hy,Mixed.left_zero]

theorem Test.conj (h : Test G S c x y u z) (base : Basis A S) (g : Fin n) :
    Test G S c x y (d+u+d) (conjugate G g z) := by
  obtain ⟨F,hf,e,hx,hy⟩ := h
  refine ⟨_,(base.constant g).conjugate hf,?_,?_,?_⟩
  · intro p q eq
    dsimp only
    rw [e p q eq]
  · rw [hx]
  · rw [hy,conjugate_identity]

theorem Probe.delta (test : Probe G S u c) (base : Basis A S) (ne : c x ≠ c y) :
    ∃ z, Test G S c x y (u+d) z ∧ z ≠ G.one := by
  obtain ⟨F,hf,e,neq⟩ := test x y ne
  refine ⟨G.mul (F x) (G.inv (F y)),⟨_,hf.mul (base.constant (F y)).inv,?_,rfl,G.mul_inv _⟩,?_⟩
  · intro p q eq
    dsimp only
    rw [e p q eq]
  · exact fun h => neq ((SimpleQuotients.ratio_one _ _ _).mp h)

end

section
variable {x y z : Fin n}

/-! ## Converting any separating probe to a prescribed letter -/

theorem Test.finish (base : Basis A S) (test : Test G S c x y u z) (pos : 0 < u)
    (ready : Ready (A.act z)) :
    ∃ v, Test G S c x y (4*u) v ∧ ∃ a b r, Triple a b r ∧ ∀ i, A.act v i = cycle a b r i := by
  obtain ⟨p,q,t,h,a,b,r,ok,e⟩ := ready.finish
  obtain ⟨j,hj⟩ := base.list.includeThree ⟨p,q,t,h⟩
  exact ⟨_,test.comm j pos,a,b,r,ok,fun i =>
    (act_comm (A:=A) (x:=z) (y:=S j) (a:=p) (b:=q) (c:=t)
      (fun _ => rfl) hj i).trans (e i)⟩

theorem Test.first (base : Basis A S) (test : Test G S c x y u z) (pos : 0 < u)
    (ne : z ≠ G.one) :
    ∃ v, Test G S c x y (4*(4*u)) v ∧ ∃ a b r, Triple a b r ∧ ∀ i, A.act v i = cycle a b r i := by
  obtain ⟨i,mv⟩ := moves base.alt ne
  have four := Nat.mul_pos (by decide : 0 < 4) pos
  rcases prepare base.five (A.inj z) mv with h|⟨p,q,t,h,ready⟩
  · exact Test.finish base (test.mono (Nat.le_mul_of_pos_left _ (by decide))) four h
  · obtain ⟨j,hj⟩ := base.list.includeThree ⟨p,q,t,h⟩
    have e := act_comm (A:=A) (x:=z) (y:=S j) (a:=p) (b:=q) (c:=t) (fun _ => rfl) hj
    apply Test.finish base (test.comm j pos) four
    change Ready (A.act (KernelTests.comm G z (S j)))
    rcases ready with ⟨a,b,r,ok,h1,h2,h3⟩ | ⟨a,b,r,l,ok,e1,e2,e3,h1,h2,h3⟩
    · exact .inl ⟨a,b,r,ok,(e a).trans h1,(e b).trans h2,(e r).trans h3⟩
    · exact .inr ⟨a,b,r,l,ok,e1,e2,e3,(e a).trans h1,(e b).trans h2,(e r).trans h3⟩

def price (d u : Nat) := d+4*(4*(u+d))+d

theorem Probe.target (base : Basis A S) (test : Probe G S u c) (ne : c x ≠ c y)
    (i : Fin a) : Test G S c x y (price d u) (S i) := by
  rcases base.list.only i with eq|⟨t,ht⟩
  · rw [eq]
    exact ⟨fun _ => G.one,⟨[],Nat.zero_le _,fun _ => rfl⟩,fun _ _ _ => rfl,rfl,rfl⟩
  obtain ⟨z,hz,live⟩ := test.delta base ne
  obtain ⟨v,hv,p,q,r,ok,e⟩ := hz.first base (Nat.lt_of_lt_of_le base.pos
    (Nat.le_add_left _ _)) live
  obtain ⟨f,hf,ha,hb,hc⟩ := triple_transitive base.five ok t.ok
  obtain ⟨g,hg⟩ := base.alt.full f hf
  have same : conjugate G g v = S i := by
    apply base.alt.faithful
    intro j
    rw [act_conjugate e,hg,hg,hg,ha,hb,hc,ht]
    rfl
  rw [← same]
  exact hv.conj base g

end

section
variable {x : Fin n} {xs : List (Fin m)}

/-! ## Balanced commutator tests over the alternating list -/

def Gate (G : FinGroup n) (S : Fin a → Fin n) (c : Fin n → Fin m)
    (x : Fin n) (xs : List (Fin m)) (k : Nat) (z : Fin n) :=
  ∃ F, Cost G S k F ∧ (∀ y, c y = c x → F y = z) ∧
    ∀ y, c y ∈ xs → c y ≠ c x → F y = G.one

theorem trivial_gate (base : Basis A S) (i : Fin a)
    (triv : ∀ y, c y ∈ xs → c y = c x) : Gate G S c x xs (price d u) (S i) := by
  have le := Nat.le_trans base.pos (Nat.le_add_left d (d+4*(4*(u+d))))
  exact ⟨_,(constant_letter G S i).mono le,fun _ _ => rfl,
    fun y h e => (e (triv y h)).elim⟩

theorem Probe.leaf (base : Basis A S) (test : Probe G S u c)
    (fit : xs.length ≤ 1) (x : Fin n) (i : Fin a) : Gate G S c x xs (price d u) (S i) := by
  cases xs with
  | nil => exact trivial_gate base i (fun _ h => (List.not_mem_nil h).elim)
  | cons j ys =>
    cases ys with
    | cons z zs => exact (Nat.not_le_of_lt (Nat.succ_lt_succ (Nat.succ_pos _)) fit).elim
    | nil =>
      have mem {y} (hy : c y ∈ [j]) : c y = j := by
        cases hy with
        | head => rfl
        | tail _ h => exact (List.not_mem_nil h).elim
      by_cases eq : j = c x
      · exact trivial_gate base i (fun _ h => (mem h).trans eq)
      rcases Counting.casesOf (fun y => c y = j) with ⟨y,hy⟩|no
      · obtain ⟨F,k,ok,hx,zero⟩ := test.target base (x:=x) (y:=y)
          (fun e => eq (hy.symm.trans e.symm)) i
        exact ⟨F,k,fun z e => (ok z x e).trans hx,
          fun z h _ => (ok z y ((mem h).trans hy.symm)).trans zero⟩
      · exact trivial_gate base i (fun y h => (no y (mem h)).elim)

theorem Probe.tree (base : Basis A S) (test : Probe G S u c)
    (fit : xs.length ≤ 2^t) (x : Fin n) (i : Fin a) :
    Gate G S c x xs (4^t*price d u) (S i) := by
  induction t generalizing xs i with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact test.leaf base fit x i
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_two] at fit
    obtain ⟨ys,zs,rfl,a,b⟩ := Signature.halve xs fit
    obtain ⟨j,k,h⟩ := base.list.comm base.alt base.five i
    obtain ⟨F,f,p,q⟩ := ih a j
    obtain ⟨H,g,r,s⟩ := ih b k
    rw [Nat.pow_succ,Nat.mul_comm (4^t),Nat.mul_assoc]
    refine ⟨_,f.comm g,?_,?_⟩
    · intro y e
      rw [p _ e,r _ e,h]
    · intro y hy ne
      rcases List.mem_append.mp hy with m|m
      · rw [q _ m ne,Mixed.left_zero]
      · rw [s _ m ne,Mixed.right_zero]

theorem Probe.any (base : Basis A S) (test : Probe G S u c) (fit : m ≤ 2^t)
    (x : Fin n) (z : Fin n) :
    Gate G S c x (Catalog.points m) (d*(4^t*price d u)) z := by
  obtain ⟨w,len,rfl⟩ := padded base.alt base.list z
  have changeCost : d*(4^t*price d u) = w.length*(4^t*price d u) := by rw [len]
  rw [changeCost]
  clear len changeCost
  induction w with
  | nil => exact ⟨fun _ => G.one,⟨[],Nat.zero_le _,fun _ => rfl⟩,
      fun _ _ => rfl,fun _ _ _ => rfl⟩
  | cons i w ih =>
    have le := Nat.le_trans (Nat.le_of_eq (catalog_points_length m)) fit
    obtain ⟨F,f,p,q⟩ := test.tree base le x i
    obtain ⟨H,g,r,s⟩ := ih
    rw [List.length_cons,Nat.succ_mul w.length,Nat.add_comm (w.length*_)]
    refine ⟨_,f.mul g,?_,?_⟩
    · intro y e
      rw [p _ e,r _ e]
      rfl
    · intro y hy ne
      rw [q _ hy ne,s _ hy ne,G.one_mul]

end

/-! ## Finite lookup from alternating probes with an explicit degree exponent -/

theorem split {X : Type} {x y : X} {xs : List X} (h : x ∈ y::xs) : x = y ∨ x ∈ xs := by
  cases h with
  | head => exact .inl rfl
  | tail _ e => exact .inr e

theorem Probe.assemble (base : Basis A S) (test : Probe G S u c) (fit : m ≤ 2^t)
    (f : Factors c F) (xs : List (Fin m)) :
    ∃ H, Cost G S (xs.length*(d*(4^t*price d u))) H ∧ Factors c H ∧
      ∀ x, c x ∈ xs → H x = F x := by
  induction xs with
  | nil =>
    exact ⟨fun _ => G.one,⟨[],Nat.zero_le _,fun _ => rfl⟩,
      fun _ _ _ => rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons i xs ih =>
    obtain ⟨H,cost,fact,ok⟩ := ih
    rw [List.length_cons,Nat.succ_mul xs.length,Nat.add_comm (xs.length*_)]
    rcases Counting.casesOf (fun x => c x = i) with ⟨z,rfl⟩|none
    · obtain ⟨K,hk,p,q⟩ := test.any base fit z (G.mul (F z) (G.inv (H z)))
      have zero (x) (ne : c x ≠ c z) := q x (Catalog.point _) ne
      refine ⟨_,hk.mul cost,?_,?_⟩
      · intro x y eq
        dsimp only
        rw [fact x y eq]
        by_cases e : c y = c z
        · rw [p x (eq.trans e),p y e]
        · rw [zero x (fun d => e (eq.symm.trans d)),zero y e]
      · intro x hx
        by_cases eq : c x = c z
        · rw [p x eq,fact x z eq,G.mul_assoc,G.inv_mul,G.mul_one,f x z eq]
        · rw [zero x eq,G.one_mul]
          apply ok
          exact (split hx).resolve_left eq
    · refine ⟨H,cost.mono (Nat.le_add_left _ _),fact,?_⟩
      intro x hx
      apply ok
      exact (split hx).resolve_left (none x)

theorem Probe.lookup (base : Basis A S) (test : Probe G S u c) (fit : m ≤ 2^t)
    (f : Factors c F) : Cost G S (m*(d*(4^t*price d u))) F := by
  obtain ⟨H,k,_,e⟩ := test.assemble base fit f (Catalog.points m)
  rw [catalog_points_length] at k
  exact k.congr (fun x => e x (Catalog.point _))

theorem power_le (big : 1 ≤ d) (h : 1 ≤ k) : d ≤ d^k := by
  have le := Nat.pow_le_pow_right big h
  rwa [Nat.pow_one] at le

theorem fee (big : 10 ≤ d) (h : 1 ≤ k) : price d (d^k) ≤ d^(k+2) := by
  have le := power_le (Nat.le_trans (by decide) big) h
  have bound := Nat.add_le_add (Nat.add_le_add le (Nat.mul_le_mul_left 4
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_left le (d^k))))) le
  have eq (z) : z + 4*(4*(z+z)) + z = z*34 := by
    rw [← Nat.two_mul,← Nat.mul_assoc 4 2,← Nat.mul_assoc 4 (4*2),
      Nat.add_comm z, ← Nat.succ_mul, ← Nat.succ_mul, Nat.mul_comm]
  rw [eq] at bound
  rw [Nat.pow_add d k 2]
  exact Nat.le_trans bound (Nat.mul_le_mul_left _
    (Nat.le_trans (by decide : 34 ≤ 10^2) (Nat.pow_le_pow_left big 2)))

def stepCost (b k : Nat) := b + (((b+1)*2 + (k+2))+1)

theorem Probe.polynomial (base : Basis A S) (test : Probe G S (d^k) c)
    (size : m ≤ d^b) (pos : 1 ≤ k) (f : Factors c F) : Cost G S (d^stepCost b k) F := by
  have live := Nat.lt_of_le_of_lt (Nat.zero_le _) (c G.one).isLt
  obtain ⟨t,_,fit,small⟩ := Signature.ceil live (Nat.le_of_lt Nat.lt_two_pow_self)
  have le := Nat.le_trans (Nat.le_of_lt small) (Nat.mul_le_mul base.two size)
  rw [Nat.mul_comm d, ← Nat.pow_succ] at le
  have square := Nat.pow_le_pow_left le 2
  rw [← Nat.pow_mul,Nat.mul_comm t 2,Nat.pow_mul 2 2,
    ← Nat.pow_mul d] at square
  have cost := Nat.mul_le_mul size (Nat.mul_le_mul_left d
    (Nat.mul_le_mul square (fee base.big pos)))
  rw [← Nat.pow_add, Nat.mul_comm d (d^_),← Nat.pow_succ,
    ← Nat.pow_add] at cost
  exact (test.lookup base fit f).mono cost

/-! ## Recovering an image from two conjugated three-cycles -/

theorem Basis.fork (base : Basis A S) (i : Fin d) :
    ∃ j k, Extract.Meet A (S j) (S k) i := by
  obtain ⟨p,pi,_,_,_⟩ := outside_four base.five i i i i
  obtain ⟨q,qi,qp,_,_⟩ := outside_four base.five i p i i
  obtain ⟨j,k,m,_,_⟩ := base.list.meeting base.five
    (show Triple i p q from ⟨Ne.symm pi,Ne.symm qi,Ne.symm qp⟩)
  exact ⟨j,k,m⟩

theorem Basis.live (base : Basis A S) : ∃ z, z ≠ G.one := by
  let i : Fin d := ⟨0,base.pos⟩
  obtain ⟨j,_,m⟩ := base.fork i
  exact ⟨S j,fun e => m.1 (by rw [e,A.one])⟩

theorem transported {x y : Fin n} {i : Fin d} (h : Extract.Meet A x y i) (z : Fin n) :
    Extract.Meet A (conjugate G z x) (conjugate G z y) (A.act z i) := by
  have move (g : Fin n) (p : Fin d) :
      A.act (conjugate G z g) (A.act z p) = A.act z (A.act g p) := by
    rw [conjugate,A.mul,A.undo,A.mul]
  refine ⟨fun e => h.1 (A.inj _ _ _ ((move x i).symm.trans e)),
    fun e => h.2.1 (A.inj _ _ _ ((move y i).symm.trans e)),?_⟩
  intro j left right
  have undo (g) (e : A.act (conjugate G z g) j ≠ j) :
      A.act g (A.act (G.inv z) j) ≠ A.act (G.inv z) j := by
    intro fixed
    have eq := move g (A.act (G.inv z) j)
    rw [fixed,A.redo] at eq
    exact e eq
  have eq := h.2.2 _ (undo _ left) (undo _ right)
  exact (A.redo z j).symm.trans (congrArg (A.act z) eq)

/-- An actual alphabet index separates two different values of a conjugate. -/
theorem Basis.encode (base : Basis A S) (i : Fin a) :
    ∃ c : Fin n → Fin a, Probe G S (d^1) c ∧ ∀ x, S (c x) = conjugate G x (S i) := by
  obtain ⟨c,hc⟩ := CosetWords.finite_selection
    (fun x j => S j = conjugate G x (S i)) (fun x => base.list.conjugation base.alt x i)
  refine ⟨c,?_,hc⟩
  intro x y e
  have ok := (shifted_letter G S i).mono (show 1 ≤ d^1 from Nat.pow_pos base.pos)
  refine ⟨_,ok,?_,?_⟩
  · intro u v eq
    exact (hc u).symm.trans ((congrArg S eq).trans (hc v))
  · exact fun h => e (base.list.distinct _ _ ((hc x).trans (h.trans (hc y).symm)))

theorem Basis.alphabet (base : Basis A S) : a ≤ d^4 := by
  have h := base.list.count base.alt
  have eq : d*d*d = d^3 := by rw [Nat.pow_succ d 2,Nat.pow_two]
  rw [eq] at h
  have le := Nat.add_le_add_left (show 1 ≤ d^3 from Nat.pow_pos base.pos) (d^3)
  rw [← Nat.mul_two] at le
  rw [Nat.pow_succ d 3]
  exact Nat.le_trans h (Nat.le_trans le (Nat.mul_le_mul_left _ base.two))

def imageCost := stepCost 8 1

theorem Basis.image_lookup (base : Basis A S) (i : Fin d)
    (f : Factors (fun x => A.act x i) F) : Cost G S (d^imageCost) F := by
  obtain ⟨j,k,meet⟩ := base.fork i
  obtain ⟨p,hp,ep⟩ := base.encode j
  obtain ⟨q,hq,eq⟩ := base.encode k
  have size := Nat.mul_le_mul base.alphabet base.alphabet
  rw [← Nat.pow_add] at size
  apply (hp.pair hq).polynomial base size (by decide)
  intro x y e
  obtain ⟨l,r⟩ := Extract.unpack e
  have hx := transported meet x
  have hy := transported meet y
  rw [← ep,← eq,l,r,ep,eq] at hx
  exact f _ _ (hy.2.2 _ hx.1 hx.2.1)

/-! ## Reading two images and the comparison increment -/

theorem Basis.probe (base : Basis A S) (key : Fin n → Fin m)
    (lookup : ∀ F : Fin n → Fin n, Factors key F → Cost G S u F) : Probe G S u key := by
  obtain ⟨z,ne⟩ := base.live
  intro x y miss
  let F := fun v => if key v = key x then z else G.one
  have factors : Factors key F := by
    intro p q e
    unfold F
    rw [e]
  refine ⟨F,lookup F factors,factors,?_⟩
  unfold F
  rw [ite_eq_left rfl,ite_eq_right (Ne.symm miss)]
  exact ne

theorem Basis.point (base : Basis A S) (i : Fin d) :
    Probe G S (d^imageCost) (fun x => A.act x i) :=
  base.probe _ (fun _ => base.image_lookup i)

def pairCost := stepCost 2 imageCost

theorem Basis.paired (base : Basis A S) (i j : Fin d)
    (f : ∀ x y, A.act x i = A.act y i → A.act x j = A.act y j → F x = F y) :
    Cost G S (d^pairCost) F := by
  have test := (base.point i).pair (base.point j)
  have h : d*d ≤ d^2 := Nat.le_of_eq (Nat.pow_two d).symm
  apply test.polynomial base h (by decide)
  intro x y eq
  obtain ⟨p,q⟩ := Extract.unpack eq
  exact f _ _ p q

def digit (x y : Nat) : Nat := if x < y then 1 else 0

theorem digit_le (x y : Nat) : digit x y ≤ 1 := by
  unfold digit
  by_cases h : x < y
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; exact Nat.zero_le _

/-- Contribution of j to the zero-based rank of the image of i. -/
def inc (A : Action G d) (i : Fin d) (x : Fin n) (j : Fin d) :=
  if j.val < i.val then digit (A.act x j).val (A.act x i).val else 0

theorem inc_le (A : Action G d) (i : Fin d) (x : Fin n) (j : Fin d) : inc A i x j ≤ 1 := by
  unfold inc
  by_cases h : j.val < i.val
  · rw [ite_eq_left h]; exact digit_le _ _
  · rw [ite_eq_right h]; exact Nat.zero_le _

end SWP.Alt
