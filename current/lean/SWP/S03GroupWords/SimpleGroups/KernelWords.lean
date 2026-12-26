import SWP.S02Identities.Requirements
import SWP.S03GroupWords.Walk.NormalCore

/-! # Combining kernel conditions by balanced commutators -/

namespace SWP.KernelTests

open SWP.Sampling
variable {α : Type} {r j : Nat}

set_option genInjectivity false in
inductive Tree (α : Type) where
  | leaf (i : α)
  | join (l r : Tree α)

def leaves : Tree α → List α
  | .leaf i => [i]
  | .join p q => leaves p ++ leaves q

/-- Each leaf has depth between the two parameters, inclusive. -/
def Depth : Nat → Nat → Tree α → Prop
  | lo, _, .leaf _ => lo = 0
  | _, 0, .join _ _ => False
  | lo, hi+1, .join p q => Depth (lo-1) hi p ∧ Depth (lo-1) hi q

private theorem cut {n m : Nat} (xs : List α) (e : xs.length = n + m) :
    ∃ ys zs, xs = ys ++ zs ∧ ys.length = n ∧ zs.length = m := by
  induction n generalizing xs with
  | zero =>
    rw [Nat.zero_add] at e
    exact ⟨[],xs,rfl,rfl,e⟩
  | succ n ih =>
    rw [Nat.succ_add] at e
    cases xs with
    | nil => cases e
    | cons x xs =>
      obtain ⟨ys,zs,h,e₁,e₂⟩ := ih xs (Nat.succ.inj e)
      exact ⟨x::ys,zs,congrArg (List.cons x) h,congrArg Nat.succ e₁,e₂⟩

private theorem split_extra {e n : Nat} (le : e ≤ n + n) :
    ∃ a b, a ≤ n ∧ b ≤ n ∧ e = a+b := by
  by_cases h : e ≤ n
  · exact ⟨e,0,h,Nat.zero_le _,rfl⟩
  · have eq := Nat.add_sub_of_le (Nat.le_of_not_ge h)
    exact ⟨n,e-n,Nat.le_refl _,Nat.le_of_add_le_add_left (a := n)
      (Nat.le_trans (Nat.le_of_eq eq) le),eq.symm⟩

theorem expand_level (j e : Nat) (xs : List α) (he : e ≤ 2^j)
    (len : xs.length = 2^j + e) :
    ∃ t : Tree α, leaves t = xs ∧ Depth j (j+1) t := by
  induction j generalizing e xs with
  | zero =>
    cases xs with
    | nil => simp at len; omega
    | cons x xs =>
      rw [Nat.pow_zero,Nat.one_add] at len
      have size : xs.length = e := Nat.succ.inj len
      cases xs with
      | nil => exact ⟨.leaf x,rfl,rfl⟩
      | cons y ys =>
        cases ys with
        | nil => exact ⟨.join (.leaf x) (.leaf y),rfl,⟨rfl,rfl⟩⟩
        | cons z zs =>
          have lt : 1 < (y::z::zs).length := Nat.succ_le_succ (Nat.succ_pos _)
          rw [size] at lt
          exact (Nat.not_lt_of_ge he lt).elim
  | succ j ih =>
    have two : 2^(j+1) = 2^j + 2^j := by rw [Nat.pow_succ,Nat.mul_comm,Nat.two_mul]
    rw [two] at he len
    obtain ⟨a,b,ha,hb,eq⟩ := split_extra he
    rw [eq,Nat.add_add_add_comm] at len
    obtain ⟨ys,zs,h,ly,lz⟩ := cut xs len
    obtain ⟨p,hp,dp⟩ := ih a ys ha ly
    obtain ⟨q,hq,dq⟩ := ih b zs hb lz
    exact ⟨.join p q,by rw [leaves,hp,hq,h],⟨dp,dq⟩⟩

def Ceiling (r j : Nat) := r ≤ 2^j ∧ ∀ i, i < j → 2^i < r

private theorem find_level (j : Nat) (h : r ≤ 2^j) : ∃ i, Ceiling r i := by
  induction j with
  | zero => exact ⟨0,h,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ j ih =>
    by_cases le : r ≤ 2^j
    · exact ih le
    · exact ⟨j+1,h,fun _ lt => Nat.lt_of_le_of_lt
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ lt)) (Nat.lt_of_not_ge le)⟩

theorem balanced (xs : List α) (hr : 0 < xs.length) :
    ∃ j, Ceiling xs.length j ∧ ∃ t : Tree α, leaves t = xs ∧ Depth (j-1) j t := by
  obtain ⟨j,hj⟩ := find_level _ (Growth.le_two_pow xs.length)
  refine ⟨j,hj,?_⟩
  cases j with
  | zero =>
    cases xs with
    | nil => exact (Nat.lt_irrefl 0 hr).elim
    | cons x xs =>
      cases xs with
      | nil => exact ⟨.leaf x,rfl,rfl⟩
      | cons y ys => exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hj.1)).elim
  | succ j =>
    have lo := Nat.le_of_lt (hj.2 j (Nat.lt_succ_self _))
    have e := Nat.add_sub_of_le lo
    have le := hj.1
    rw [Nat.pow_succ,Nat.mul_comm,Nat.two_mul] at le
    exact expand_level j (xs.length-2^j) xs
      (Nat.le_of_add_le_add_left (a := 2^j) (Nat.le_trans (Nat.le_of_eq e) le)) e.symm

/-- Cost measured in units of the detection bound. -/
def budget : Nat → Nat
  | 0 => 1
  | i+1 => 4 * budget i + 4

theorem budget_exact (j : Nat) : 3 * budget j + 4 = 7 * 4^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [budget,Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm 3 4,Nat.mul_assoc 4 3,
      Nat.add_assoc,show 4*3+4 = 4*4 from rfl,← Nat.mul_add,ih,
      Nat.pow_succ,Nat.mul_comm 4 (7 * 4^j),Nat.mul_assoc]

theorem quadratic (h : Ceiling r j) (hr : 0 < r) : budget j ≤ 10 * r^2 := by
  have scale : 2^j ≤ 2*r := by
    cases j with
    | zero => exact Nat.mul_pos (by decide) hr
    | succ j =>
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt (h.2 j (Nat.lt_succ_self _)))
  have sq := Nat.pow_le_pow_left scale 2
  rw [← Nat.pow_mul,Nat.mul_comm j,Nat.pow_mul,Nat.mul_pow] at sq
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
  apply Nat.le_trans (Nat.le_add_right (3 * budget j) 4)
  rw [budget_exact]
  apply Nat.le_trans (Nat.mul_le_mul_left 7 sq)
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

end SWP.KernelTests

namespace SWP.KernelTests

open SWP.PositiveWalk SWP

section

variable {m n : Nat} {T : FinGroup m} {G : FinGroup n}

def Normal (G : FinGroup n) (N : Fin n → Prop) : Prop :=
  FiniteSubgroup G N ∧ CoreNormal G N

def NonabelianSimple (T : FinGroup m) : Prop :=
  (∃ x y, T.mul x y ≠ T.mul y x) ∧
  ∀ N : Fin m → Prop, Normal T N → (∃ x, N x ∧ x ≠ T.one) → ∀ x, N x

def comm (G : FinGroup n) (x y : Fin n) := G.mul (conjugate G x y) (G.inv y)

theorem comm_left {N : Fin n → Prop} (hn : Normal G N) {x : Fin n} (hx : N x) (y : Fin n) :
    N (comm G x y) := by
  have eq : comm G x y = G.mul x (conjugate G y (G.inv x)) := by
    unfold comm conjugate
    rw [G.mul_assoc x y,G.mul_assoc x]
  rw [eq]
  exact hn.1.2.1 _ _ hx ((hn.2 _ _).mpr (hn.1.2.2 _ hx))

theorem comm_right {N : Fin n → Prop} (hn : Normal G N) {y : Fin n} (hy : N y) (x : Fin n) :
    N (comm G x y) :=
  hn.1.2.1 _ _ ((hn.2 _ _).mpr hy) (hn.1.2.2 _ hy)

theorem preserved {N : Fin n → Prop} (hn : Normal G N) {x y : Fin n}
    (h : N x ∨ N y) (g : Fin n) : N (comm G x (conjugate G g y)) := by
  rcases h with hx | hy
  · exact comm_left hn hx _
  · exact comm_right hn ((hn.2 _ _).mpr hy) _

private theorem fixed_iff (T : FinGroup m) (x y : Fin m) :
    conjugate T x y = y ↔ T.mul x y = T.mul y x := by
  unfold conjugate
  constructor
  · intro h
    have e := congrArg (fun z => T.mul z x) h
    change T.mul (T.mul (T.mul x y) (T.inv x)) x = T.mul y x at e
    rwa [T.mul_assoc,T.inv_mul,T.mul_one] at e
  · intro h; rw [h,T.mul_assoc,T.mul_inv,T.mul_one]

private theorem fixed_of_comm (T : FinGroup m) (x y : Fin m) (h : comm T x y = T.one) :
    conjugate T x y = y := by
  have e := congrArg (fun z => T.mul z y) h
  change T.mul (T.mul (conjugate T x y) (T.inv y)) y = T.mul T.one y at e
  rwa [T.mul_assoc,T.inv_mul,T.mul_one,T.one_mul] at e

def Centralizer (T : FinGroup m) (C : Fin m → Prop) (x : Fin m) :=
  ∀ y, C y → conjugate T x y = y

theorem centralizer_normal {C : Fin m → Prop} (stable : ∀ a y, C y → C (conjugate T a y)) :
    Normal T (Centralizer T C) := by
  have fwd : ∀ a x, Centralizer T C x → Centralizer T C (conjugate T a x) := by
    intro a x hx y hy
    change conjugate T (T.mul (T.mul a x) (T.inv a)) y = y
    rw [conjugate_mul,conjugate_mul,hx _ (stable _ _ hy),
      ← conjugate_mul,T.mul_inv,conjugate_one]
  refine ⟨⟨fun y _ => conjugate_one T y,?_,?_⟩,fun a x => ⟨?_,fwd a x⟩⟩
  · intro x z hx hz y hy
    rw [conjugate_mul,hz _ hy,hx _ hy]
  · intro x hx y hy
    have e := congrArg (conjugate T (T.inv x)) (hx _ hy)
    rw [← conjugate_mul,T.inv_mul,conjugate_one] at e
    exact e.symm
  · intro h
    have e := fwd (T.inv a) _ h
    rwa [← conjugate_mul,T.inv_mul,conjugate_one] at e

private theorem search {α : Type} (P : α → Prop) [DecidablePred P] (xs : List α) :
    (∃ x, ¬P x) ∨ (∀ x ∈ xs, P x) := by
  induction xs with
  | nil => exact .inr fun _ h => by cases h
  | cons a xs ih =>
    by_cases h : P a
    · rcases ih with found | all
      · exact .inl found
      · right
        intro x hx
        cases hx with
        | head => exact h
        | tail _ hm => exact all _ hm
    · exact .inl ⟨a,h⟩

theorem separating_conjugator (hs : NonabelianSimple T) {x y : Fin m}
    (hx : x ≠ T.one) (hy : y ≠ T.one) :
    ∃ σ, comm T x (conjugate T σ y) ≠ T.one := by
  rcases search (fun σ => comm T x (conjugate T σ y) = T.one) (Catalog.points m) with h | h
  · exact h
  · let C := fun z => ∃ σ, conjugate T σ y = z
    have stable : ∀ a z, C z → C (conjugate T a z) := by
      rintro a z ⟨σ,rfl⟩
      exact ⟨T.mul a σ,conjugate_mul _ _ _ _⟩
    have xc : Centralizer T C x := by
      rintro z ⟨σ,rfl⟩
      exact fixed_of_comm _ _ _ (h σ (Catalog.point _))
    have all := hs.2 _ (centralizer_normal stable) ⟨x,xc,hx⟩
    have yc : Centralizer T (fun _ => True) y := by
      intro z _
      exact (fixed_iff T y z).mpr ((fixed_iff T z y).mp
        (all z y ⟨T.one,conjugate_one _ _⟩)).symm
    have center := hs.2 _ (centralizer_normal (fun _ _ _ => True.intro)) ⟨y,yc,hy⟩
    obtain ⟨a,b,ne⟩ := hs.1
    exact (ne ((fixed_iff _ _ _).mp (center a b True.intro))).elim

/-- Surjectivity will follow from the bounded lifts. -/
def Hom (G : FinGroup n) (T : FinGroup m) (π : Fin n → Fin m) :=
  ∀ x y, π (G.mul x y) = T.mul (π x) (π y)

variable {π : Fin n → Fin m}

theorem Hom.one (p : Hom G T π) : π G.one = T.one := by
  have e := p G.one G.one
  rw [G.one_mul] at e
  have h := congrArg (T.mul (T.inv (π G.one))) e
  rw [← T.mul_assoc,T.inv_mul,T.one_mul] at h
  exact h.symm

theorem Hom.inv (p : Hom G T π) (x : Fin n) : π (G.inv x) = T.inv (π x) := by
  symm
  apply inv_eq_of_mul_eq_one
  rw [← p,G.mul_inv,p.one]

theorem Hom.conj (p : Hom G T π) (g x : Fin n) :
    π (conjugate G g x) = conjugate T (π g) (π x) := by
  rw [conjugate,p,p,p.inv]; rfl

theorem Hom.map_comm (p : Hom G T π) (x y : Fin n) :
    π (comm G x y) = comm T (π x) (π y) := by
  rw [comm,p,p.conj,p.inv]; rfl

end

section

variable {a n : Nat}

def inverse : SignedWord a → SignedWord a
  | [] => []
  | (i,s)::xs => inverse xs ++ [(i,!s)]

def conjugateWord (g y : SignedWord a) := (g ++ y) ++ inverse g

def commWord (x y : SignedWord a) := conjugateWord x y ++ inverse y

def combine (x y g : SignedWord a) := commWord x (conjugateWord g y)

section

variable (G : FinGroup n) (S : Fin a → Fin n)

theorem eval_append (x y : SignedWord a) :
    evalWord G S (x ++ y) = G.mul (evalWord G S x) (evalWord G S y) := by
  induction x with
  | nil => exact (G.one_mul _).symm
  | cons l x ih =>
    change G.mul (evalLetter G S l) (evalWord G S (x ++ y)) =
      G.mul (G.mul (evalLetter G S l) (evalWord G S x)) (evalWord G S y)
    rw [ih,G.mul_assoc]

theorem eval_inverse (x : SignedWord a) : evalWord G S (inverse x) = G.inv (evalWord G S x) := by
  induction x with
  | nil => exact (inv_one G).symm
  | cons l x ih =>
    obtain ⟨i,s⟩ := l
    have flip : evalWord G S [(i,!s)] = G.inv (evalLetter G S (i,s)) := by
      rw [evalWord_cons,show evalWord G S [] = G.one from rfl,G.mul_one]
      cases s with
      | false => exact (inv_inv G _).symm
      | true => rfl
    rw [inverse,eval_append,ih,flip,evalWord_cons,inv_mul_rev]

theorem eval_conjugate (g y : SignedWord a) :
    evalWord G S (conjugateWord g y) = conjugate G (evalWord G S g) (evalWord G S y) := by
  rw [conjugateWord,eval_append,eval_append,eval_inverse]; rfl

theorem eval_combine (x y g : SignedWord a) :
    evalWord G S (combine x y g) =
      comm G (evalWord G S x) (conjugate G (evalWord G S g) (evalWord G S y)) := by
  rw [combine,commWord,eval_append,eval_inverse,eval_conjugate,eval_conjugate]; rfl

end

structure CostLaws (W : Type) [Zero W] [Add W] [LE W] : Prop where
  zero_add : ∀ x : W, 0 + x = x
  comm : ∀ x y : W, x + y = y + x
  assoc : ∀ x y z : W, x + y + z = x + (y + z)
  refl : ∀ x : W, x ≤ x
  trans : ∀ {x y z : W}, x ≤ y → y ≤ z → x ≤ z
  mono : ∀ {x y z t : W}, x ≤ y → z ≤ t → x + z ≤ y + t

variable {W : Type} [Zero W] [Add W] [LE W] {w : W} {i j : Nat} (L : CostLaws W)

def cost (ω : Fin a → W) : SignedWord a → W
  | [] => 0
  | l::xs => ω l.1 + cost ω xs

def times (w : W) : Nat → W
  | 0 => 0
  | n+1 => times w n + w

private theorem four_terms (i : Nat) :
    i + (1+i+1) + i + (1+i+1) = 4*i+4 := by
  rw [Nat.add_comm 1 i,Nat.add_assoc i 1 1,
    ← Nat.add_assoc i i 2,Nat.add_add_add_comm (i+i+2) i i 2,
    Nat.add_right_comm (i+i) 2 i, Nat.add_add_add_comm (i+i+i) 2 i 2]
  rw [Nat.succ_mul 3,Nat.succ_mul 2,Nat.two_mul]

include L

theorem times_one (w : W) : times w 1 = w := L.zero_add _

theorem times_add (w : W) (i j : Nat) : times w (i+j) = times w i + times w j := by
  induction j with
  | zero => exact ((L.comm _ 0).trans (L.zero_add _)).symm
  | succ j ih =>
    change times w (i+j) + w = times w i + (times w j + w)
    rw [ih,L.assoc]

theorem times_mono (hw : 0 ≤ w) (h : i ≤ j) : times w i ≤ times w j := by
  induction h with
  | refl => exact L.refl _
  | step _ ih =>
    have q := L.mono ih hw
    rw [L.comm _ 0,L.zero_add] at q
    exact q

theorem cost_append (ω : Fin a → W) (x y : SignedWord a) :
    cost ω (x ++ y) = cost ω x + cost ω y := by
  induction x with
  | nil => exact (L.zero_add _).symm
  | cons l x ih =>
    change ω l.1 + cost ω (x ++ y) = ω l.1 + cost ω x + cost ω y
    rw [ih,L.assoc]

theorem cost_inverse (ω : Fin a → W) (x : SignedWord a) : cost ω (inverse x) = cost ω x := by
  induction x with
  | nil => rfl
  | cons l x ih =>
    obtain ⟨i,s⟩ := l
    rw [inverse,cost_append L,ih]
    change cost ω x + (ω i + 0) = ω i + cost ω x
    rw [L.comm _ 0,L.zero_add,L.comm]

theorem cost_conjugate (ω : Fin a → W) (g y : SignedWord a) :
    cost ω (conjugateWord g y) = cost ω g + cost ω y + cost ω g := by
  rw [conjugateWord,cost_append L,cost_append L,cost_inverse L]

theorem cost_combine (ω : Fin a → W) {x y g : SignedWord a}
    (hx : cost ω x ≤ times w i) (hy : cost ω y ≤ times w i) (hg : cost ω g ≤ w) :
    cost ω (combine x y g) ≤ times w (4*i+4) := by
  rw [combine,commWord,cost_append L,cost_inverse L,cost_conjugate L,cost_conjugate L,
    ← four_terms, times_add L, times_add L w (i+(1+i+1)), times_add L w i,
    times_add L w (1+i), times_add L w 1, times_one L]
  have hc := L.mono (L.mono hg hy) hg
  exact L.mono (L.mono (L.mono hx hc) hx) hc

end

section

variable {m n a r : Nat} {G : FinGroup n} {T : FinGroup m} {π : Fin n → Fin m}
  {N : Fin r → Fin n → Prop} {S : Fin a → Fin n} {W : Type} [Zero W] [Add W] [LE W] {ω : Fin a → W}
  {w : W}

/-- Detection at cost w. The weights of the two signs agree by construction.
The short lifts imply surjectivity, so there is no separate onto premise. -/
structure Detected (G : FinGroup n) (T : FinGroup m) (π : Fin n → Fin m)
    (N : Fin r → Fin n → Prop) (S : Fin a → Fin n) (ω : Fin a → W) (w : W) : Prop where
  positive : 0 < r
  projection : Hom G T π
  simple : NonabelianSimple T
  normal : ∀ i, Normal G (N i)
  witness : ∀ i, ∃ x : SignedWord a,
    N i (evalWord G S x) ∧ π (evalWord G S x) ≠ T.one ∧ cost ω x ≤ w
  lift : ∀ σ, ∃ g : SignedWord a, π (evalWord G S g) = σ ∧ cost ω g ≤ w

theorem budget_positive (j : Nat) : 1 ≤ budget j := by
  cases j with
  | zero => exact Nat.le_refl _
  | succ j => exact Nat.le_trans (show 1 ≤ 4 by decide) (Nat.le_add_left _ _)

theorem subtree (L : CostLaws W) (hw : 0 ≤ w) (h : Detected G T π N S ω w)
    (t : Tree (Fin r)) (lo hi : Nat) (depth : Depth lo hi t) :
    ∃ x : SignedWord a, (∀ i ∈ leaves t, N i (evalWord G S x)) ∧
      π (evalWord G S x) ≠ T.one ∧ cost ω x ≤ times w (budget hi) := by
  induction t generalizing lo hi with
  | leaf i =>
    obtain ⟨x,mem,ne,hx⟩ := h.witness i
    refine ⟨x,?_,ne,L.trans hx ?_⟩
    · intro j hj
      cases hj with
      | head => exact mem
      | tail _ hn => cases hn
    · have le := times_mono L hw (budget_positive hi)
      rwa [times_one L] at le
  | join p q left right =>
    cases hi with
    | zero => exact False.elim depth
    | succ j =>
      obtain ⟨x,mx,nx,cx⟩ := left (lo-1) j depth.1
      obtain ⟨y,my,ny,cy⟩ := right (lo-1) j depth.2
      obtain ⟨σ,ne⟩ := separating_conjugator h.simple nx ny
      obtain ⟨g,hg,cg⟩ := h.lift σ
      refine ⟨combine x y g,?_,?_,cost_combine L ω cx cy cg⟩
      · intro i hi
        rw [eval_combine]
        apply preserved (h.normal i)
        rcases List.mem_append.mp hi with leftMem | rightMem
        · exact .inl (mx _ leftMem)
        · exact .inr (my _ rightMem)
      · rw [eval_combine,h.projection.map_comm,h.projection.conj,hg]
        exact ne

/-- Exact height, preserving the one-witness bound when r = 1. -/
theorem kernel_tree_sharp (L : CostLaws W) (hw : 0 ≤ w) (h : Detected G T π N S ω w) :
    ∃ j, Ceiling r j ∧ ∃ x : SignedWord a, (∀ i, N i (evalWord G S x)) ∧
      π (evalWord G S x) ≠ T.one ∧ cost ω x ≤ times w (budget j) := by
  have pos : 0 < (Catalog.points r).length := by rw [catalog_points_length]; exact h.positive
  obtain ⟨j,ceil,t,eq,depth⟩ := balanced _ pos
  rw [catalog_points_length] at ceil
  obtain ⟨x,mx,nx,cx⟩ := subtree L hw h t _ _ depth
  rw [eq] at mx
  exact ⟨j,ceil,x,fun i => mx i (Catalog.point _),nx,cx⟩

/-- Combine the kernel tests with symmetric weights in an ordered additive
commutative monoid. The factor 10 is absolute. -/
theorem kernel_tree (L : CostLaws W) (hw : 0 ≤ w) (h : Detected G T π N S ω w) :
    ∃ x : SignedWord a, (∀ i, N i (evalWord G S x)) ∧
      π (evalWord G S x) ≠ T.one ∧ cost ω x ≤ times w (10 * r^2) := by
  obtain ⟨j,ceil,x,mx,nx,cx⟩ := kernel_tree_sharp L hw h
  exact ⟨x,mx,nx,L.trans cx (times_mono L hw (quadratic ceil h.positive))⟩

theorem nat_cost_laws : CostLaws Nat :=
  ⟨Nat.zero_add,Nat.add_comm,Nat.add_assoc,Nat.le_refl,Nat.le_trans,Nat.add_le_add⟩

theorem times_nat (w j : Nat) : times w j = j*w := by
  induction j with
  | zero => exact (Nat.zero_mul _).symm
  | succ j ih => rw [times,ih,Nat.succ_mul]

theorem kernel_tree_nat {ω : Fin a → Nat} {w : Nat} (h : Detected G T π N S ω w) :
    ∃ x : SignedWord a, (∀ i, N i (evalWord G S x)) ∧
      π (evalWord G S x) ≠ T.one ∧ cost ω x ≤ 10 * r^2 * w := by
  rw [← times_nat]
  exact kernel_tree nat_cost_laws (Nat.zero_le _) h

end

end SWP.KernelTests
