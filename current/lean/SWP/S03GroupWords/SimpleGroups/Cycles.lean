import SWP.S03GroupWords.SimpleGroups.ThreeCycles

/-! # Actual lists of three-cycles of length at most d -/

namespace SWP.Cycles
open SWP.PositiveWalk SWP.Pure SWP.Support
variable {n a d k : Nat} {G : FinGroup n} {A : Action G d} {S : Fin a → Fin n}

set_option genInjectivity false in
structure Three (d : Nat) where
  a : Fin d
  b : Fin d
  c : Fin d
  ok : Triple a b c

def Three.act (s : Three d) := cycle s.a s.b s.c

def product : List (Three d) → Fin d → Fin d
  | [], i => i
  | s::xs, i => s.act (product xs i)

theorem product_append (xs ys : List (Three d)) (i) :
    product (xs++ys) i = product xs (product ys i) := by
  induction xs with
  | nil => rfl
  | cons s xs ih => rw [List.cons_append,product,product,ih]

theorem same (a b c : Fin d) (ab : a ≠ b) (ac : a ≠ c) :
    ∃ xs : List (Three d), xs.length ≤ 1 ∧ ∀ i, product xs i = trans a b (trans a c i) := by
  by_cases eq : c = b
  · subst c
    exact ⟨[],Nat.zero_le _,fun i => (trans_twice _ _ _).symm⟩
  · exact ⟨[⟨a,c,b,ac,ab,eq⟩],Nat.le_refl _,fun _ => rfl⟩

/-- A common bridging transposition handles the equal, overlapping
and disjoint cases without introducing any degenerate cycle. -/
theorem pair (s t : Flip d) :
    ∃ xs : List (Three d), xs.length ≤ 2 ∧ ∀ i, product xs i = s.act (t.act i) := by
  obtain ⟨a,b,c,e,ab,ac,ce,h⟩ := bridge_pair s t
  obtain ⟨xs,px,hx⟩ := same a b c ab ac
  obtain ⟨ys,py,hy⟩ := same c a e (Ne.symm ac) ce
  refine ⟨xs++ys,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add px py
  · intro i
    rw [product_append,hx,hy,h]

theorem pairs (xs : List (Flip d)) (len : xs.length = k+k) :
    ∃ ys : List (Three d), ys.length ≤ xs.length ∧ ∀ i, product ys i = Support.run xs i := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨[],Nat.le_refl _,fun _ => rfl⟩
    | cons _ _ => exact (Nat.noConfusion len)
  | succ k ih =>
    rw [Nat.succ_add,Nat.add_succ] at len
    cases xs with
    | nil => exact (Nat.noConfusion len)
    | cons s xs =>
      cases xs with
      | nil => exact (Nat.noConfusion (Nat.succ.inj len))
      | cons t ts =>
        obtain ⟨ys,le,eq⟩ := ih ts (Nat.succ.inj (Nat.succ.inj len))
        obtain ⟨zs,up,h⟩ := pair s t
        refine ⟨zs++ys,?_,?_⟩
        · rw [List.length_append,Nat.add_comm]
          change _ ≤ ts.length+2
          exact Nat.add_le_add le up
        · intro i
          rw [product_append,h,eq]
          rfl

/-- Lemma 3.14. Every factor has three distinct points. -/
theorem width {f : Fin d → Fin d} (even : Support.Even f) :
    ∃ xs : List (Three d), xs.length ≤ d ∧ ∀ i, product xs i = f i := by
  rcases Nat.eq_zero_or_pos d with eq|pos
  · subst d
    exact ⟨[],Nat.le_refl _,fun i => (Nat.not_lt_zero _ i.isLt).elim⟩
  · obtain ⟨xs,_,lt,len,h⟩ := short_even pos even
    obtain ⟨ys,le,e⟩ := pairs xs len
    exact ⟨ys,Nat.le_trans le (Nat.le_of_lt lt),fun i => (e i).trans (h i)⟩

/-! ## Spelling and padding over the alternating list -/

/-- One numbering of the identity and all genuine three-cycles. -/
structure Listing (A : Action G d) (S : Fin a → Fin n) : Prop where
  distinct : ∀ i j, S i = S j → i = j
  unit : ∃ i, S i = G.one
  includeThree : ∀ c : Three d, ∃ i, ∀ j, A.act (S i) j = c.act j
  only : ∀ i, S i = G.one ∨ ∃ c : Three d, ∀ j, A.act (S i) j = c.act j

theorem Listing.spells (h : Listing A S) (xs : List (Three d)) :
    ∃ w : PositiveWord a, w.length = xs.length ∧
      ∀ j, A.act (evalPositive G S w) j = product xs j := by
  induction xs with
  | nil => exact ⟨[],rfl,A.one⟩
  | cons c xs ih =>
    obtain ⟨w,len,ok⟩ := ih
    obtain ⟨i,e⟩ := h.includeThree c
    refine ⟨i::w,congrArg Nat.succ len,?_⟩
    intro j
    change A.act (G.mul (S i) _) j = _
    rw [A.mul,e,ok,product]

theorem spell (alt : Alternating A) (h : Listing A S) (x : Fin n) :
    ∃ w : PositiveWord a, w.length ≤ d ∧ evalPositive G S w = x := by
  obtain ⟨xs,le,eq⟩ := width (alt.even x)
  obtain ⟨w,len,ok⟩ := h.spells xs
  exact ⟨w,Nat.le_trans (Nat.le_of_eq len) le,alt.faithful _ _ (fun i => (ok i).trans (eq i))⟩

theorem Listing.inv (h : Listing A S) (alt : Alternating A) (i : Fin a) :
    ∃ j, S j = G.inv (S i) := by
  rcases h.only i with e|⟨c,hc⟩
  · rw [e,inv_one]
    exact h.unit
  obtain ⟨j,hj⟩ := h.includeThree ⟨c.a,c.c,c.b,triple_reverse c.ok⟩
  refine ⟨j,alt.faithful _ _ ?_⟩
  intro p
  apply A.inj (S i)
  rw [hj,hc,← A.mul,G.mul_inv,A.one]
  exact cycle_undo _ _ _ _

theorem Listing.conjugation (h : Listing A S) (alt : Alternating A) (x : Fin n) (i : Fin a) :
    ∃ j, S j = conjugate G x (S i) := by
  rcases h.only i with e|⟨c,hc⟩
  · rw [e,conjugate_identity]
    exact h.unit
  have valid : Triple (A.act x c.a) (A.act x c.b) (A.act x c.c) :=
    ⟨fun e => c.ok.1 (A.inj x _ _ e),fun e => c.ok.2.1 (A.inj x _ _ e),
      fun e => c.ok.2.2 (A.inj x _ _ e)⟩
  obtain ⟨j,hj⟩ := h.includeThree ⟨_,_,_,valid⟩
  exact ⟨j,alt.faithful _ _ fun p => (hj p).trans (act_conjugate (x:=x)
    (a:=c.a) (b:=c.b) (c:=c.c) hc p).symm⟩

theorem pad {w : PositiveWord a} (unit : ∃ i, S i = G.one) (le : w.length ≤ k) :
    ∃ v : PositiveWord a, v.length = k ∧ evalPositive G S v = evalPositive G S w := by
  obtain ⟨i,hi⟩ := unit
  induction le with
  | refl => exact ⟨w,rfl,rfl⟩
  | step _ ih =>
    obtain ⟨v,len,e⟩ := ih
    refine ⟨i::v,congrArg Nat.succ len,?_⟩
    change G.mul (S i) (evalPositive G S v) = _
    rw [hi,G.one_mul,e]

theorem padded (alt : Alternating A) (h : Listing A S) (x : Fin n) :
    ∃ w : PositiveWord a, w.length = d ∧ evalPositive G S w = x := by
  obtain ⟨w,len,e⟩ := spell alt h x
  obtain ⟨v,lv,hv⟩ := pad h.unit len
  exact ⟨v,lv,hv.trans e⟩

section
open Counting
open Extract (pack unpack)

/-! ## Numbering the alternating list without duplicates -/

def IsLetter (A : Action G d) (x : Fin n) :=
  x = G.one ∨ ∃ i j k : Fin d, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∀ t, A.act x t = cycle i j k t

instance letterDec (A : Action G d) : DecidablePred (IsLetter A) := by
  intro x
  let _ (i j : Fin d) := existsDec fun k : Fin d =>
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ t, A.act x t = cycle i j k t
  let _ (i : Fin d) := existsDec fun j : Fin d =>
    ∃ k : Fin d, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ t, A.act x t = cycle i j k t
  let _ := existsDec fun i : Fin d =>
    ∃ j k : Fin d, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ t, A.act x t = cycle i j k t
  unfold IsLetter
  infer_instance

theorem list_exists (alt : Alternating A) : ∃ a, ∃ S : Fin a → Fin n, Listing A S := by
  obtain ⟨S,enum⟩ := Section.enumerate (IsLetter A)
  refine ⟨_,S,enum.inj,enum.cover _ (.inl rfl),?_,?_⟩
  · intro c
    obtain ⟨x,hx⟩ := alt.full _ (cycle_even c.ok)
    obtain ⟨i,rfl⟩ := enum.cover x (.inr ⟨c.a,c.b,c.c,c.ok.1,c.ok.2.1,c.ok.2.2,hx⟩)
    exact ⟨i,hx⟩
  · intro i
    rcases enum.valid i with e|⟨a,b,c,u,v,w,h⟩
    · exact .inl e
    · exact .inr ⟨⟨a,b,c,u,v,w⟩,h⟩

def tag (c : Three d) := (pack (pack c.a c.b) c.c).castSucc

def Records (A : Action G d) (x : Fin n) (k : Fin (d*d*d+1)) :=
  (x = G.one ∧ k = Fin.last _) ∨
  (∃ c : Three d, (∀ j, A.act x j = c.act j) ∧ k = tag c)

theorem records_unique (alt : Alternating A) {x y : Fin n} {i : Fin (d*d*d+1)}
    (u : Records A x i) (v : Records A y i) : x = y := by
  have bad (c : Three d) : Fin.last (d*d*d) ≠ tag c := by
    intro eq
    exact Nat.ne_of_gt (pack (pack c.a c.b) c.c).isLt (congrArg Fin.val eq)
  rcases u with ⟨rfl,rfl⟩|⟨c,hc,rfl⟩
  · rcases v with ⟨e,_⟩|⟨b,_,e⟩
    · exact e.symm
    · exact (bad b e).elim
  · rcases v with ⟨_,e⟩|⟨b,hb,e⟩
    · exact (bad c e.symm).elim
    · have eq : pack (pack c.a c.b) c.c = pack (pack b.a b.b) b.c :=
        Fin.ext (congrArg (@Fin.val (d*d*d+1)) e)
      obtain ⟨t,h3⟩ := unpack eq
      obtain ⟨h1,h2⟩ := unpack t
      apply alt.faithful
      intro j
      rw [hc,hb,Three.act,Three.act,h1,h2,h3]

theorem Listing.count (h : Listing A S) (alt : Alternating A) : a ≤ d*d*d+1 := by
  have all (i) : ∃ k, Records A (S i) k := by
    rcases h.only i with e|⟨c,hc⟩
    · exact ⟨_,.inl ⟨e,rfl⟩⟩
    · exact ⟨_,.inr ⟨c,hc,rfl⟩⟩
  obtain ⟨f,hf⟩ := CosetWords.finite_selection _ all
  have le := Section.card_inj (H:=fun _ => True) (B:=fun _ => True)
    f (fun _ _ => True.intro) (fun i j _ _ e => h.distinct i j (records_unique alt
      (hf i) (e.symm ▸ hf j)))
  rwa [card_full (fun _ => True.intro),card_full (fun _ => True.intro)] at le

end

/-! ## Commutators and powers within the alternating alphabet -/

theorem Listing.meeting (h : Listing A S) (big : 5 ≤ d)
    {p q r : Fin d} (t : Triple p q r) :
    ∃ i j, Extract.Meet A (S i) (S j) p ∧ A.act (S i) p = q ∧ A.act (S j) p = r := by
  obtain ⟨u,up,uq,ur,_⟩ := outside_four big p q r r
  obtain ⟨v,vp,vq,vr,vu⟩ := outside_four big p q r u
  have first : Triple p q u := ⟨t.1,Ne.symm up,Ne.symm uq⟩
  have last : Triple p r v := ⟨t.2.1,Ne.symm vp,Ne.symm vr⟩
  obtain ⟨i,hi⟩ := h.includeThree ⟨_,_,_,first⟩
  obtain ⟨j,hj⟩ := h.includeThree ⟨_,_,_,last⟩
  have left : A.act (S i) p = q := (hi p).trans (cycle_a first)
  have right : A.act (S j) p = r := (hj p).trans (cycle_a last)
  refine ⟨i,j,⟨?_,?_,?_⟩,left,right⟩
  · exact fun e => t.1 (e.symm.trans left)
  · exact fun e => t.2.1 (e.symm.trans right)
  · intro x mx my
    by_cases eq : x = p
    · exact eq
    by_cases y : x = q
    · subst x
      exact (my ((hj _).trans (cycle_fixed (Ne.symm t.1) t.2.2 (Ne.symm vq)))).elim
    by_cases z : x = u
    · subst x
      exact (my ((hj _).trans (cycle_fixed up ur (Ne.symm vu)))).elim
    · exact (mx ((hi _).trans (cycle_fixed eq y z))).elim

theorem Listing.comm (h : Listing A S) (alt : Alternating A) (big : 5 ≤ d)
    (k : Fin a) : ∃ i j, SimpleQuotients.comm G (S i) (S j) = S k := by
  rcases h.only k with e|⟨c,hc⟩
  · refine ⟨k,k,?_⟩
    rw [e]
    exact (SimpleQuotients.comm_one _ _ _).mpr rfl
  obtain ⟨i,j,m,p,q⟩ := h.meeting big c.ok
  refine ⟨i,j,alt.faithful _ _ ?_⟩
  intro x
  have z := m.cycle x
  rw [p,q] at z
  exact z.trans (hc x).symm

theorem triple_turn (c : Three d) (x : Fin d) : c.act (c.act (c.act x)) = x := by
  change cycle c.a c.b c.c (cycle c.a c.b c.c (cycle c.a c.b c.c x)) = _
  by_cases p : x = c.a
  · rw [p,cycle_a c.ok,cycle_b,cycle_c c.ok]
  by_cases q : x = c.b
  · rw [q,cycle_b,cycle_c c.ok,cycle_a c.ok]
  by_cases r : x = c.c
  · rw [r,cycle_c c.ok,cycle_a c.ok,cycle_b]
  · rw [cycle_fixed p q r,cycle_fixed p q r,cycle_fixed p q r]

theorem Listing.third (h : Listing A S) (alt : Alternating A) (i : Fin a) :
    G.mul (S i) (G.mul (S i) (S i)) = G.one := by
  rcases h.only i with e|⟨c,hc⟩
  · rw [e,G.one_mul,G.one_mul]
  apply alt.faithful
  intro x
  rw [A.one,A.mul,A.mul,hc,hc,hc]
  exact triple_turn c x

end SWP.Cycles
