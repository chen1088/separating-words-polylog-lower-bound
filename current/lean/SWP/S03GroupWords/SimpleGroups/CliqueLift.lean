import SWP.S03GroupWords.SimpleGroups.CliqueCube

/-! # Correcting one component while preserving all earlier kernels -/

namespace SWP.Clique
open SWP.PositiveWalk SWP.Sampling SWP.Pure SWP.Counting
open SWP.Support (Action Even)
open SWP.Interval (B)
open SWP.Extract (Cell)
variable {n m b a k l u v t d r D j : Nat} {G : FinGroup n} {H : FinGroup m} {A : Action G d}
  {T : Fin 5 → Fin d} {S : Fin a → Fin n} {x y z : Fin n} {g h : Fin m}

section
open SWP.CosetWords (SignedGenerates)
open SWP.SimpleQuotients (Epi)
variable {X : Fin l → Fin m} {π : Fin m → Fin n} {N : Fin r → Cell m}

def witnessCost (t D : Nat) := (1+10*t^2)*(2*D+1)

theorem base_price (t D : Nat) : D ≤ witnessCost t D := by
  have le : D ≤ 2*D+1 :=
    Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ (by decide))
  exact Nat.le_trans le (Nat.le_mul_of_pos_left _
    (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right _ _)))

theorem witness (simple : SimpleQuotients.NonabelianSimple G) (ep : Epi H G π)
    (short : Short H X π D) (cheap : ∀ i, Cheap H X D (N i))
    (le : r ≤ t) (hg : meet N g) (live : π g ≠ G.one) :
    ∃ w : SignedWord l, meet N (evalWord H X w) ∧ π (evalWord H X w) ≠ G.one ∧
      w.length ≤ witnessCost t D := by
  rcases Nat.eq_zero_or_pos r with zero|pos
  · obtain ⟨w,len,e⟩ := short (π g)
    exact ⟨w,fun i => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq zero))).elim,
      fun h => live (e.symm.trans h),Nat.le_trans len (base_price _ _)⟩
  have data : KernelTests.Detected H G π (fun i => (N i).has) X (fun _ => 1) (2*D+1) := by
    refine ⟨pos,ep.map_mul,simple,fun i => (cheap i).1,
      fun i => (cheap i).live ep (hg i) live,?_⟩
    intro y
    obtain ⟨v,len,e⟩ := short y
    refine ⟨v,e,?_⟩
    rw [Coord.unit_cost]
    exact Nat.le_succ_of_le (Nat.le_trans len (Nat.le_mul_of_pos_left _ (by decide)))
  obtain ⟨w,mem,ne,price⟩ := KernelTests.kernel_tree_nat data
  rw [Coord.unit_cost] at price
  exact ⟨w,mem,ne,Nat.le_trans price (Nat.mul_le_mul_right _
    (Nat.le_trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left le 2)) (Nat.le_add_left _ _)))⟩

def stepCost (d t D : Nat) := 12*d*witnessCost t D

theorem correct (big : 5 ≤ k) (small : k ≤ d) {B : Action G k} (alt : Alternating B)
    (ep : Epi H G π) (short : Short H X π D) (cheap : ∀ i, Cheap H X D (N i))
    (le : r ≤ t) (hg : meet N g) (live : π g ≠ G.one) :
    ∃ w : SignedWord l, meet N (evalWord H X w) ∧ π (evalWord H X w) = π g ∧
      w.length ≤ stepCost d t D := by
  have found := witness (Factors.alternating_simple big alt) ep short cheap le hg live
  have lift : Short H X π (witnessCost t D) := by
    intro y
    obtain ⟨w,len,e⟩ := short y
    exact ⟨w,Nat.le_trans len (base_price t D),e⟩
  obtain ⟨w,h,e,bound⟩ := Powers.alternating_factor big alt ep (normals cheap) lift found (π g)
  exact ⟨w,h,e,Nat.le_trans bound (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small))⟩

/-! ## Bounding the cost by halving the remaining kernel at each correction -/

theorem more (cheap : ∀ i, Cheap H X D (N i)) {K : Cell m} (next : Cheap H X D K) :
    ∀ i, Cheap H X D (Coord.extend N K i) := by
  intro i
  rcases Coord.split i with rfl|⟨j,rfl⟩
  · rw [Coord.extend_last]; exact next
  · rw [Coord.extend_old]; exact cheap j

theorem meet_more (N : Fin r → Cell m) (K : Cell m) (g) :
    meet (Coord.extend N K) g ↔ meet N g ∧ K.has g := by
  constructor
  · intro h
    exact ⟨fun i => by have p := h i.castSucc; rwa [Coord.extend_old] at p,
      by have p := h (Fin.last _); rwa [Coord.extend_last] at p⟩
  · intro h i
    rcases Coord.split i with rfl|⟨j,rfl⟩
    · rw [Coord.extend_last]; exact h.2
    · rw [Coord.extend_old]; exact h.1 _

/-- Only a quotient detecting the current residual is needed. -/
def Detects (H : FinGroup m) (X : Fin l → Fin m) (d D : Nat) (g : Fin m) :=
  ∃ (n k : Nat) (G : FinGroup n) (B : Action G k) (π : Fin m → Fin n),
    5 ≤ k ∧ k ≤ d ∧ Alternating B ∧ Epi H G π ∧ Short H X π D ∧ π g ≠ G.one

theorem descend (gen : SignedGenerates H X) (detect : ∀ g, g ≠ H.one → Detects H X d D g)
    (cap : r+j ≤ t) (cheap : ∀ i, Cheap H X D (N i))
    (size : coreCard (meet N) ≤ 2^j) (hg : meet N g) :
    ∃ w : SignedWord l, w.length ≤ j*stepCost d t D ∧ evalWord H X w = g := by
  induction j generalizing r g with
  | zero =>
    refine ⟨[],Nat.zero_le _,?_⟩
    by_cases eq : g = H.one
    · exact eq.symm
    have lt := card_lt (P:=fun y => y = H.one) (Q:=meet N)
      (fun y e => e.symm ▸ (normals cheap).1.1) hg eq
    rw [card_single H.one (fun _ => Iff.rfl)] at lt
    exact (Nat.not_le_of_lt lt size).elim
  | succ j ih =>
    by_cases e : g = H.one
    · exact ⟨[],Nat.zero_le _,e.symm⟩
    obtain ⟨n,k,G,B,π,big,le,alt,ep,short,ne⟩ := detect g e
    have small := Nat.le_trans (Nat.le_add_right r (j+1)) cap
    obtain ⟨w,hw,eq,len⟩ := correct big le alt ep short cheap small hg ne
    have next := more cheap (short_kernel gen ep short)
    have decrease := strictSubgroup_half_card H _ _ (normals cheap).1 (normals next).1
      (fun u h => ((meet_more _ _ u).mp h).1) g hg (fun h => ne ((meet_more _ _ g).mp h).2)
    let y := evalWord H X w
    have remain : meet (Coord.extend N (ker G π)) (H.mul g (H.inv y)) := by
      apply (meet_more _ _ _).mpr
      refine ⟨(normals cheap).1.2.1 _ _ hg ((normals cheap).1.2.2 _ hw),?_⟩
      change π (H.mul g (H.inv (evalWord H X w))) = G.one
      rw [ep.map_mul,ep.inv,eq,G.mul_inv]
    rw [Nat.pow_succ,Nat.mul_comm (2^j)] at size
    have cnt := Nat.le_of_mul_le_mul_left (Nat.le_trans decrease size) (by decide)
    have sum : r+1+j ≤ t := by rw [Nat.succ_add,← Nat.add_succ]; exact cap
    obtain ⟨u,lu,eu⟩ := ih sum next cnt remain
    refine ⟨u++w,?_,?_⟩
    · rw [List.length_append,Nat.succ_mul]
      exact Nat.add_le_add lu len
    · rw [KernelTests.eval_append,eu,H.mul_assoc,H.inv_mul,H.mul_one]

def diameter (d t D : Nat) := t*stepCost d t D

theorem width (gen : SignedGenerates H X) (detect : ∀ g, g ≠ H.one → Detects H X d D g)
    (size : m ≤ 2^t) (g : Fin m) :
    ∃ w : SignedWord l, w.length ≤ diameter d t D ∧ evalWord H X w = g :=
  descend (N:=fun i : Fin 0 => i.elim0) gen detect (by rw [Nat.zero_add])
    (fun i => i.elim0) (Nat.le_trans (coreCard_le_n _) size) (fun i => i.elim0)

end

section
variable {X : Fin l → Fin m} {ρ : Fin m → Fin n} {B₀ : Action H k}

/-! ## Turning short cycles on a component into a detecting quotient -/

def Supplies (B₀ : Action H k) (X : Fin l → Fin m) (u : Nat) :=
  ∀ c : Cycles.Three k, ∃ w : SignedWord l, w.length ≤ u ∧
    ∀ i, B₀.act (evalWord H X w) i = c.act i

theorem Supplies.product (short : Supplies B₀ X u) (xs : List (Cycles.Three k)) :
    ∃ w : SignedWord l, w.length ≤ xs.length*u ∧
      ∀ i, B₀.act (evalWord H X w) i = Cycles.product xs i := by
  induction xs with
  | nil => exact ⟨[],Nat.zero_le _,B₀.one⟩
  | cons c cs ih =>
    obtain ⟨v,lv,ev⟩ := short c
    obtain ⟨w,lw,ew⟩ := ih
    refine ⟨v++w,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ u]
      exact Nat.add_le_add lv lw
    · intro i
      rw [KernelTests.eval_append,B₀.mul,ew,ev]
      rfl

theorem Supplies.lift (short : Supplies B₀ X u) (f : Fin k → Fin k) (hf : Support.Even f) :
    ∃ w : SignedWord l, w.length ≤ k*u ∧ ∀ i, B₀.act (evalWord H X w) i = f i := by
  obtain ⟨xs,len,h⟩ := Cycles.width hf
  obtain ⟨w,lw,ew⟩ := short.product xs
  exact ⟨w,Nat.le_trans lw (Nat.mul_le_mul_right _ len),fun i => (ew i).trans (h i)⟩

theorem Supplies.detect (short : Supplies B₀ X u)
    (big : 5 ≤ k) (small : k ≤ d) (even : ∀ g, Support.Even (B₀.act g))
    (move : ∃ i, B₀.act g i ≠ i) : Detects H X d (d*u) g := by
  obtain ⟨Y,A,alt⟩ := Gain.alternating (Nat.le_trans (by decide : 2 ≤ 5) big)
  obtain ⟨π,act⟩ := CosetWords.finite_selection (fun g y => ∀ i, A.act y i = B₀.act g i)
    (fun h => alt.full _ (even h))
  have onto : Short H X π (d*u) := by
    intro y
    obtain ⟨w,len,e⟩ := short.lift _ (alt.even y)
    exact ⟨w,Nat.le_trans len (Nat.mul_le_mul_right _ small),
      alt.faithful _ _ (fun i => (act _ i).trans (e i))⟩
  refine ⟨_,_,_,_,π,big,small,alt,⟨?_,?_⟩,onto,?_⟩
  · intro h h'
    apply alt.faithful
    intro i
    rw [act,B₀.mul,A.mul,act,act]
  · intro y
    obtain ⟨w,_,e⟩ := onto y
    exact ⟨_,e⟩
  · obtain ⟨i,ne⟩ := move
    intro h
    exact ne (by rw [← act,h,A.one])

/-! ## Short projected triple paths lifted through the window generators -/

def projected (X : Fin l → Fin m) (ρ : Fin m → Fin n) (z : Fin n) :=
  ∃ i, ρ (X i) = z

instance projectedDec (X : Fin l → Fin m) (ρ : Fin m → Fin n) : DecidablePred (projected X ρ) :=
  fun z => existsDec (fun i => ρ (X i) = z)

theorem ratio_word (p : KernelTests.Hom H G ρ) (X : Fin l → Fin m) (z : Fin n) :
    ∃ w : SignedWord l, w.length ≤ 2 ∧
      ρ (evalWord H X w) = Extract.alphabet G (projected X ρ) z := by
  unfold Extract.alphabet
  by_cases h : Extract.Ratio G (projected X ρ) z
  · rw [ite_eq_left h]
    obtain ⟨x,y,⟨i,rfl⟩,⟨j,rfl⟩,e⟩ := h.pair
    refine ⟨[(i,false)] ++ [(j,true)],Nat.le_refl _,?_⟩
    rw [KernelTests.eval_append,CosetWords.eval_single,CosetWords.eval_single]
    change ρ (H.mul (H.inv (X i)) (X j)) = z
    rw [p,p.inv,e]
  · rw [ite_eq_right h]
    exact ⟨[],Nat.zero_le _,p.one⟩

theorem ratio_lift (p : KernelTests.Hom H G ρ)
    (h : Extract.Power G (projected X ρ) u z) :
    ∃ w : SignedWord l, w.length ≤ u*2 ∧ ρ (evalWord H X w) = z := by
  obtain ⟨w,len,rfl⟩ := h
  obtain ⟨F,hF⟩ := CosetWords.finite_selection (fun z (w : SignedWord l) =>
    w.length ≤ 2 ∧ ρ (evalWord H X w) = Extract.alphabet G (projected X ρ) z) (ratio_word p X)
  refine ⟨CosetWords.lift F w,Nat.le_trans (CosetWords.lift_length F (fun i => (hF i).1) w)
    (Nat.mul_le_mul_right _ len),?_⟩
  rw [CosetWords.lift_eval]
  exact CosetWords.map_eval H G ρ p _ _ (fun i => (hF i).2) w

def cycleCost (d : Nat) := (2*d^3+8)*2

theorem lift_triples {U : Fin d → Prop} {e : Fin k → Fin d} {c : Fin d → Fin k}
    (p : KernelTests.Hom H G ρ) (num : Section.Numbering U e c)
    (law : ∀ g i, e (B₀.act g i) = A.act (ρ g) (e i))
    (links : ∀ i j, U i → U j → Extract.Linked A (projected X ρ) i j) :
    Supplies B₀ X (cycleCost d) := by
  intro f
  have t := OrbitCorrection.map_triple num f.ok
  have edge := Extract.edge_of_linked
    (links _ _ (num.valid f.a) (num.valid f.b)) (links _ _ (num.valid f.a) (num.valid f.c)) t
  obtain ⟨z,hz,act⟩ := edge.short
  obtain ⟨w,len,h⟩ := ratio_lift p hz
  refine ⟨w,len,?_⟩
  intro i
  apply num.inj
  rw [law,h,act,Cycles.Three.act,OrbitCorrection.map_cycle num]

end

section
variable {X : Fin l → Fin m} {ρ : Fin m → Fin n} {B₀ : Action H k}
open SWP.Extract (Linked linked)
variable {Q : Fin n → Prop} [DecidablePred Q] {i : Fin d}

/-! ## All projected generators are supported in linked sets of five points -/

def Frame (T : Fin 5 → Fin d) := ∀ i j, T i = T j → i = j

theorem Frame.map (t : Frame T) (c : Cycles.Three 5) : Triple (T c.a) (T c.b) (T c.c) :=
  ⟨fun h => c.ok.1 (t _ _ h),fun h => c.ok.2.1 (t _ _ h),fun h => c.ok.2.2 (t _ _ h)⟩

def Face (A : Action G d) (T : Fin 5 → Fin d) (c : Cycles.Three 5) (z : Fin n) :=
  ∀ i, A.act z i = cycle (T c.a) (T c.b) (T c.c) i

theorem Face.inside {c : Cycles.Three 5} (h : Face A T c z) : Extract.Inside A (region T) z :=
  Extract.triple_inside ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ h

theorem clique (t : Frame T) (one : Q G.one)
    (all : ∀ c, ∃ z, Q z ∧ Face A T c z) (i j) : Linked A Q (T i) (T j) := by
  by_cases e : i = j
  · exact .inl (congrArg T e)
  obtain ⟨k,ki,kj,_⟩ := outside_four (Nat.le_refl 5) i j j j
  let c : Cycles.Three 5 := ⟨i,j,k,e,ki.symm,kj.symm⟩
  obtain ⟨z,hz,act⟩ := all c
  have ratio : Extract.Ratio G Q z := ⟨G.one,one,by rw [G.one_mul]; exact hz⟩
  exact .inr ⟨T k,Extract.seed (t.map c) (ratio.short.mono (by decide)) act⟩

def Piece (A : Action G d) (Q : Fin n → Prop) [DecidablePred Q] (z : Fin n) :=
  z = G.one ∨ ∃ T : Fin 5 → Fin d, Frame T ∧
    (∀ j k, Linked A Q (T j) (T k)) ∧ ∃ c, Face A T c z

theorem Piece.active (p : Piece A Q z) (mv : A.act z i ≠ i) :
    ∃ T : Fin 5 → Fin d, Frame T ∧ (∀ j, Linked A Q i (T j)) ∧ ∃ c, Face A T c z := by
  rcases p with rfl|⟨T,h,all,c,hc⟩
  · exact (mv (A.one _)).elim
  obtain ⟨j,e⟩ := hc.inside _ mv
  exact ⟨T,h,fun k => by rw [← e]; exact all j k,c,hc⟩

theorem Piece.moves (p : Piece A Q z) (i : Fin d) : Linked A Q i (A.act z i) := by
  by_cases e : A.act z i = i
  · exact .inl e.symm
  obtain ⟨T,_,all,c,hc⟩ := p.active e
  obtain ⟨j,h⟩ := hc.inside _ (Extract.moves_to e)
  rw [← h]
  exact all _

theorem Piece.large (p : Piece A Q z) (mv : A.act z i ≠ i) : 5 ≤ coreCard (Linked A Q i) := by
  obtain ⟨T,t,all,_⟩ := p.active mv
  have eq : coreCard (n:=5) (fun _ => True) = 5 := card_full (fun _ => trivial)
  exact Nat.le_trans (Nat.le_of_eq eq.symm)
    (Section.card_inj T (fun j _ => all j) (fun a b _ _ => t a b))

/-! ## The generated group preserves each component and every moved point has four neighbors -/

theorem stay (p : KernelTests.Hom H G ρ) (gen : CosetWords.SignedGenerates H X)
    (pieces : ∀ i, Piece A Q (ρ (X i))) (g : Fin m) (j : Fin d) :
    Linked A Q j (A.act (ρ g) j) := by
  let K := fun h => ∀ i, Linked A Q i (A.act (ρ h) i)
  have sub : FiniteSubgroup H K := by
    refine ⟨?_,?_,?_⟩
    · intro i
      rw [p.one,A.one]
      exact .inl rfl
    · intro g h hg hh i
      rw [p,A.mul]
      exact (linked A Q).trans _ _ _ (hh i) (hg _)
    · intro g hg i
      have t := (hg (A.act (G.inv (ρ g)) i)).symm
      rw [A.redo] at t
      rw [p.inv]
      exact t
  obtain ⟨w,rfl⟩ := gen g
  exact Powers.word_in sub (S:=X) (fun i => (pieces i).moves) w j

theorem large (p : KernelTests.Hom H G ρ) (gen : CosetWords.SignedGenerates H X)
    (pieces : ∀ j, Piece A Q (ρ (X j))) (mv : A.act (ρ g) i ≠ i) :
    5 ≤ coreCard (Linked A Q i) := by
  rcases casesOf (fun j => A.act (ρ (X j)) i ≠ i) with ⟨j,hj⟩|none
  · exact (pieces j).large hj
  let K := fun h => A.act (ρ h) i = i
  have sub : FiniteSubgroup H K := by
    refine ⟨?_,?_,?_⟩
    · unfold K
      rw [p.one,A.one]
    · intro g h hg hh
      unfold K at *
      rw [p,A.mul,hh,hg]
    · intro g hg
      unfold K at *
      rw [p.inv]
      exact A.inj _ _ _ ((A.redo _ _).trans hg.symm)
  obtain ⟨w,rfl⟩ := gen g
  exact (mv (Powers.word_in sub (S:=X) (fun j => Decidable.byContradiction (none j)) w)).elim

/-! ## An active component gives a small alternating quotient separating the residual -/

theorem Piece.even {e : Fin k → Fin d} {c : Fin d → Fin k}
    (num : Section.Numbering (Linked A Q i) e c)
    (p : Piece A Q z) (law : ∀ j, e (B₀.act g j) = A.act z (e j)) :
    Support.Even (B₀.act g) := by
  rcases casesOf (fun j => A.act z (e j) ≠ e j) with ⟨j,mv⟩|none
  · obtain ⟨T,t,all,f,hf⟩ := p.active mv
    have mem (a) := (linked A Q).trans _ _ _ (num.valid j) (all a)
    have eq (a) := num.decode _ (mem a)
    have u : Frame (fun a => c (T a)) := fun a b h =>
      t a b ((eq a).symm.trans ((congrArg e h).trans (eq b)))
    apply (cycle_even (u.map f)).congr
    intro a
    apply num.inj
    rw [OrbitCorrection.map_cycle num,eq,eq,eq,law,hf]
  · apply Support.even_id.congr
    intro j
    apply num.inj
    exact ((law j).trans (Decidable.byContradiction (none j))).symm

theorem detect (p : KernelTests.Hom H G ρ) (gen : CosetWords.SignedGenerates H X)
    (pieces : ∀ j, Piece A (projected X ρ) (ρ (X j))) (mv : A.act (ρ g) i ≠ i) :
    Detects H X d (d*cycleCost d) g := by
  let R := linked A (projected X ρ)
  obtain ⟨e,c,num⟩ := Section.number _ (R.refl i)
  have st (h j) (hj : Extract.Linked A (projected X ρ) i j) :=
    R.trans _ _ _ hj (stay p gen pieces h j)
  let B := OrbitCorrection.restrict_action A p num st
  have law := OrbitCorrection.restrict_law A p num st
  have supplied : Supplies B X (cycleCost d) :=
    lift_triples p num law (fun j k bj bk => R.trans _ _ _ (R.symm _ _ bj) bk)
  apply supplied.detect (large p gen pieces mv) (coreCard_le_n _)
  · intro h
    obtain ⟨w,rfl⟩ := gen h
    exact Powers.word_in (OrbitCorrection.even_group B) (S:=X)
      (fun j => (pieces j).even num (law _)) w
  · refine ⟨c i,?_⟩
    intro eq
    apply mv
    have h := law g (c i)
    change B.act g (c i) = c i at eq
    rw [eq,num.decode _ (R.refl i)] at h
    exact h.symm

end

/-! ## The local subgroup generated by the five-point letters -/

def Letter (A : Action G d) (T : Fin 5 → Fin d) (z : Fin n) :=
  z = G.one ∨ ∃ i j k, Triple i j k ∧ ∀ r, A.act z r = cycle (T i) (T j) (T k) r

instance letterDec (A : Action G d) (T : Fin 5 → Fin d) : DecidablePred (Letter A T) := by
  intro z
  unfold Letter Triple
  exact @instDecidableOr _ _ _ (@existsDec 5 _ (fun _ => @existsDec 5 _
    (fun _ => existsDec _)))

def pick (A : Action G d) (T : Fin 5 → Fin d) (z : Fin n) := if Letter A T z then z else G.one

abbrev localGroup (A : Action G d) (T : Fin 5 → Fin d) := Powers.Span G (pick A T)

theorem Letter.member (u : Letter A T z) : localGroup A T z := by
  have e := Powers.in_span G (pick A T) z
  have h : pick A T z = z := ite_eq_left u
  rwa [h] at e

theorem pick_letter (A : Action G d) (T : Fin 5 → Fin d) (z) : Letter A T (pick A T z) := by
  unfold pick
  by_cases h : Letter A T z
  · rwa [ite_eq_left h]
  · rw [ite_eq_right h]
    exact .inl rfl

theorem Letter.inside (u : Letter A T z) : Extract.Inside A (region T) z := by
  rcases u with rfl|⟨i,j,k,h,eq⟩
  · exact (Extract.inside_group _ _).1
  exact Face.inside (c:=⟨i,j,k,h⟩) eq

theorem localized (A : Action G d) (T : Fin 5 → Fin d) (z) (h : localGroup A T z) :
    Extract.Inside A (region T) z := by
  obtain ⟨w,rfl⟩ := h
  exact Powers.word_in (Extract.inside_group _ _) (fun i => (pick_letter _ _ i).inside) w

theorem makes (alt : Alternating A) (t : Frame T) (c : Cycles.Three 5) :
    ∃ z, Letter A T z ∧ Face A T c z := by
  obtain ⟨z,hz⟩ := alt.full _ (cycle_even (t.map c))
  exact ⟨z,.inr ⟨c.a,c.b,c.c,c.ok,hz⟩,hz⟩

end SWP.Clique
