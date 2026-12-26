import SWP.S06FactorActions.Reduction.ReduceWords
import SWP.S06FactorActions.Models.RootLinearMaps

/-! # Realizing projective images as finite groups -/

namespace SWP.LinearSeries
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat combine unit eye)
open SWP.Rank (mv zeros)
variable {E : Type} [Field E] {a b d e n : Nat}

section
open SWP.Restriction (IsScalar Rep)
variable {G : FinGroup n} {A : Fin n → Prop} {L : Fin n → Mat E d}

theorem scalar_normal (D : Rep G A L) :
    Section.NormalIn G A (fun x => A x ∧ IsScalar (L x)) := by
  refine ⟨Restriction.monoid ⟨D.group.1,1,fun v i => (D.one _ _).trans (one_mul _).symm⟩
    ?_,fun _ h => h.1,?_⟩
  · rintro x y ⟨hx,s,p⟩ ⟨hy,t,q⟩
    refine ⟨D.prod hx hy,s*t,fun v i => ?_⟩
    rw [D.mul hx hy,p _ i,q v i,mul_assoc]
  rintro x hx y ⟨hy,s,p⟩
  refine ⟨D.conj hx hy,s,?_⟩
  intro v i
  let w := mv (L (G.inv x)) v
  have e : mv (L x) w = v := funext (D.undo hx v)
  have u : mv (L y) w = combine s w (zeros E d) :=
    funext fun j => (p w j).trans (add_zero _).symm
  have z : mv (L x) (zeros E d) i = 0 := Rank.mv_zeros _ _
  rw [← e,D.swap hx hy,u,Rank.mv_linear,z,add_zero]

theorem projective (D : Rep G A L) :
    ∃ m, ∃ T : FinGroup m, ∃ π, Nonabelian.Projective G A L T π := by
  classical
  obtain ⟨m,T,π,e,k⟩ := Reduce.factor D.group (scalar_normal D)
  exact ⟨m,T,π,e,fun x hx => ⟨fun h => ((k _ hx).mp h).2,fun h => (k _ hx).mpr ⟨hx,h⟩⟩⟩

/-- Properties of the splitting field, independent of the group, its
subgroups, and the positions in the simultaneous tuple. -/
structure SplittingField (E : Type) [Field E] : Prop where
  volume : ∀ d, ∃ Δ : Mat E d → E, Pairing.Volume Δ
  eigen : ∀ {d}, 0 < d → ∀ M : Mat E d, Restriction.HasEigen M

end

section
open SWP.Constituent (Quot Acts)
open SWP.SimultaneousLinear (Coordinate Factor unit_offset identity_iff)
variable {r s t : Nat} {R : Type} {G : FinGroup n} {S : Fin t → Fin n}
  {Y : Fin s → Fin n → Mat R r} {ι : R → E} {C : Coordinate G S Y ι}

/-! ## Identifying the nontrivial diagonal factors in one coordinate -/

/-- A position records a block only at its first column. Every entry on
or below the diagonal outside such blocks is fixed. -/
structure Blocks (C : Coordinate G S Y ι) (L : Fin C.order → Mat E d)
    (U : Change E d d) (B : Fin d → Option (Factor G S Y ι)) : Prop where
  fits : ∀ k M, B k = some M → M.C.slot = C.slot ∧ k.val + M.dim ≤ d
  below : ∀ i j : Fin d, j.val ≤ i.val →
    (∀ x, U.transform (L (C.ρ x)) i j = unit i j) ∨
    ∃ k M, B k = some M ∧ ∃ u v : Fin M.dim, i.val = k.val + u.val ∧
      j.val = k.val + v.val ∧ ∀ x, U.transform (L (C.ρ x)) i j = M.linear x u v

theorem simple_blocks (fld : SplittingField E) (gen : CosetWords.SignedGenerates G S)
    (W : Quot C.H d) (L : Fin C.order → Mat E d) (act : ∀ g, C.group g → Acts W g (L g))
    (irr : Restriction.Irreducible L C.group) :
    ∃ B, Blocks C L (.refl E d) B := by
  classical
  by_cases live : ∃ g, C.group g ∧ ∃ w, ¬Rank.FixedBy (L g) w
  · have pos : 0 < d := by
      obtain ⟨g,_,w,h⟩ := live
      exact Nat.lt_of_not_ge fun le => h fun i => (Nat.not_lt_of_ge le
        (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)).elim
    obtain ⟨Δ,det⟩ := fld.volume d
    obtain ⟨m,T,π,proj⟩ := projective (Restriction.representation W C.sub act)
    let M : Factor G S Y ι := ⟨C,d,W,L,act,live,irr,fun _ _ => fld.eigen pos _,Δ,det,m,T,π,proj⟩
    let k : Fin d := ⟨0,pos⟩
    refine ⟨fun i => if i = k then some M else none,⟨?_,?_⟩⟩
    · intro i P h
      split at h
      · rename_i e
        subst i
        have eq := Option.some.inj h
        subst P
        exact ⟨rfl,by change 0 + d ≤ d; exact Nat.le_of_eq (Nat.zero_add _)⟩
      contradiction
    intro i j _
    exact Or.inr ⟨k,M,ite_eq_left rfl,i,j,(Nat.zero_add _).symm,(Nat.zero_add _).symm,
      fun x => congrFun (congrFun (Change.id_matrix (L (C.ρ x))) _) _⟩
  refine ⟨fun _ => none,⟨fun _ _ h => by contradiction,?_⟩⟩
  intro i j _
  left
  intro x
  rw [Change.id_matrix]
  apply identity_iff.mp
  intro w
  exact Classical.byContradiction fun h => live ⟨_,C.mem gen x,w,h⟩

def together {X : Type} (B : Fin a → X) (D : Fin b → X) : Fin (a+b) → X :=
  Fin.addCases (motive:=fun _ => X) B D

theorem together_front {X : Type} (B : Fin a → X) (D : Fin b → X) (i) :
    together B D (i.castAdd b) = B i :=
  Fin.addCases_left (motive:=fun _ => X) i

theorem together_back {X : Type} (B : Fin a → X) (D : Fin b → X) (j) :
    together B D (j.natAdd a) = D j :=
  Fin.addCases_right (motive:=fun _ => X) j

/-! ## Combining adapted bases for a subspace and its quotient -/

theorem Blocks.merge {L : Fin C.order → Mat E (a+b)} {U : Change E a a} {V : Change E b b}
    {B : Fin a → Option (Factor G S Y ι)} {D : Fin b → Option (Factor G S Y ι)}
    (gen : CosetWords.SignedGenerates G S)
    (upper : ∀ g, C.group g → Upper a b (L g))
    (left : Blocks C (fun g => firstBlock a b (L g)) U B)
    (right : Blocks C (fun g => lastBlock a b (L g)) V D) :
    Blocks C L (U.sum V) (together B D) := by
  have level (x) := upper _ (C.mem gen x)
  constructor
  · intro k M h
    induction k using Fin.addCases with
    | left i =>
      rw [together_front] at h
      have p := left.fits i M h
      exact ⟨p.1,Nat.le_trans p.2 (Nat.le_add_right _ _)⟩
    | right j =>
      rw [together_back] at h
      have p := right.fits j M h
      exact ⟨p.1,by change a + j.val + _ ≤ _; omega⟩
  intro i j le
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rcases left.below i j le with h|⟨k,M,p,u,v,f,g,eq⟩
      · exact Or.inl (fun x => (U.first_entry V (level x) i j).trans ((h x).trans
          (unit_offset (k:=0) (by simp) (by simp))))
      exact Or.inr ⟨k.castAdd b,M,(together_front _ _ _).trans p,u,v,f,g,
        fun x => (U.first_entry V (level x) i j).trans (eq x)⟩
    | right j =>
      change a+j.val ≤ i.val at le
      omega
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      left
      intro x
      rw [U.lower_entry V (level x),Pairing.unit_ne]
      intro e
      have p := congrArg Fin.val e
      change j.val = a + i.val at p
      omega
    | right j =>
      change a+j.val ≤ a+i.val at le
      rcases right.below i j (by omega) with h|⟨k,M,p,u,v,f,g,eq⟩
      · exact Or.inl (fun x => (U.last_entry V (level x) i j).trans ((h x).trans
          (unit_offset (k:=a) rfl rfl)))
      exact Or.inr ⟨k.natAdd a,M,(together_back _ _ _).trans p,u,v,
        by change a+i.val = a+k.val+_; omega,
        by change a+j.val = a+k.val+_; omega,
        fun x => (U.last_entry V (level x) i j).trans (eq x)⟩

theorem Blocks.pullback {L : Fin C.order → Mat E d} {U V : Change E d d}
    {B : Fin d → Option (Factor G S Y ι)}
    (h : Blocks C (fun g => U.transform (L g)) V B) : Blocks C L (V.thenChange U) B := by
  refine ⟨h.fits,?_⟩
  intro i j le
  simp only [Change.iterated]
  exact h.below i j le

/-- Recursion on dimension builds an adapted basis for any subquotient.
All diagonal factors have the same source coordinate. -/
theorem blocks [DecidableEq E] (fld : SplittingField E) (gen : CosetWords.SignedGenerates G S)
    (W : Quot C.H d) (L : Fin C.order → Mat E d) (act : ∀ g, C.group g → Acts W g (L g)) :
    ∃ U B, Blocks C L U B := by
  classical
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases irr : Restriction.Irreducible L C.group
    · exact ⟨_,simple_blocks fld gen W L act irr⟩
    obtain ⟨a,b,pa,pb,rfl,U,upper⟩ := split irr
    have p (g) (hg : C.group g) := pull_action U (act g hg)
    obtain ⟨V,B,left⟩ := ih a (by omega) (initial (pull W U))
      (fun g => firstBlock a b (U.transform (L g)))
      (fun g hg => initial_action (p g hg) (upper g hg))
    obtain ⟨V',B',right⟩ := ih b (by omega) (finalBlock (pull W U))
      (fun g => lastBlock a b (U.transform (L g)))
      (fun g hg => final_action (p g hg) (upper g hg))
    exact ⟨_,_,Blocks.pullback (U:=U) (left.merge gen upper right)⟩

end

section
open SWP.SimultaneousLinear (Embedding Tables identity_iff)
open SWP.Restriction (Rep)
variable {R : Type} [Field R] {ι : R → E} {G : FinGroup n} {A : Fin n → Prop} {L : Fin n → Mat R d}

/-! ## Extension of scalars and coordinate changes preserve faithfulness -/

def extend (ι : R → E) (M : Mat R d) : Mat E d := fun i j => ι (M i j)

theorem embedded_injective (h : Embedding ι) (x y) (e : ι x = ι y) : x = y := by
  apply Rank.sub_zero.mp
  apply Classical.byContradiction
  intro neg
  exact h.ne neg (by rw [h.add,h.neg,e,add_neg_cancel])

theorem embedded_unit (h : Embedding ι) (i j : Fin d) : ι (unit i j) = unit i j := by
  unfold unit
  split
  · exact h.one
  exact h.zero

theorem extended_rep (h : Embedding ι) (p : Rep G A L) :
    Rep G A (fun g => extend ι (L g)) := by
  refine ⟨p.group,?_,?_⟩
  · have e := (identity_iff (M:=L G.one)).mp p.one
    exact (identity_iff (M:=extend ι (L G.one))).mpr (fun i j =>
      (congrArg ι (e i j)).trans (embedded_unit h i j))
  intro x y hx hy v i
  have e : L (G.mul x y) = Rank.mm (L x) (L y) := by
    funext a b
    exact (Rank.mv_unit _ b a).symm.trans ((p.mul hx hy _ _).trans
      ((Rank.mv_mm _ _ _ _).symm.trans (Rank.mv_unit _ _ _)))
  have eq : extend ι (L (G.mul x y)) = Rank.mm (extend ι (L x)) (extend ι (L y)) := by
    rw [e]
    exact funext fun a => funext fun b => h.product (M:=L x) (N:=L y)
      (fun _ _ => rfl) (fun _ _ => rfl) a b
  change mv (extend ι (L (G.mul x y))) v i = _
  rw [eq]
  exact Rank.mv_mm _ _ _ _

theorem transformed_rep {M : Fin n → Mat E d} (U : Change E a d) (p : Rep G A M) :
    Rep G A (fun g => U.transform (M g)) := by
  refine ⟨p.group,?_,?_⟩
  · intro x
    apply congrFun
    apply U.inj
    rw [U.action]
    exact funext (p.one _)
  intro x y hx hy v
  apply congrFun
  apply U.inj
  rw [U.action,U.action,U.action]
  exact funext (p.mul hx hy _)

theorem transformed_tables {s : Nat} {Y : Fin s → Fin n → Mat R d}
    (h : Embedding ι) (p : Tables G Y) (U : Fin s → Change E d d) :
    Tables G (fun k g => (U k).transform (extend ι (Y k g))) := by
  refine ⟨fun k => transformed_rep (U k) (extended_rep h (p.rep k)),?_⟩
  intro x fixed
  apply p.faithful
  intro k i j
  apply embedded_injective h
  rw [embedded_unit h]
  apply (identity_iff (M:=extend ι (Y k x))).mp
  intro v
  apply congrFun
  have z := (identity_iff (M:=(U k).transform (extend ι (Y k x)))).mpr (fixed k)
  have eq := (U k).action (extend ι (Y k x)) ((U k).toNew v)
  rw [funext (z _),(U k).right] at eq
  exact eq.symm

end

section
open SWP.Constituent (Quot Acts)
open SWP.SimultaneousLinear (Coordinate Factor unit_offset identity_iff)
variable {r s t : Nat} {R : Type} {G : FinGroup n} {S : Fin t → Fin n}
  {Y : Fin s → Fin n → Mat R r} {ι : R → E} {C : Coordinate G S Y ι}

/-! ## Diagonal blocks indexed by their coordinate and first row -/

/-- The natural matrix action on each projection, in terms of the
coordinate group. This also works when its image is a proper subgroup. -/
theorem coordinate_matrices (C : Coordinate G S Y ι) :
    ∃ L : Fin C.order → Mat E r, (∀ g, C.group g → Acts C.V g (L g)) ∧
      ∀ x, L (C.ρ x) = extend ι (Y C.slot x) := by
  classical
  have at_g (g) : ∃ M : Mat E r, (C.group g → Acts C.V g M) ∧
      ∀ x, C.ρ x = g → M = extend ι (Y C.slot x) := by
    by_cases p : ∃ x, C.ρ x = g
    · obtain ⟨z,rfl⟩ := p
      refine ⟨extend ι (Y C.slot z),fun _ => C.natural z,?_⟩
      intro x eq
      have h := C.natural x
      rw [eq] at h
      funext i j
      obtain ⟨u,a⟩ := C.V.onto (unit j)
      exact (Rank.mv_unit _ j i).symm.trans
        ((C.V.single (C.natural z u _ a) (h u _ a) i).trans (Rank.mv_unit _ _ _))
    exact ⟨eye E r,fun hg => (p (C.surj g hg)).elim,fun x e => (p ⟨x,e⟩).elim⟩
  obtain ⟨L,h⟩ := CosetWords.finite_selection _ at_g
  exact ⟨L,fun g => (h g).1,fun x => (h _).2 x rfl⟩

structure Slots (G : FinGroup n) (S : Fin t → Fin n) (Y : Fin s → Fin n → Mat R r)
    (ι : R → E) (k : Fin s) where
  basis : Change E r r
  block : Fin r → Option (Factor G S Y ι)
  fits : ∀ i M, block i = some M → M.C.slot = k ∧ i.val + M.dim ≤ r
  below : ∀ i j : Fin r, j.val ≤ i.val →
    (∀ x, basis.transform (extend ι (Y k x)) i j = unit i j) ∨
    ∃ h M, block h = some M ∧ ∃ u v : Fin M.dim, i.val = h.val + u.val ∧
      j.val = h.val + v.val ∧ ∀ x, basis.transform (extend ι (Y k x)) i j = M.linear x u v

theorem slots [DecidableEq E] (fld : SplittingField E) (gen : CosetWords.SignedGenerates G S)
    (C : Coordinate G S Y ι) : Nonempty (Slots G S Y ι C.slot) := by
  obtain ⟨L,p,eq⟩ := coordinate_matrices C
  obtain ⟨U,B,ok⟩ := blocks (C:=C) fld gen C.V L p
  refine ⟨U,B,ok.fits,?_⟩
  intro i j le
  simpa only [eq] using ok.below i j le

end

section
open SWP.Constituent (Quot Acts)
open SWP.SimultaneousLinear (Coordinate Factor unit_offset identity_iff)
variable {r s t : Nat} {R : Type} {G : FinGroup n} {S : Fin t → Fin n}
  {Y : Fin s → Fin n → Mat R r} {ι : R → E} {C : Coordinate G S Y ι}
open SWP.SimultaneousLinear (Tables Embedding Adapted pack unpack)
variable (P : ∀ k, Slots G S Y ι k)

/-! ## Simultaneous adapted bases from diagonal factors -/

/-- Number exactly the nontrivial blocks, without any dummy factors. -/
theorem number_blocks :
    ∃ b, ∃ B : Fin b → Factor G S Y ι, ∃ start : Fin b → Fin r,
      (∀ i, (P (B i).C.slot).block (start i) = some (B i)) ∧
      (∀ i j, (B i).C.slot = (B j).C.slot → start i = start j → i = j) ∧
      (∀ k h M, (P k).block h = some M → ∃ i, B i = M ∧ start i = h) := by
  classical
  let used := fun z : Fin (r*s) => ∃ k h M, (P k).block h = some M ∧ pack k h = z
  obtain ⟨f,ls⟩ := Section.enumerate used
  obtain ⟨K,hK⟩ := CosetWords.finite_selection
    (fun i k => ∃ h M, (P k).block h = some M ∧ pack k h = f i) ls.valid
  obtain ⟨start,hs⟩ := CosetWords.finite_selection _ hK
  obtain ⟨B,hB⟩ := CosetWords.finite_selection _ hs
  have loc (i) := ((P _).fits _ _ (hB i).1).1
  refine ⟨_,B,start,?_,?_,?_⟩
  · intro i
    rw [loc]
    exact (hB i).1
  · intro i j e z
    apply ls.inj
    rw [loc,loc] at e
    rw [← (hB i).2,← (hB j).2,e,z]
  intro k h M eq
  obtain ⟨i,p⟩ := ls.cover _ ⟨k,h,M,eq,rfl⟩
  obtain ⟨e,z⟩ := unpack ((hB i).2.trans p)
  have q := (hB i).1
  rw [e,z,eq] at q
  exact ⟨i,(Option.some.inj q).symm,z⟩

theorem adapted [Field R] [DecidableEq E] (h : Embedding ι)
    (fld : SplittingField E) (gen : CosetWords.SignedGenerates G S) (t : Tables G Y)
    (coords : ∀ k, ∃ C : Coordinate G S Y ι, C.slot = k) :
    ∃ b, ∃ B : Fin b → Factor G S Y ι,
      ∃ Z : Fin s → Fin n → Mat E r, Nonempty (Adapted B Z) := by
  have bySlot (k) : Nonempty (Slots G S Y ι k) := by
    obtain ⟨C,rfl⟩ := coords k
    exact slots fld gen C
  let P := fun k => Classical.choice (bySlot k)
  obtain ⟨b,B,start,hit,unique,all⟩ := number_blocks P
  refine ⟨b,B,_,⟨transformed_tables h t (fun k => (P k).basis),start,
    fun i => ((P _).fits _ _ (hit i)).2,unique,?_⟩⟩
  intro k i j le
  rcases (P k).below i j le with p|⟨z,M,e,u,v,l,r,x⟩
  · exact .inl p
  obtain ⟨m,rfl,rfl⟩ := all k z M e
  exact .inr ⟨m,((P _).fits _ _ e).1,u,v,l,r,x⟩

end

section
open SWP.Pairing (Ambient Space Same mix)
open SWP.SimultaneousLinear (Embedding)
open SWP.ReadingInterval (MatrixGroup)
variable {R : Type} [Field R] {ι : R → E} {G : FinGroup n} {A : Ambient G R d e}

/-! ## Canonical coordinates for the paired spaces and their complement -/

def flatten (u : Space R d e) : Vec R (d+d+e) := pair (pair u.x u.y) u.rest

def unpack (v : Vec R (d+d+e)) : Space R d e :=
  ⟨front (front v),back (front v),back v⟩

omit [Field R] in
theorem unpack_flatten (u : Space R d e) : unpack (flatten u) = u := by
  simp only [unpack,flatten,front_pair,back_pair]

omit [Field R] in
theorem flatten_unpack (v : Vec R (d+d+e)) : flatten (unpack v) = v := by
  simp only [unpack,flatten,pair_parts]

omit [Field R] in
theorem same_eq {u v : Space R d e} (h : Same u v) : u = v := by
  have e := funext h.x
  have f := funext h.y
  have g := funext h.rest
  cases u
  cases v
  exact congr (congr (congrArg Space.mk e) f) g

omit [Field R] in
theorem same_of_flat {u v : Space R d e} (h : flatten u = flatten v) : Same u v := by
  have e := congrArg unpack h
  rw [unpack_flatten,unpack_flatten] at e
  exact e ▸ Same.refl _

theorem flatten_mix (s : R) (u v : Space R d e) :
    flatten (mix s u v) = combine s (flatten u) (flatten v) := by
  simp only [flatten,mix,pair_combine]

def inBasis (f : Space R d e → Space R d e) (x : Vec R (d+d+e)) :=
  flatten (f (unpack x))

theorem inBasis_linear {f : Space R d e → Space R d e} (h : Pairing.Linear f) :
    Linear (inBasis f) := by
  intro s x y
  exact (congrArg flatten (same_eq (h.2 s (unpack x) (unpack y)))).trans (flatten_mix _ _ _)

def natural (A : Ambient G R d e) (g) := matrix (inBasis (A.act g))

theorem natural_eval (lin : Offered.ActsLinearly A) (g) (u) :
    mv (natural A g) (flatten u) = flatten (A.act g u) := by
  rw [natural,(inBasis_linear (lin g)).eval,inBasis,unpack_flatten]

theorem matrices (lin : Offered.ActsLinearly A) : MatrixGroup G (natural A) := by
  refine ⟨⟨CosetWords.whole_subgroup _,?_,?_⟩,?_⟩
  · intro x
    rw [← flatten_unpack (d:=d) (e:=e) x,natural_eval lin,same_eq (A.one _)]
    exact fun _ => rfl
  · intro g h _ _ x
    rw [← flatten_unpack (d:=d) (e:=e) x,natural_eval lin,natural_eval lin,
      natural_eval lin,same_eq (A.mul _ _ _)]
    exact fun _ => rfl
  intro g h
  apply A.faithful
  intro u
  apply same_of_flat
  rw [same_eq (A.one _),← natural_eval lin]
  exact funext (SimultaneousLinear.identity_iff.mpr h _)

theorem mat_injective (lin : Offered.ActsLinearly A) (g h)
    (e : ∀ i j, natural A g i j = natural A h i j) : g = h := by
  apply A.faithful
  intro u
  apply same_of_flat
  rw [← natural_eval lin,← natural_eval lin]
  exact congrArg (fun M => mv M (flatten u)) (funext fun i => funext (e i))

end

end SWP.LinearSeries
