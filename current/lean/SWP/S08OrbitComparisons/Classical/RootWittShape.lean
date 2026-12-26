import SWP.S08OrbitComparisons.Classical.RootPolarCandidates

/-! # The shape of a moving block is its Gram matrix -/

namespace SWP.ClassicalGeometry
open SWP.PositiveWalk
open SWP.Pairing (Vec Mat)
variable {R : Type} [Field R] {a b e h l m n t q p r u : Nat}
open SWP.Pairing (unit)
open SWP.Rank (mv zeros)
open SWP.BlockReader (Rep)
variable {G : FinGroup n}

section
open SWP.BlockReader (Block Geometry shape Layout)
open SWP.Pairing (dot)
variable {P : Polar R r} {B : Block R r} {Y : Fin n → Mat R r}

/-- The unused quadratic function of a symplectic or Hermitian space
is taken to be zero. -/
def Polar.Normalized (P : Polar R r) := P.quad = false → ∀ x, P.Q x = 0

def Dual (P : Polar R r) (B : Block R r) :=
  ∀ i v, dot (B.dual i) v = P.B (B.col i) v

theorem Dual.row (a : Dual P B) (rep : Rep G Y) (full : P.Full Y) (g i y) :
    dot (BlockReader.row G Y g (B.dual i)) y = P.B (mv (Y g) (B.col i)) y := by
  rw [BlockReader.read_row,a,← full.pair g (B.col i),funext (rep.cancel _ _)]

theorem Dual.gram (a : Dual P B) (rep : Rep G Y) (full : P.Full Y) (p g) :
    B.gram G Y p g = P.gram (B.F G Y p g) := by
  funext i j
  rw [Polar.gram,funext (Rank.mv_unit _ i),funext (Rank.mv_unit _ j)]
  exact a.row rep full _ _ _

theorem Dual.shape (a : Dual P B) (rep : Rep G Y) (full : P.Full Y)
    (normal : P.Normalized) (p g) :
    BlockReader.shape B G Y P.Q P.σ (fun x => P.eps * P.σ x) P.quad p g =
      P.shape (B.F G Y p g) := by
  have diagonal : (fun i => P.Q (B.col i)) =
      fun i => P.Q (mv (B.F G Y p g) (unit i)) := by
    funext i
    rw [funext (Rank.mv_unit _ i)]
    cases flag : P.quad with
    | true => exact (full.value flag _ _).symm
    | false => rw [normal flag,normal flag]
  rw [BlockReader.shape,Polar.shape,a.gram rep full,diagonal]

theorem Dual.geometry (a : Dual P B) (rep : Rep G Y) (full : P.Full Y)
    (normal : P.Normalized) :
    Geometry B G Y P.B P.Q P.σ (fun x => P.eps * P.σ x) P.quad := by
  refine ⟨?_,?_,a,full.pair,full.value,?_⟩
  · intro p g
    rw [a.shape rep full normal]
    exact P.form _
  · intro p g
    rw [a.shape rep full normal]
    exact P.valid _
  intro A C inv pair val
  exact (full.detects rep).full _ _ ((P.test_iff _).mpr ⟨pair,val⟩) inv

/-- A.14 on the nonsingular column space plus its dual. The
coefficient construction uses an arbitrary column map, which may have
dependent columns. The subspaces use the same parametrizing space. -/
def Polar.ColumnExtension (P : Polar R r) :=
  ∀ {l b} (F : Rank.Rows R r l), Coefficients.Witt (P.shape F) b

theorem Dual.summand (a : Dual P B) (rep : Rep G Y) (full : P.Full Y)
    (normal : P.Normalized) (witt : P.ColumnExtension)
    {Z : Rank.Rows R r b} {u v : Fin b → Fin B.size}
    (layout : Layout B P.B Z u v) : Summand G Y B := by
  refine .form (a.geometry rep full normal) layout ?_
  intro p g
  rw [a.shape rep full normal]
  exact witt _

end

section
open SWP.BlockReader (Block Geometry shape Layout)
open SWP.Pairing (dot)
variable {P : Polar R r} {B : Block R r} {Y : Fin n → Mat R r}
open SWP.BlockReader (slots)
open SWP.Coefficients (EqV by_basis)

/-! ## An orthogonal coordinate block is nonsingular -/

theorem Polar.separates (P : Polar R r) {x y : Vec R r}
    (h : ∀ i, P.B (unit i) x = P.B (unit i) y) : x = y := by
  have a (v) : P.B v x = P.B v y := by
    refine by_basis (fun w => P.B w x = P.B w y) (fun eq p => (funext eq) ▸ p)
      ((P.zero x).trans (P.zero y).symm) h ?_ v
    intro t u w eq f
    change P.B (t • u + w) x = P.B (t • u + w) y
    rw [P.first,P.first,eq,f]
  have b : ∀ i, ((-1 : R) • y + x) i = 0 := by
    apply P.kernel
    intro v
    rw [P.second,a,neg_one_mul,neg_add_cancel]
  have c : -y + x = 0 := by rw [← neg_one_smul R]; exact funext b
  exact (neg_add_eq_zero.mp c).symm

theorem Polar.off (P : Polar R r) {f : Fin b → Fin r} {i : Fin r}
    (h : ∀ j, P.B (unit i) (unit (f j)) = 0) (x) :
    P.B (unit i) (mv (slots f) x) = 0 := by
  refine by_basis (fun v => P.B (unit i) (mv (slots f) v) = 0)
    (fun eq a => (funext eq) ▸ a) ?_ ?_ ?_ x
  · rw [show mv (slots f) (zeros R _) = 0 from funext (Rank.mv_zeros _),P.zero_right]
  · intro j
    rw [funext (Rank.mv_unit _ j)]
    exact h j
  intro t u v a c
  rw [funext (Rank.mv_linear _ t u v)]
  change P.B (unit i) (t • mv (slots f) u + mv (slots f) v) = 0
  rw [P.second,a,c,mul_zero,add_zero]

theorem slot_read {f : Fin b → Fin r} (inj : Function.Injective f) (x : Vec R b) (j) :
    mv (slots f) x (f j) = x j := by
  have eq : slots (R:=R) f (f j) = unit j := by
    funext k
    change unit (f k) (f j) = unit j k
    by_cases h : j = k
    · subst k
      rw [Pairing.unit_eq,Pairing.unit_eq]
    rw [Pairing.unit_ne (inj.ne h),Pairing.unit_ne (Ne.symm h)]
  rw [mv,eq,Pairing.unit_dot]

theorem Polar.regular (P : Polar R r) {f : Fin b → Fin r} (inj : Function.Injective f)
    (off : ∀ i, (∀ j, f j ≠ i) → ∀ j, P.B (unit i) (unit (f j)) = 0) {x y}
    (eq : ∀ t, P.B (mv (slots f) t) (mv (slots f) x) =
      P.B (mv (slots f) t) (mv (slots f) y)) : EqV x y := by
  have h : mv (slots f) x = mv (slots f) y := by
    apply P.separates
    intro i
    by_cases mem : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := mem
      have a := eq (unit j)
      rw [funext (Rank.mv_unit _ _)] at a
      exact a
    rw [P.off (off i (not_exists.mp mem)),P.off (off i (not_exists.mp mem))]
  intro j
  rw [← slot_read inj x j,h,slot_read inj y]

end

section
open SWP.BlockReader (Block Geometry shape Layout)
open SWP.Pairing (dot)
variable {P : Polar R r} {B : Block R r} {Y : Fin n → Mat R r}
open SWP.BlockReader (slots)
open SWP.Coefficients (EqV by_basis)

/-! ## Source and target copies of each orthogonal coordinate block -/

structure Piece (r : Nat) where
  b : Nat
  small : b ≤ 2
  idx : Fin b → Fin r
  inj : Function.Injective idx

namespace Piece

variable (C : Piece r)

def idx₂ : Fin (C.b+C.b) → Fin r :=
  Fin.addCases (motive:=fun _ => Fin r) C.idx C.idx

def block (P : Polar R r) : Block R r :=
  ⟨C.b+C.b,Nat.add_le_add C.small C.small,
    Fin.addCases (motive:=fun _ => Bool) (fun _ => true) (fun _ => false),
    fun i => unit (C.idx₂ i),fun i => P.row (unit (C.idx₂ i))⟩

theorem dual (P : Polar R r) : Dual P (C.block P) := fun _ v => P.row_eval _ v

theorem image (i : Fin (C.b+C.b)) : ∃ j, C.idx₂ i = C.idx j := by
  refine Fin.addCases (motive:=fun i => ∃ j, C.idx₂ i = C.idx j) ?_ ?_ i
  · exact fun j => ⟨j,Fin.addCases_left (motive:=fun _ => Fin r) _⟩
  exact fun j => ⟨j,Fin.addCases_right (motive:=fun _ => Fin r) _⟩

theorem column (P : Polar R r) (j : Fin C.b) :
    (C.block P).col (j.castAdd C.b) = unit (C.idx j) :=
  congrArg unit (Fin.addCases_left (motive:=fun _ => Fin r) (left:=C.idx) (right:=C.idx) j)

theorem layout (P : Polar R r)
    (off : ∀ i, (∀ j, C.idx j ≠ i) → ∀ j, P.B (unit i) (unit (C.idx j)) = 0) :
    Layout (C.block P) P.B (slots C.idx) (fun i => i.castAdd C.b) (fun i => i.natAdd C.b) := by
  refine ⟨?_,?_,?_,P.regular C.inj off⟩
  · intro j
    exact ⟨Fin.addCases_left (m:=C.b) (n:=C.b) (motive:=fun _ => Bool)
      (left:=fun _ => true) (right:=fun _ => false) j,congrFun (C.column P j)⟩
  · intro j
    refine ⟨Fin.addCases_right (m:=C.b) (n:=C.b) (motive:=fun _ => Bool)
      (left:=fun _ => true) (right:=fun _ => false) j,?_⟩
    have e : C.idx₂ (j.natAdd C.b) = C.idx j :=
      Fin.addCases_right (motive:=fun _ => Fin r) j
    exact congrFun (congrArg (unit (R:=R)) e)
  intro i
  obtain ⟨j,eq⟩ := C.image i
  exact ⟨j,congrFun (congrArg (unit (R:=R)) eq)⟩

end Piece

end

section
open SWP.BlockReader (Block Geometry shape Layout)
open SWP.Pairing (dot)
variable {P : Polar R r} {B : Block R r} {Y : Fin n → Mat R r}
open SWP.BlockReader (slots)
open SWP.Coefficients (EqV by_basis)

/-! ## Covering the entire basis with orthogonal blocks -/

/-- An orthogonal partition of the coordinate axes into blocks of
dimension at most two. Empty parts are allowed. -/
structure Partition (P : Polar R r) (C : Fin t → Piece r) : Prop where
  cost : t ≤ r
  cover : ∀ j, ∃ i k, (C i).idx k = j
  orth : ∀ i j, i ≠ j → ∀ u v,
    P.B (unit ((C i).idx u)) (unit ((C j).idx v)) = 0

variable {C : Fin t → Piece r}

theorem Partition.off (H : Partition P C) (i u) (out : ∀ j, (C i).idx j ≠ u) (k) :
    P.B (unit u) (unit ((C i).idx k)) = 0 := by
  obtain ⟨j,l,rfl⟩ := H.cover u
  have ne : j ≠ i := by rintro rfl; exact out l rfl
  exact H.orth j i ne l k

theorem Partition.left (H : Partition P C) {i j} (ne : i ≠ j)
    (u : Fin ((C i).block P).size) (v : Fin ((C j).block P).size) :
    dot (((C i).block P).dual u) (((C j).block P).col v) = 0 := by
  obtain ⟨a,ha⟩ := (C i).image u
  obtain ⟨b,hb⟩ := (C j).image v
  change dot (P.row (unit ((C i).idx₂ u))) (unit ((C j).idx₂ v)) = 0
  rw [P.row_eval,ha,hb]
  exact H.orth i j ne a b

theorem Partition.decomposition (H : Partition P C) (rep : Rep G Y) (full : P.Full Y)
    (normal : P.Normalized) (witt : P.ColumnExtension) :
    Decomposition G Y (fun i => (C i).block P) (List.finRange t) := by
  refine ⟨by simpa using H.cost,fun _ _ ne => ⟨fun u v => H.left ne u v,
    fun u v => H.left ne.symm v u⟩,?_,?_⟩
  · intro j
    obtain ⟨i,k,rfl⟩ := H.cover j
    exact ⟨i,List.mem_finRange _,_,(C i).column P k⟩
  intro i
  exact ((C i).dual P).summand rep full normal witt ((C i).layout P (H.off i))

theorem linear_decomposition (h : BlockReader.Full G Y) :
    Decomposition G Y (fun i : Fin r => BlockReader.linear (unit i) (unit i))
      (List.finRange r) := by
  refine ⟨by simp,?_,fun j => ⟨j,List.mem_finRange _,(0 : Fin 2),rfl⟩,?_⟩
  · intro i j ne
    constructor
    · exact fun _ _ => (Pairing.unit_dot (unit j) i).trans (Pairing.unit_ne ne)
    exact fun _ _ => (Pairing.unit_dot (unit i) j).trans (Pairing.unit_ne ne.symm)
  exact fun i => .line _ _ h ((Pairing.unit_dot _ _).trans (Pairing.unit_eq i))

end

section
open SWP.BlockReader (Block Geometry shape Layout)
open SWP.Pairing (dot)
variable {P : Polar R r} {B : Block R r} {Y : Fin n → Mat R r}
open SWP.BlockReader (slots)
open SWP.Coefficients (EqV by_basis)
variable {I : Type} {E : I × Fin 2 ⊕ Fin b ≃ Fin r}

/-! ## Numbering the pair blocks and the final summand -/

def pairNumbers (k : Nat) : Fin k × Fin 2 ≃ Fin (k+k) :=
  (((Equiv.prodComm _ _).trans (Equiv.prodCongr finTwoEquiv (Equiv.refl _))).trans
    (Equiv.boolProdEquivSum _)).trans finSumFinEquiv

def numbers (h b : Nat) :
    (Fin 64 ⊕ Fin h) × Fin 2 ⊕ Fin b ≃ Fin (128+(h+h+b)) :=
  ((Equiv.sumCongr (Equiv.sumProdDistrib _ _ _) (Equiv.refl _)).trans
    (Equiv.sumAssoc _ _ _)).trans
      ((Equiv.sumCongr (pairNumbers 64)
        ((Equiv.sumCongr (pairNumbers h) (Equiv.refl _)).trans finSumFinEquiv)).trans
          finSumFinEquiv)

def restPos (h b : Nat) (i : Fin h) : Fin (128+(h+h+b)) :=
  ((i.castAdd h).castAdd b).natAdd 128

def dualPos (h b : Nat) (i : Fin h) : Fin (128+(h+h+b)) :=
  ((i.natAdd h).castAdd b).natAdd 128

def pieces (E : I × Fin 2 ⊕ Fin b ≃ Fin r) (small : b ≤ 2) : Option I → Piece r
  | some i => ⟨2,le_rfl,fun u => E (.inl (i,u)),
      fun _ _ eq => (Prod.mk.inj (Sum.inl.inj (E.injective eq))).2⟩
  | none => ⟨b,small,fun u => E (.inr u),fun _ _ eq => Sum.inr.inj (E.injective eq)⟩

theorem pieces_cover (small : b ≤ 2) (v : Fin r) :
    ∃ i k, (pieces E small i).idx k = v := by
  obtain ⟨⟨i,u⟩|u,rfl⟩ := E.surjective v
  · exact ⟨some i,u,rfl⟩
  exact ⟨none,u,rfl⟩

/-! ## The Witt basis partitions the coordinates into orthogonal blocks -/

/-- The rows belonging to each of the two hyperbolic vectors. -/
structure HyperbolicRows (P : Polar R r) (E : I × Fin 2 ⊕ Fin b ≃ Fin r) : Prop where
  left : ∀ i x, P.B (unit (E (.inl (i,0)))) x = x (E (.inl (i,1)))
  right : ∀ i x, P.B (unit (E (.inl (i,1)))) x = P.eps * x (E (.inl (i,0)))

theorem HyperbolicRows.off (H : HyperbolicRows P E) (i : I) (v : Fin r)
    (ne : ∀ u, E (.inl (i,u)) ≠ v) (u : Fin 2) :
    P.B (unit (E (.inl (i,u)))) (unit v) = 0 := by
  have : u = 0 ∨ u = 1 := by omega
  rcases this with rfl|rfl
  · rw [H.left,Pairing.unit_ne (ne 1)]
  rw [H.right,Pairing.unit_ne (ne 0),mul_zero]

theorem HyperbolicRows.orth (H : HyperbolicRows P E) (small : b ≤ 2) (i j : Option I)
    (ne : i ≠ j) (u : Fin (pieces E small i).b) (v : Fin (pieces E small j).b) :
    P.B (unit ((pieces E small i).idx u)) (unit ((pieces E small j).idx v)) = 0 := by
  cases i with
  | some i =>
    apply H.off i _ _ u
    intro w eq
    cases j with
    | none => cases E.injective eq
    | some j =>
      exact ne (congrArg some (Prod.mk.inj (Sum.inl.inj (E.injective eq))).1)
  | none =>
    cases j with
    | none => exact (ne rfl).elim
    | some j =>
      dsimp only [pieces]
      rw [P.reverse,H.off j _ _ v,map_zero,mul_zero]
      intro w eq
      cases E.injective eq

theorem HyperbolicRows.partition [Fintype I] (H : HyperbolicRows P E) (small : b ≤ 2)
    (cost : Fintype.card I + 1 ≤ r) :
    ∃ (t : Nat) (C : Fin t → Piece r), Partition P C := by
  let f := (Fintype.equivFin (Option I)).symm
  refine ⟨_,fun i => pieces E small (f i),by simpa only [Fintype.card_option] using cost,?_,?_⟩
  · intro j
    obtain ⟨a,k,rfl⟩ := pieces_cover (E:=E) small j
    obtain ⟨i,rfl⟩ := f.surjective a
    exact ⟨i,k,rfl⟩
  exact fun i j ne => H.orth small (f i) (f j) (f.injective.ne ne)

end

section
open SWP.Pairing (dot pairing)
open SWP.LinearSeries (Linear pair)
variable {P : Polar R r}

/-! ## Two complementary families of isotropic coordinates -/

theorem Polar.add_first (P : Polar R r) (x y z) : P.B (x + y) z = P.B x z + P.B y z := by
  simpa only [one_smul,map_one,one_mul] using P.first 1 x y z

theorem Polar.add_second (P : Polar R r) (x y z) : P.B x (y + z) = P.B x y + P.B x z := by
  simpa only [one_smul,one_mul] using P.second 1 x y z

theorem Polar.add_value (P : Polar R r) (q : P.quad = true) (x y) :
    P.Q (x + y) = P.Q y + (P.Q x + P.B x y) := by
  simpa only [one_smul,one_mul] using (P.quadratic q).2.2 1 x y

theorem Polar.expand (P : Polar R r) {f : Vec R h → Vec R r} (lin : Linear f)
    (v : Vec R h) (z : Vec R r) :
    P.B (f v) z = pairing P.σ v (fun i => P.B (f (unit i)) z) := by
  refine expand_semilinear _ (fun u => P.B (f u) z) ?_ ?_ v
  · rw [lin.zero]
    exact P.zero _
  intro a x y
  rw [lin a]
  exact P.first _ _ _ _

theorem Polar.singular_family (P : Polar R r) {f : Vec R h → Vec R r} (lin : Linear f)
    (q : P.quad = true) (axis : ∀ i, P.Q (f (unit i)) = 0)
    (orth : ∀ x y, P.B (f x) (f y) = 0) (x) : P.Q (f x) = 0 := by
  refine Coefficients.by_basis (fun v => P.Q (f v) = 0)
    (fun eq m => (funext eq) ▸ m) ?_ axis ?_ x
  · rw [lin.zero]
    exact P.qzero q
  intro s u v hu hv
  rw [lin s]
  change P.Q (s • f u + f v) = 0
  rw [(P.quadratic q).2.2,hu,hv,orth,mul_zero,mul_zero,add_zero,add_zero]

/-- The two column maps L and D and the corresponding projections
x and y. These can describe any selection of hyperbolic pairs. -/
structure Chart (P : Polar R r) (h : Nat) where
  L : Vec R h → Vec R r
  D : Vec R h → Vec R r
  x : Vec R r → Vec R h
  y : Vec R r → Vec R h
  linL : Linear L
  linD : Linear D
  linX : Linear x
  linY : Linear y
  xL : ∀ u, x (L u) = u
  xD : ∀ u, x (D u) = 0
  yL : ∀ u, y (L u) = 0
  yD : ∀ u, y (D u) = u
  left : ∀ i v, P.B (L (unit i)) v = y v i
  right : ∀ i v, P.B (D (unit i)) v = P.eps * x v i
  valL : P.quad = true → ∀ i, P.Q (L (unit i)) = 0
  valD : P.quad = true → ∀ i, P.Q (D (unit i)) = 0

end

section
open SWP.Pairing (dot pairing)
open SWP.LinearSeries (Linear pair)
variable {P : Polar R r}

/-! ## The pairing and quadratic value in a hyperbolic chart -/

namespace Chart

variable (C : Chart P h)

def Outside (z : Vec R r) := C.x z = 0 ∧ C.y z = 0

def mix (u v z) := C.L u + (C.D v + z)

theorem add_map {f : Vec R r → Vec R h} (lin : Linear f) (u v) :
    f (u + v) = f u + f v := by
  have eq : f ((1 : R) • u + v) = (1 : R) • f u + f v := lin 1 u v
  rwa [one_smul,one_smul] at eq

theorem first (u v) : P.B (C.L u) v = pairing P.σ u (C.y v) := by
  rw [P.expand C.linL]
  simp only [C.left]

theorem second (u v) : P.B (C.D u) v = P.eps * pairing P.σ u (C.x v) := by
  rw [P.expand C.linD]
  simp only [C.right,pairing,dot]
  rw [← Pairing.mul_total]
  exact Pairing.total_congr fun _ => mul_left_comm _ _ _

theorem zero (σ : R → R) (u : Vec R h) : pairing σ u 0 = 0 := Coefficients.dot_zero _

theorem nullL (q : P.quad = true) (u) : P.Q (C.L u) = 0 := by
  apply P.singular_family C.linL q (C.valL q) _ u
  intro x y
  rw [C.first,C.yL,zero]

theorem nullD (q : P.quad = true) (u) : P.Q (C.D u) = 0 := by
  apply P.singular_family C.linD q (C.valD q) _ u
  intro x y
  rw [C.second,C.xD,zero,mul_zero]

theorem pair {z w} (a : C.Outside z) (b : C.Outside w) (u v x y) :
    P.B (C.mix u v z) (C.mix x y w) =
      pairing P.σ u y + (P.eps * pairing P.σ v x + P.B z w) := by
  have f : P.B z (C.L x) = 0 := by
    rw [P.reverse,C.first,a.2,zero,map_zero,mul_zero]
  have g : P.B z (C.D y) = 0 := by
    rw [P.reverse,C.second,a.1,zero,mul_zero,map_zero,mul_zero]
  rw [mix,mix,P.add_first,P.add_first,C.first,C.second,
    P.add_second z,P.add_second z,f,g,zero_add,zero_add]
  simp only [add_map C.linX,add_map C.linY,C.xL,C.xD,C.yL,C.yD,
    b.1,b.2,zero_add,add_zero]

theorem value (q : P.quad = true) {z} (a : C.Outside z) (u v) :
    P.Q (C.mix u v z) = dot u v + P.Q z := by
  have eq : pairing P.σ u v = dot u v := by
    unfold pairing
    simp only [(P.quadratic q).1]
  rw [mix,P.add_value q,P.add_value q,C.nullL q,C.nullD q,C.first,C.second,a.1,
    zero,mul_zero,add_map C.linY,C.yD,a.2]
  simp only [zero_add,add_zero,eq,add_comm (P.Q z)]

end Chart

end

end SWP.ClassicalGeometry
